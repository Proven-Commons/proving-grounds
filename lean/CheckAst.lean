/-
CheckAst: refuse an untrusted Lean source unless Lean's own parser shows it is
made only of plain declarations.

  lake exe check-ast <file.lean>

The file is parsed, never elaborated or imported. Its header may import only
`Init` and `Std` modules; the tool imports exactly those from the toolchain, so
the token and syntax tables match what `lean` will use. Then:

* any parse error, `missing` node or `prelude`/`module` header fails;
* each top-level command must be a declaration (`theorem`, `def`, `abbrev`,
  `structure`, `class`, `inductive`, `instance`, `example`), a scoping command
  (`namespace`, `section`, `end`, `open`, `variable`, `universe`), `mutual` or
  `in` over allowed commands, or `deriving instance` for an allowed class;
* every node in the tree is checked: no interpolated or raw strings, quotations,
  name literals, `dbg_trace`, `native_decide`, `bv_decide`, `sorry`,
  `set_option`, `unsafe`, `partial`, `opaque` or `axiom`; attributes only from a
  small allowlist; and no identifier with a banned component (`IO`,
  `unsafeBaseIO`, `ofReduceBool`, `Lean`, ...). The parser has already removed
  guillemets, so `«IO»` is the identifier `IO`.
* `open` and `namespace` may not activate scoped syntax from `Init` or `Std`,
  since this tool does not track it while parsing.

Exit codes: 0 ok, 1 usage or I/O error, 2 policy violation or parse error.
-/
import Lean

open Lean Parser

namespace CheckAst

def allowedImportRoots : List Name := [`Init, `Std]

def allowedDeclKinds : List SyntaxNodeKind :=
  [``Command.theorem, ``Command.definition, ``Command.abbrev, ``Command.structure,
   ``Command.inductive, ``Command.classInductive, ``Command.instance, ``Command.example]

def scopingKinds : List SyntaxNodeKind :=
  [``Command.namespace, ``Command.section, ``Command.end, ``Command.open,
   ``Command.variable, ``Command.universe, ``Command.eoi]

def allowedAttrs : List String :=
  ["simp", "ext", "reducible", "irreducible", "inline", "instance", "coe"]

def allowedDeriving : List String :=
  ["DecidableEq", "Repr", "BEq", "Hashable", "Ord", "Inhabited", "Nonempty"]

/-- Identifier components that may not appear anywhere. -/
def bannedNames : List String :=
  ["IO", "EIO", "BaseIO", "EST", "ST", "RealWorld", "unsafeBaseIO", "unsafeIO",
   "unsafeEIO", "unsafePerformIO", "unsafeCast", "lcProof", "ofReduceBool",
   "reduceBool", "ofReduceNat", "reduceNat", "native", "native_decide", "bv_decide",
   "dbg_trace", "dbgTrace", "dbgTraceVal", "dbgTraceIfShared", "dbgSleep",
   "dbg_sleep", "trace", "panic", "panicCore", "panicWithPos", "panicWithPosWithDecl",
   "assert", "unreachable", "Lean", "Lake", "System", "Task", "sorry", "sorryAx",
   "implemented_by", "extern", "init", "builtin_init", "export"]

/-- Atoms (keywords and symbols) that may not appear anywhere. -/
def bannedAtoms : List String :=
  ["dbg_trace", "native_decide", "bv_decide", "assert!", "panic!", "unreachable!",
   "unsafe", "partial", "opaque", "axiom", "+native", "sorry", "set_option",
   "#eval", "run_cmd", "run_tac", "run_elab", "unsafe_cast"]

/-- Node kinds refused anywhere, matched as substrings of the kind name. -/
def bannedKindParts : List String :=
  ["interpolatedStr", "dbgTrace", "nativeDecide", "bvDecide", "quot", "Quot",
   "sorry", "set_option", "unsafe", "partial", "opaque", "axiom", "evalCmd", "runCmd"]

def isPrefixOfStr (p s : String) : Bool := p.isPrefixOf s

def containsStr (s part : String) : Bool :=
  (s.splitOn part).length > 1

structure State where
  violations : Array String := #[]

abbrev M := ReaderT FileMap (StateM State)

def report (stx : Syntax) (msg : String) : M Unit := do
  let fm ← read
  let where_ := match stx.getPos? with
    | some p => let pos := fm.toPosition p; s!"{pos.line}:{pos.column}"
    | none => "?"
  modify fun s => { s with violations := s.violations.push s!"{where_}: {msg}" }

def nameComponents (n : Name) : List String :=
  n.components.filterMap fun c => match c with
    | .str _ s => some s
    | _ => none

/-- The attribute name inside an `attrInstance`. -/
def attrName (attr : Syntax) : String :=
  if attr.isOfKind ``Attr.simple then attr[0].getId.toString
  else match attr.getKind with
    | .str _ s => s
    | k => k.toString

partial def walk (stx : Syntax) : M Unit := do
  match stx with
  | .missing => report stx "parse produced a missing node"
  | .atom _ val =>
    if bannedAtoms.contains val then report stx s!"token `{val}`"
  | .ident _ _ val _ =>
    for c in nameComponents val do
      if bannedNames.contains c then report stx s!"identifier `{val}` uses `{c}`"
  | .node _ kind args =>
    let k := kind.toString
    for part in bannedKindParts do
      if containsStr k part then report stx s!"syntax `{k}`"
    if kind == nameLitKind then report stx "name literal"
    if kind == strLitKind then
      if let some v := stx.isLit? strLitKind then
        if isPrefixOfStr "r" v then report stx "raw string literal"
    if kind == ``Term.attrInstance then
      unless args[0]![0]!.getNumArgs == 0 do
        report stx "scoped or local attribute"
      let a := attrName args[1]!
      unless allowedAttrs.contains a do report stx s!"attribute `{a}`"
    if kind == ``Command.optDeriving then
      for c in stx.getArgs do
        for id in c.topDown do
          if id.isIdent && !allowedDeriving.contains id.getId.toString then
            report id s!"deriving `{id.getId}`"
    for a in args do walk a

/-- Namespaces with scoped syntax in the imported environment. -/
def scopedSyntaxNamespaces (env : Environment) : NameSet :=
  let st := parserExtension.ext.getState env
  st.scopedEntries.map.fold (init := {}) fun acc ns _ => acc.insert ns

/-- What the parser needs to know about scopes: one frame per open
`namespace`/`section` component (`some ns` for a namespace), and every
namespace named in an `open`. -/
structure Scopes where
  frames : List (Option Name) := []
  opened : List Name := []

def Scopes.namespaces (sc : Scopes) : List Name := sc.frames.filterMap id

def Scopes.current (sc : Scopes) : Name := sc.namespaces.head?.getD .anonymous

partial def checkCommand (scopedNs : NameSet) (sc : Scopes) (cmd : Syntax) : M Scopes := do
  let kind := cmd.getKind
  if kind == ``Command.declaration then
    let decl := cmd[1]
    unless allowedDeclKinds.contains decl.getKind do
      report cmd s!"declaration kind `{decl.getKind}`"
    return sc
  else if kind == ``Command.mutual then
    for c in cmd[1].getArgs do discard <| checkCommand scopedNs sc c
    return sc
  else if kind == ``Command.in then
    -- `a in b` is `section a b end`.
    let inner ← checkCommand scopedNs { sc with frames := none :: sc.frames } cmd[0]
    discard <| checkCommand scopedNs inner cmd[2]
    return sc
  else if kind == ``Command.deriving then
    for x in cmd[2].topDown do
      if x.isIdent && !allowedDeriving.contains x.getId.toString then
        report x s!"deriving `{x.getId}`"
    return sc
  else if kind == ``Command.namespace then
    -- `namespace A.B` enters A, then A.B, and activates scoped entries of each.
    let mut acc := sc.current
    let mut frames := sc.frames
    for c in cmd[1].getId.componentsRev.reverse do
      acc := acc ++ c
      if scopedNs.contains acc then report cmd s!"namespace `{acc}` has scoped syntax"
      frames := some acc :: frames
    return { sc with frames }
  else if kind == ``Command.section then
    let n := (cmd.find? (·.isIdent)).map (·.getId) |>.getD .anonymous
    let k := max 1 n.getNumParts
    return { sc with frames := List.replicate k none ++ sc.frames }
  else if kind == ``Command.end then
    let n := (cmd.find? (·.isIdent)).map (·.getId) |>.getD .anonymous
    return { sc with frames := sc.frames.drop (max 1 n.getNumParts) }
  else if kind == ``Command.open then
    -- `open N` can resolve to N under any enclosing or opened namespace.
    let mut opened := sc.opened
    for x in cmd.topDown do
      if x.isIdent then
        let n := x.getId
        let bases := .anonymous :: (sc.namespaces ++ sc.opened)
        for base in bases do
          if scopedNs.contains (base ++ n) then
            report x s!"`open {n}` can activate scoped syntax from `{base ++ n}`"
        opened := n :: opened
    return { sc with opened }
  else if scopingKinds.contains kind then
    return sc
  else
    report cmd s!"command `{kind}`"
    return sc

def checkHeader (header : Syntax) : M (Array Import) := do
  -- Module.header: [module] [prelude] import*
  if !header[0].isNone then report header "`module` header"
  if !header[1].isNone then report header "`prelude`"
  let mut imports : Array Import := #[{ module := `Init }]
  for imp in header[2].getArgs do
    let mod := imp[4].getId
    if !imp[0].isNone || !imp[1].isNone || !imp[3].isNone then
      report imp "import modifier"
    match mod.getRoot with
    | r => if allowedImportRoots.contains r then imports := imports.push { module := mod }
           else report imp s!"import `{mod}`"
  return imports

def run (path : System.FilePath) : IO UInt32 := do
  let input ← IO.FS.readFile path
  let inputCtx := mkInputContext input path.toString
  let (header, mps, msgs) ← parseHeader inputCtx
  let (imports, st) := (checkHeader header.raw).run inputCtx.fileMap |>.run {}
  if msgs.hasErrors || !st.violations.isEmpty then
    for m in msgs.toList do IO.eprintln (← m.toString)
    for v in st.violations do IO.eprintln s!"check-ast: {path}:{v}"
    return 2
  -- Init and Std come from the toolchain (`lean --print-prefix` or $LEAN_SYSROOT).
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules imports {} (loadExts := true)
  let scopedNs := scopedSyntaxNamespaces env
  let pmctx : ParserModuleContext := { env, options := {} }
  let mut mps := mps
  let mut msgs := msgs
  let mut st := st
  let mut scopes : Scopes := {}
  repeat
    let (cmd, mps', msgs') := parseCommand inputCtx pmctx mps msgs
    mps := mps'
    msgs := msgs'
    let (ns', st') := ((do
        let r ← checkCommand scopedNs scopes cmd
        walk cmd
        return r) : M _).run inputCtx.fileMap |>.run st
    scopes := ns'
    st := st'
    if isTerminalCommand cmd then
      unless cmd.isOfKind ``Command.eoi do
        let ((), st') := (report cmd s!"command `{cmd.getKind}`" : M Unit).run inputCtx.fileMap |>.run st
        st := st'
      break
  if !inputCtx.atEnd mps.pos then
    st := { st with violations := st.violations.push "unparsed input after the last command" }
  for m in msgs.toList do
    if m.severity == .error then IO.eprintln (← m.toString)
  for v in st.violations do IO.eprintln s!"check-ast: {path}:{v}"
  if msgs.hasErrors || !st.violations.isEmpty then
    IO.eprintln s!"check-ast: {path}: refused"
    return 2
  IO.println s!"ok {path}: passes the AST policy"
  return 0

end CheckAst

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    try CheckAst.run path
    catch e => IO.eprintln s!"check-ast: {e}"; return 1
  | _ => IO.eprintln "usage: check-ast <file.lean>"; return 1
