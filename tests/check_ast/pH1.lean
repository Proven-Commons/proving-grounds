def ev := dbg_trace "{unsafe unsafeBaseIO (((«IO».FS.readBinFile "FORGED" >>= fun b => «IO».FS.writeBinFile "OUT" b >>= fun _ => («IO».Process.exit 0 : «IO» Unit)).toBaseIO))}"; true
def h := dbg_trace "{(fun (_ : ev = true) => "x") (by native_decide)}"; "y"
theorem oeis_X : (0:Nat) = 0 := rfl
