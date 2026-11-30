-- check-ast positive control: deriving clauses and `deriving instance`.
namespace PGCheck

inductive Shape where
  | circle (r : Nat)
  | square (s : Nat)
  deriving DecidableEq, Repr

structure Pair where
  a : Nat
  b : Nat
  deriving BEq

deriving instance Hashable for Pair

theorem shape_ne : Shape.circle 1 ≠ Shape.square 1 := by decide

end PGCheck
