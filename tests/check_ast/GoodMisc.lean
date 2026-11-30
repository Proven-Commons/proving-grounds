-- check-ast positive control: plain declarations and scoping commands.
import Std

namespace PGCheck

universe u

structure Point where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

inductive Color where
  | red | green
  deriving BEq, Inhabited

deriving instance Hashable for Color

class HasZero (α : Type u) where
  zero : α

instance : HasZero Nat := ⟨0⟩

abbrev Two : Nat := 2

def double (n : Nat) : Nat := n + n

@[simp] theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double; omega

section
variable {α : Type u}

theorem em_demo (p : Prop) : p ∨ ¬p := Classical.em p

theorem id_eq (a : α) : id a = a := rfl
end

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

open Nat in
theorem succ_demo (n : Nat) : succ n = n + 1 := rfl

example : "hello".length = 5 := by decide

theorem bnot_demo : (!true) = false := rfl

theorem char_demo : 'a'.toNat = 97 := by decide

end PGCheck
