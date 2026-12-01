/-
Goldbach's Conjecture (problems/uma_goldbach_conjecture.json):
"Every even integer greater than 2 is the sum of two primes."

Pure core Lean (no Mathlib). `p` is prime iff `2 ≤ p` and its only divisors
are `1` and `p` (equivalent to Mathlib's `Nat.Prime`); written out inline so
the pinned target depends on no helper declarations.
-/

def uma_goldbach_conjecture_target : Prop :=
  ∀ n : Nat, 2 < n → n % 2 = 0 →
    ∃ p q : Nat,
      (2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p) ∧
      (2 ≤ q ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q) ∧
      p + q = n
