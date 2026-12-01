/-
Legendre's Conjecture (problems/uma_legendre_conjecture.json):
"There is always a prime between n^2 and (n+1)^2 for every positive integer n."

Pure core Lean (no Mathlib). "Between" is strict; since neither `n^2` nor
`(n+1)^2` is prime for `n ≥ 1`, this is equivalent to the non-strict reading.
`p` is prime iff `2 ≤ p` and its only divisors are `1` and `p` (equivalent to
Mathlib's `Nat.Prime`).
-/

def uma_legendre_conjecture_target : Prop :=
  ∀ n : Nat, 0 < n →
    ∃ p : Nat, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      (2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)
