/-
The Twin Prime Conjecture (problems/uma_twin_prime_conjecture.json):
"There are infinitely many primes p such that p + 2 is also prime."

Pure core Lean (no Mathlib). "Infinitely many" is stated as unboundedness:
above every bound `N` there is such a `p`. `p` is prime iff `2 ≤ p` and its
only divisors are `1` and `p` (equivalent to Mathlib's `Nat.Prime`).
-/

def uma_twin_prime_conjecture_target : Prop :=
  ∀ N : Nat, ∃ p : Nat, N ≤ p ∧
    (2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p) ∧
    (2 ≤ p + 2 ∧ ∀ d : Nat, d ∣ p + 2 → d = 1 ∨ d = p + 2)
