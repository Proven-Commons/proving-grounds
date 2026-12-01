-- Swapped-hypotheses fixture: with --hypotheses H1,H2 the first binder is H2,
-- so the reduction check must fail.
def H1 : Prop := ∀ n : Nat, n + n = 2 * n
def H2 : Prop := 3 + 3 = 6

theorem main : H2 → H1 → (1 + 1 = 2) := fun _ h1 => h1 1
