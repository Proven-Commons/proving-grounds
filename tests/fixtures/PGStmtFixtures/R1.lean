-- Reduction fixture: main : H1 → H2 → (1 + 1 = 2), the parent target S1_target.
-- H1 is a genuine step (a general law instantiated at 1), not the target itself.
def H1 : Prop := ∀ n : Nat, n + n = 2 * n
def H2 : Prop := 3 + 3 = 6

theorem main : H1 → H2 → (1 + 1 = 2) := fun h1 _ => h1 1
