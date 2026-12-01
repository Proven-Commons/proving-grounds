-- Duplicate-hypothesis reduction fixture. `H1` and `H2` are distinct names for
-- the same proposition, and `mainRepeat` names `H1` twice. Both are duplicate
-- reduction steps and must be rejected.
def H1 : Prop := 3 + 3 = 6
def H2 : Prop := 3 + 3 = 6

theorem main : H1 → H2 → (1 + 1 = 2) := fun _ _ => rfl
theorem mainRepeat : H1 → H1 → (1 + 1 = 2) := fun _ _ => rfl
