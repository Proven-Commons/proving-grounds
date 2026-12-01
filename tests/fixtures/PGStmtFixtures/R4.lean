-- Self-assuming reduction fixture: the hypothesis is the parent target itself
-- (S1_target, `1 + 1 = 2`), so `main` is just `id`. A reduction must not be
-- accepted when one of its steps is the very statement being reduced, whether
-- written out directly or behind `let` / `have` / ascription wrappers that
-- the kernel unfolds away.
def H : Prop := 1 + 1 = 2
def HLet : Prop := let n := 1; n + n = 2
def HHave : Prop := have n : Nat := 1; n + n = 2
def HAsc : Prop := ((1 + 1 = 2 : Prop))

theorem main : H → (1 + 1 = 2) := id
theorem mainLet : HLet → (1 + 1 = 2) := id
theorem mainHave : HHave → (1 + 1 = 2) := id
theorem mainAsc : HAsc → (1 + 1 = 2) := id
