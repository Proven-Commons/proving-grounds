-- Reduction fixture: main : H1 → H2 → (1 + 1 = 2), the parent target S1_target.
def H1 : Prop := 1 + 1 = 2
def H2 : Prop := 3 + 3 = 6

theorem main : H1 → H2 → (1 + 1 = 2) := fun h1 _ => h1
