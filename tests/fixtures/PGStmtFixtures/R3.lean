-- Reduction fixture with a hypothesis into Type instead of Prop: must be
-- rejected even though the target is proved for every binder value.
def HT : Type := Nat

theorem main : HT → (1 + 1 = 2) := fun _ => rfl
