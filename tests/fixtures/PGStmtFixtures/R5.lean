-- Vacuous reduction fixture: the hypothesis is `False`, so any target follows
-- from it and the reduction step is unprovable. It must be rejected.
def H : Prop := False

theorem main : H → (1 + 1 = 2) := fun h => h.elim
