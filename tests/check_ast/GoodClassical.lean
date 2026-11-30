-- check-ast positive control: classical logic in a section with variables.
section
variable (p q : Prop)

theorem em_demo : p ∨ ¬p := Classical.em p

theorem dne (h : ¬¬p) : p := Classical.byContradiction h

open Classical in
theorem by_cases_demo : (p → q) → (¬p → q) → q := fun h1 h2 =>
  (em p).elim h1 h2
end
