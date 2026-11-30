-- check-ast positive control: universe variables, explicit and declared.
universe u v

theorem univ_demo {α : Sort u} (a : α) : a = a := rfl

theorem univ_explicit.{w} {β : Sort w} (b : β) : b = b := rfl

def constFn {α : Sort u} {β : Sort v} (b : β) : α → β := fun _ => b
