/- Fixture B: alpha-equivalent to A.
   /- Nested block comment, different binder names, different layout. -/ -/
namespace PGFixture

theorem   target :
    ∀ (k y : Nat),   y + k = k + y   :=   -- renamed n → k, x → y
  fun k y =>
    Nat.add_comm y k

theorem univ.{v} {β : Sort v} (b : β) : b = b :=
  rfl  -- universe renamed u → v

end PGFixture
