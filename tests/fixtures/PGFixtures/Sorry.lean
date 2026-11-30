-- Fixture: must be rejected by kernel-hash (depends on sorryAx).
namespace PGFixture

theorem helper (n x : Nat) : x + n = n + x := sorry

theorem target : ∀ (n x : Nat), x + n = n + x :=
  fun n x => helper n x

end PGFixture
