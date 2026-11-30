-- Fixture: same statement as A, structurally different proof term.
namespace PGFixture

theorem target : ∀ (n x : Nat), x + n = n + x :=
  fun n x => (Nat.add_comm n x).symm

end PGFixture
