-- Fixture: same as PHelperA except the helper's proof. Must hash differently.
namespace PGFixture

theorem helper : ∀ (n x : Nat), x + n = n + x := fun n x => (Nat.add_comm n x).symm

theorem target : ∀ (n x : Nat), x + n = n + x := helper

end PGFixture
