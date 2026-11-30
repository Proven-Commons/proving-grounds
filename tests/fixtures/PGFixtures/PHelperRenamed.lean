-- Fixture: PHelperA with the helper renamed. Must hash the same as PHelperA.
namespace PGFixture

theorem commHelper : ∀ (k y : Nat), y + k = k + y := fun k y => Nat.add_comm y k

theorem target : ∀ (n x : Nat), x + n = n + x := commHelper

end PGFixture
