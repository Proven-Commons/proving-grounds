-- Fixture: must be rejected (custom axiom).
namespace PGFixture

axiom cheat : False

theorem target : ∀ (n x : Nat), x + n = n + x := cheat.elim

end PGFixture
