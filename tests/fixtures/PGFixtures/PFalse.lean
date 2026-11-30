-- Fixture: must be rejected (custom axiom proving a false statement).
namespace PGFixture

axiom bad : (1 : Nat) = 2

theorem target : (1 : Nat) = 2 := bad

end PGFixture
