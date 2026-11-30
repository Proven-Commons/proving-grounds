-- Fixture: must be rejected (local `@[implemented_by]` with an `unsafe` implementation).
namespace PGFixture

unsafe def fastImpl : Nat := 1

@[implemented_by fastImpl] def slow : Nat := 0

theorem target : slow = 0 := rfl

end PGFixture
