-- Fixture: must be rejected (local `partial def`, which the kernel sees as opaque).
namespace PGFixture

partial def loop (n : Nat) : Nat := if n = 0 then 0 else loop (n - 1)

theorem target : loop = loop := rfl

end PGFixture
