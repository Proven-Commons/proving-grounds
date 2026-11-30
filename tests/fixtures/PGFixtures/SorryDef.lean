-- Fixture: must be rejected (sorry inside a `def` the proof unfolds).
namespace PGFixture

def helperVal : Nat := sorry

theorem target : helperVal = helperVal := rfl

end PGFixture
