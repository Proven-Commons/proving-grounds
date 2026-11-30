-- Fixture: must be rejected (`native_decide` adds a compiler-trust axiom).
namespace PGFixture

theorem target : 10 * 10 = 100 := by native_decide

end PGFixture
