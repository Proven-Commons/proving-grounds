-- Fixture: excluded middle, which depends on `Classical.choice`. Accepted under
-- the default axiom profile, rejected under `--axioms constructive`.
namespace PGFixture

theorem target : ∀ p : Prop, p ∨ ¬p := Classical.em

end PGFixture
