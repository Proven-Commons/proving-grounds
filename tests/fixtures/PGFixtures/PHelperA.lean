-- Fixture: proof through a local helper lemma.
namespace PGFixture

theorem helper : ∀ (n x : Nat), x + n = n + x := fun n x => Nat.add_comm x n

theorem target : ∀ (n x : Nat), x + n = n + x := helper

end PGFixture
