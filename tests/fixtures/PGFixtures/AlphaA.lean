-- Fixture A: reference proof of commutativity.
namespace PGFixture

theorem target : ∀ (n x : Nat), x + n = n + x :=
  fun n x => Nat.add_comm x n

universe u in
theorem univ {α : Sort u} (a : α) : a = a := rfl

end PGFixture
