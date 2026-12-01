-- Fixture: uses `propext` and `Quot.sound` (through `funext`) but not
-- `Classical.choice`, so both axiom profiles accept it.
namespace PGFixture

theorem target : (fun x : Nat => x + 0) = (fun x => x) ∧ ((True ∧ True) = True) :=
  ⟨funext fun _ => rfl, propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩⟩

end PGFixture
