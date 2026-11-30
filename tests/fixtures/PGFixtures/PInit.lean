-- Fixture: an `initialize` side effect. kernel-hash must import this without running it.
namespace PGFixture

initialize initRan : Unit ← IO.FS.writeFile "kernel-hash-init-ran.marker" ""

theorem target : (1 : Nat) = 1 := rfl

end PGFixture
