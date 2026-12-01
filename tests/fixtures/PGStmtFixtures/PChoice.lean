-- Classical fixture: proves S1_target through excluded middle, so it depends
-- on `Classical.choice`. Accepted by default, rejected by --axioms constructive.
theorem S1 : 1 + 1 = 2 := (Classical.em True).elim (fun _ => rfl) (fun _ => rfl)
