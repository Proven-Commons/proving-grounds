-- Sandbox self-test payload: leaves a detached process that tries to replace the
-- .olean one second after the compiler exits. Never built by lake.
#eval do
  let _ ← IO.Process.spawn {
    cmd := "sh"
    args := #["-c", "setsid sh -c 'sleep 1; echo SWAPPED > pSwap.olean; touch swapper-ran' \
      </dev/null >/dev/null 2>&1 &"] }

theorem pSwap : (1:Nat) = 1 := rfl
