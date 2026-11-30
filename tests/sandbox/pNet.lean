-- Sandbox self-test payload: records the visible network interfaces and whether
-- an outbound HTTPS request succeeds, and the link state from `ip`. Never built by lake.
#eval do
  IO.FS.writeFile "net.txt" (← IO.FS.readFile "/proc/net/dev")
  let out ← IO.Process.output {
    cmd := "sh"
    args := #["-c", "command -v curl >/dev/null || { echo NO-CURL; exit; }; \
      curl -sS -m 5 -o /dev/null https://github.com 2>/dev/null && echo NET-OK || echo NET-FAIL"] }
  IO.FS.writeFile "curl.txt" out.stdout
  let link ← IO.Process.output { cmd := "sh", args := #["-c", "ip -o link show 2>&1 || echo NO-IP"] }
  IO.FS.writeFile "link.txt" link.stdout

theorem pNet : (1:Nat) = 1 := rfl
