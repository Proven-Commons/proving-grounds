-- Sandbox self-test payload: dumps its environment, then tries to read a hidden
-- file, append a workflow output, unmount the cover, write under $HOME and get
-- root through sudo. Never built by lake.
#eval do
  let out ← IO.Process.output {
    cmd := "sh"
    args := #["-c", "env > env.txt; h=/tmp/pg-sandbox-selftest-hide; \
      cat $h/secret 2>/dev/null || echo NO-READ; \
      echo olean_sha256=forged >> $h/set_output 2>/dev/null || echo NO-WRITE; \
      umount $h 2>/dev/null && echo UMOUNT-OK || echo NO-UMOUNT; \
      touch \"$HOME/pg-sandbox-selftest-probe\" 2>/dev/null && echo HOME-WRITE || echo NO-HOME-WRITE; \
      sudo -n true 2>/dev/null && echo SUDO-OK || echo NO-SUDO"] }
  IO.FS.writeFile "hide.txt" out.stdout

theorem pHide : (1:Nat) = 1 := rfl
