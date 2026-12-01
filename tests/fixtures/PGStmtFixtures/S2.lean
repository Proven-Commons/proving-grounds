-- Statement-module mismatch fixture: defines no S2_target. A proof module
-- defining its own S2_target must not substitute for the pinned statement.
def unrelated : Prop := 2 + 2 = 4
