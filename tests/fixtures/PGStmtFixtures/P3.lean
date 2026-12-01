-- Proof-module fixture for the mismatch case: defines S2_target itself and
-- proves it. check-statement must reject this against S2, whose module does
-- not define S2_target.
def S2_target : Prop := 2 + 2 = 4

theorem S2 : S2_target := rfl
