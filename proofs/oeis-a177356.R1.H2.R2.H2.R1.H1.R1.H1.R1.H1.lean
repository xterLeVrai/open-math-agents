import OMAReductions.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1_H1_R1

-- Step oeis-a177356.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction reductions/oeis-a177356.R1.H2.R2.H2.R1.H1.R1.H1.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a177356_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1
  intro z0 z1 z2 hh0 hh1 hh2 hh3 hh4
  exfalso
  omega
