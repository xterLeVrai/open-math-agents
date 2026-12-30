import OMAReductions.R_oeis_a007531_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a007531.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/oeis-a007531.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a007531_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a007531_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1
  intro z0 z1 hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 hh9 hh10 hh11 hh12 hh13
  exfalso
  omega
