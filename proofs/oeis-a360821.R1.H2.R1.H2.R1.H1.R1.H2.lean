import OMAReductions.R_oeis_a360821_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a360821.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction reductions/oeis-a360821.R1.H2.R1.H2.R1.H1.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a360821_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a360821_R1_H2_R1_H2_R1_H1_R1.H2
  intro z0 z1 hh0 hh1 hh2 hh3 hh4 hh5 hh6
  exfalso
  omega
