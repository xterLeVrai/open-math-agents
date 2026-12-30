import OMAReductions.R_oeis_a092938_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a092938.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/oeis-a092938.R1.H1.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a092938_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2 h3
  norm_num at h3
  omega
