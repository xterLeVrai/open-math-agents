import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R1.H1.R2.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos30.erdos_30.R2.H2.R1.H1.R2.H3.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1 hh2 hh3 hh4
  exfalso
  exact hh1 hh0
