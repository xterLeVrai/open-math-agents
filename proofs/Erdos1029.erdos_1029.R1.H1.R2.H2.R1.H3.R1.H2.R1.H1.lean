import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1_H3_R1_H2_R1

-- Step Erdos1029.erdos_1029.R1.H1.R2.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos1029.erdos_1029.R1.H1.R2.H2.R1.H3.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R1_H3_R1_H2_R1.H1
  intro z0 hh0 hh1
  exfalso
  exact hh1 hh0
