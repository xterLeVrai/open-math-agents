import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1 hh2 hh3 hh4
  exfalso
  exact hh1 hh0
