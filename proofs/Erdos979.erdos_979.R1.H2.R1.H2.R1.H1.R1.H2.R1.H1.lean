import OMAReductions.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos979.erdos_979.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos979.erdos_979.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos979_erdos_979_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1
  intro z0 z1 hh0 hh1
  exfalso
  exact hh1 hh0
