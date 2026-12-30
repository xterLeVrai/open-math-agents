import OMAReductions.R_Erdos51_erdos_51_R3_H2_R1_H2_R1

-- Step Erdos51.erdos_51.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos51.erdos_51.R3.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos51_erdos_51_R3_H2_R1_H2_R1.H1
  intro z0 hh0 hh1
  exfalso
  exact hh1 hh0
