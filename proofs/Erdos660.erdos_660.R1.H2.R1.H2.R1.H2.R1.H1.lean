import OMAReductions.R_Erdos660_erdos_660_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos660.erdos_660.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos660.erdos_660.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos660_erdos_660_R1_H2_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1 hh2
  exfalso
  exact hh1 hh0
