import OMAReductions.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos962.erdos_962.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos962.erdos_962.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1
  exfalso
  exact hh1 hh0
