import OMAReductions.R_Erdos572_erdos_572_R3_H2_R1_H2_R1

-- Step Erdos572.erdos_572.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos572.erdos_572.R3.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos572_erdos_572_R3_H2_R1_H2_R1.H1
  intro z0 z1 hh0 hh1 hh2
  exfalso
  exact hh1 hh0
