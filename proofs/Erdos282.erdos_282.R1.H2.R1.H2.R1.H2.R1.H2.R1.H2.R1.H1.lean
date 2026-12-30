import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos282.erdos_282.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos282.erdos_282.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b h1 h2
  exact absurd h1 h2
