import OMAReductions.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos979.erdos_979.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos979.erdos_979.R2.H2.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro k h1 h2
  exact absurd h1 h2
