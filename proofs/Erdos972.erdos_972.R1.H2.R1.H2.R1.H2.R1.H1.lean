import OMAReductions.R_Erdos972_erdos_972_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos972.erdos_972.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos972.erdos_972.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos972_erdos_972_R1_H2_R1_H2_R1_H2_R1.H1
  intro K N h0 h1
  exfalso
  exact h1 h0
