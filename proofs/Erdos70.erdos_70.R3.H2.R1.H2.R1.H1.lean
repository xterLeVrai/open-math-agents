import OMAReductions.R_Erdos70_erdos_70_R3_H2_R1_H2_R1

-- Step Erdos70.erdos_70.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos70.erdos_70.R3.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1.H1
  intro n hmod h2 hodd
  rcases hodd with ⟨k, hk⟩
  omega
