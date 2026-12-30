import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5_H2_R1_H1_R1

-- Step Grimm.grimm_conjecture.R1.H2.R1.H2.R2.H2.R5.H2.R1.H1.R1.H2: hypothesis H2 of reduction reductions/Grimm.grimm_conjecture.R1.H2.R1.H2.R2.H2.R5.H2.R1.H1.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R5_H2_R1_H1_R1.H2
  intro z0 z1 hh0 hh1 hh2 hh3 hh4 hh5
  exfalso
  omega
