import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1029.erdos_1029.R2.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0 v1
  intro hh0
  intro hh1
  exfalso
  try clear v0
  try clear v1
  omega
