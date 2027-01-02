import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1004.erdos_1004.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
