import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos162.erdos_162.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
