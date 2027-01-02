import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H1: contradictory hypotheses (list_parity)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro v0 v1
  intro hh0
  intro hh1
  intro hh2
  exfalso
  try clear hh1
  try clear v0
  try clear v1
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hh2
  omega
