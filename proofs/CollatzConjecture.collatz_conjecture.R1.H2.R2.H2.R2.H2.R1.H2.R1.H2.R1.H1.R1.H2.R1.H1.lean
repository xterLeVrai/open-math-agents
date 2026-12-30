import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction reductions/CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1
  intro z0 z1 hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8
  exfalso
  exact hh1 hh0
