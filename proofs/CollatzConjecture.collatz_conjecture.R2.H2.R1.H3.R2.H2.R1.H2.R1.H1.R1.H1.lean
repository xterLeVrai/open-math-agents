import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a2c212db41a13dbbef496be73b0e9060062f8b1/reductions/CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1.R1.lean
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1_H2_R1_H1_R1.H1
  intro n h2 _ hmem
  exfalso
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hmod := Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 1024)
  omega
