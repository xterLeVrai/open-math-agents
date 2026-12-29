import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H4.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R2.H3.R1.H3.R1.H3.R1.H2.R1.H4.R1.H4.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1
  intro n _ h2 _ hmem
  exfalso
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hmod := Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 8192)
  omega
