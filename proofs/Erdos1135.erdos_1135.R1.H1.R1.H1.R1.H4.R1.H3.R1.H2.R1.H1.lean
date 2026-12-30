import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a2c212db41a13dbbef496be73b0e9060062f8b1/reductions/Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H4.R1.H3.R1.H2.R1.lean
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1
  intro n h2 _ _ hmem
  exfalso
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hmod := Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 262144)
  omega
