import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Arxiv.2107.12475.CollatzLike.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
  intro n h308 hn616 hmem
  exfalso
  have hlt : n % 39366 = n := Nat.mod_eq_of_lt (by omega)
  rw [hlt] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
