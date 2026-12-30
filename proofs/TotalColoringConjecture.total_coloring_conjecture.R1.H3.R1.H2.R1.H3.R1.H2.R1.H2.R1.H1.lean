import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1
  intro z0 z1 hh0 hh1 hh2
  exfalso
  exact hh1 hh0
