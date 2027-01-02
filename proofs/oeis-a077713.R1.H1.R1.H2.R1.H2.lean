import OMAReductions.R_oeis_a077713_R1_H1_R1_H2_R1

-- Step oeis-a077713.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a077713_R1_H1_R1_H2_R1.H2 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
