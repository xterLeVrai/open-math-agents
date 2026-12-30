import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Step Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
  intro z0 hh0 hh1 hh2 hh3
  exfalso
  exact hh1 hh0
