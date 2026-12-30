import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro z0 hh0 hh1 hh2
  exfalso
  exact hh1 hh0
