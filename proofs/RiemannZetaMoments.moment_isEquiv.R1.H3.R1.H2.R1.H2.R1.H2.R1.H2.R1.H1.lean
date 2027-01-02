import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step RiemannZetaMoments.moment_isEquiv.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
