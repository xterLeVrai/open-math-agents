import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H2_R1_H2_R1

-- Step BingBorsuk.bing_borsuk_conjecture.R2.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
