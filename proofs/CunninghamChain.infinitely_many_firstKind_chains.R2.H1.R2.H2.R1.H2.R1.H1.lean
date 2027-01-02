import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2_H2_R1_H2_R1

-- Step CunninghamChain.infinitely_many_firstKind_chains.R2.H1.R2.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
