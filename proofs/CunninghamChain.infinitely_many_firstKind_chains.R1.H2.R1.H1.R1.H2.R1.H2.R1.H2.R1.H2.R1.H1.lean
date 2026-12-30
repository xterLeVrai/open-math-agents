import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L h1 h2
  exact absurd h1 h2
