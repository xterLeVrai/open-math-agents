import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step LatinSquare.latinSquareNearTransversal.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/LatinSquare.latinSquareNearTransversal.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1
  intro z0 z1 z2 z3 hh0 hh1 hh2
  exfalso
  exact hh1 hh0
