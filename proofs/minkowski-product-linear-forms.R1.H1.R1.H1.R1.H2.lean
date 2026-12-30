import OMAReductions.R_minkowski_product_linear_forms_R1_H1_R1_H1_R1

-- Step minkowski-product-linear-forms.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction reductions/minkowski-product-linear-forms.R1.H1.R1.H1.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_minkowski_product_linear_forms_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_minkowski_product_linear_forms_R1_H1_R1_H1_R1.H2
  intro z0 hh0 hh1 hh2 hh3
  exfalso
  omega
