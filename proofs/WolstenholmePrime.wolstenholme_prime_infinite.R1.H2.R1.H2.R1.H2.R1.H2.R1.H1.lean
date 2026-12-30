import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step WolstenholmePrime.wolstenholme_prime_infinite.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/WolstenholmePrime.wolstenholme_prime_infinite.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2
  exact absurd h1 h2
