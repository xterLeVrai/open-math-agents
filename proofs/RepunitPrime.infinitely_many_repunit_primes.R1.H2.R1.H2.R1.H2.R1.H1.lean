import OMAReductions.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1_H2_R1_H2_R1

-- Step RepunitPrime.infinitely_many_repunit_primes.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/RepunitPrime.infinitely_many_repunit_primes.R1.H2.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_RepunitPrime_infinitely_many_repunit_primes_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2
  exact absurd h1 h2
