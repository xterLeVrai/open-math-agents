import FormalConjectures.Wikipedia.AgohGiuga

/-! Shorter proof of `AgohGiuga.isStrongGiuga_iff`. -/

/- Shorter proof of `AgohGiuga.isStrongGiuga_iff`.
Original proof: @TheWaler. Earlier shortening: @vailKAKO. -/

open AgohGiuga
open scoped Nat

private lemma dvd_iff {a M : ℕ} (ha : a ≠ 0)
    (h : ∀ p ∈ a.primeFactors, p ∣ M → ¬ p ∣ a / p) :
    a ∣ M ↔ Squarefree a ∧ ∀ p ∈ a.primeFactors, p ∣ M := by
  refine ⟨fun hd => ⟨Nat.squarefree_iff_prime_squarefree.mpr fun p hp ⟨k, hk⟩ => ?_,
      fun p hp => (Nat.dvd_of_mem_primeFactors hp).trans hd⟩,
    fun ⟨hs, hall⟩ => ?_⟩
  · have hpa : p ∣ a := ⟨p * k, by linarith⟩
    have hm := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩
    exact h p hm (hpa.trans hd) ⟨k, by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]⟩
  · rcases eq_or_ne M 0 with rfl | hM
    · exact dvd_zero _
    · rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hM]
      exact fun p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp, hM⟩

private lemma sum_zmod {a p : ℕ} (hp : p.Prime) (hpa : p ∣ a) (ha1 : 1 < a) :
    ((∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) =
      if p - 1 ∣ a - 1 then -((a / p : ℕ) : ZMod p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) = ∑ i ∈ Finset.range a, i ^ (a - 1) := by
    rw [show Finset.range a = insert 0 (Finset.Ioo 0 a) by ext x; simp; omega,
      Finset.sum_insert (by simp), zero_pow (by omega), zero_add]
  have hq : ∀ q, ((∑ i ∈ Finset.range (q * p), i ^ (a - 1) : ℕ) : ZMod p) =
      q * ∑ x : ZMod p, x ^ (a - 1) := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, Finset.sum_range_add, Nat.cast_add, ih, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      congr 1; push_cast; simp only [ZMod.natCast_self, mul_zero, zero_add]
      rw [← Fin.sum_univ_eq_sum_range]
      exact (Finset.sum_bij (fun (x : ZMod p) _ => ⟨x.val, x.val_lt⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => ZMod.val_injective p (congrArg Fin.val h))
        (fun i _ => ⟨i, Finset.mem_univ _, Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩)
        (fun x _ => by simp)).symm
  have hu : ∑ x : ZMod p, x ^ (a - 1) = if p - 1 ∣ a - 1 then -1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add]
    have : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (a - 1) =
        ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ (a - 1) := by
      refine (Finset.sum_nbij (fun u : (ZMod p)ˣ => (u : ZMod p))
        (fun u _ => by simp [u.ne_zero]) (fun _ _ _ _ h => Units.ext h)
        (fun x hx => ⟨Units.mk0 x (Finset.ne_of_mem_erase hx), by simp⟩) (fun _ _ => rfl)).symm
    rw [this]; simpa using FiniteField.sum_pow_units (ZMod p) (a - 1)
  rw [h0]; nth_rw 1 [← Nat.div_mul_cancel hpa]; rw [hq, hu]; split_ifs <;> simp

theorem OMA.solution : type_of% @AgohGiuga.isStrongGiuga_iff := by
  intro a ha
  have ha0 : a ≠ 0 := by have := ha.1; omega
  have hgiuga : ∀ p ∈ a.primeFactors,
      p ∣ 1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) ↔
        (p - 1 ∣ a - 1) ∧ ((a / p : ℕ) : ZMod p) = 1 := fun p hp => by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      sum_zmod this.out (Nat.dvd_of_mem_primeFactors hp) ha.1]
    split_ifs with h <;> simp [h, add_neg_eq_zero]
    exact eq_comm
  set S : ℕ := ∑ p ∈ a.primeFactors, a / p
  have hS : ∀ p ∈ a.primeFactors, ((S : ℕ) : ZMod p) = ((a / p : ℕ) : ZMod p) := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpr⟩
    rw [Nat.cast_sum, Finset.sum_eq_single p]
    · intro q hq hqp
      rw [ZMod.natCast_eq_zero_iff]
      exact ((Nat.coprime_primes hpr (Nat.prime_of_mem_primeFactors hq)).mpr hqp.symm).dvd_of_dvd_mul_right
        (by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq)]; exact Nat.dvd_of_mem_primeFactors hp)
    · exact fun h => absurd hp h
  have hS1 : 1 ≤ S := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr ha.1
    exact le_trans (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
  have hpsum : ∀ p ∈ a.primeFactors, p ∣ S - 1 ↔ ((a / p : ℕ) : ZMod p) = 1 := fun p hp => by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hS1, Nat.cast_one, hS p hp, sub_eq_zero]
  have hrat : (∃ n : ℕ, ∑ p ∈ a.primeFactors, (1 / p : ℚ) - 1 / a = n) ↔ a ∣ S - 1 := by
    refine exists_congr fun n => ?_
    rw [← mul_right_inj' (Nat.cast_ne_zero.mpr ha0), mul_sub, Finset.mul_sum,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr ha0)]
    have : ∑ p ∈ a.primeFactors, (a : ℚ) * (1 / p) = S := by
      push_cast [S]; refine Finset.sum_congr rfl fun p hp => ?_
      rw [mul_one_div, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm
    rw [this, ← Nat.cast_one, ← Nat.cast_sub hS1, ← Nat.cast_mul, Nat.cast_inj, eq_comm]
  have hndvd : ∀ p ∈ a.primeFactors, ((a / p : ℕ) : ZMod p) = 1 → ¬ p ∣ a / p := fun p hp h1 hd => by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at h1; exact zero_ne_one h1
  rw [IsStrongGiuga, and_iff_right ha,
    dvd_iff ha0 (fun p hp h => hndvd p hp ((hgiuga p hp).mp h).2),
    korselts_criterion a ha, hrat,
    dvd_iff ha0 (fun p hp h => hndvd p hp ((hpsum p hp).mp h))]
  simp only [Nat.mem_primeFactors]
  aesop
