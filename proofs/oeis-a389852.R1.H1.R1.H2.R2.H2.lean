import OMAReductions.R_oeis_a389852_R1_H1_R1_H2_R2

-- Step oeis-a389852.R1.H1.R1.H2.R2.H2
-- Adapted from merged proofs/oeis-a389852.R1.H1.R1.H2.lean (Credit: @Qwert-ly)
-- Helper local modular lemmas adapted from the merged reduction file (Credit: @pRizz).

private theorem oma_odd_local {n m : ℕ} (h3 : 3 ∣ n) (hm : Odd m) :
    (∃ d x y z : ZMod m, (n : ZMod m) + d^3 = x^3 + y^3 + z^3) := by
  obtain ⟨k, rfl⟩ := h3
  let u := ZMod.unitOfCoprime 2 hm.coprime_two_left
  let a : ZMod m := (↑u⁻¹ : ZMod m) * (k : ZMod m)
  have h2 : (2 : ZMod m) * a = k := by
    have hu : (2 : ZMod m) = u := (ZMod.coe_unitOfCoprime 2 hm.coprime_two_left).symm
    dsimp only [a]
    rw [← mul_assoc, hu]
    simp
  refine ⟨a, a + 1, a - 1, -a, ?_⟩
  push_cast
  linear_combination -3 * h2

private theorem oma_two_power_local {n : ℕ} (hn : Odd n) (k : ℕ) :
    (∃ d x y z : ZMod (2 ^ k), (n : ZMod (2 ^ k)) + d^3 = x^3 + y^3 + z^3) := by
  cases k with
  | zero =>
    let _ : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨0, 0, 0, 0, Subsingleton.elim _ _⟩
  | succ k =>
    let m := 2 ^ (k + 1)
    have hm : m ≠ 0 := by dsimp [m]; positivity
    let _ : NeZero m := ⟨hm⟩
    let u : (ZMod m)ˣ := ZMod.unitOfCoprime n (hn.coprime_two_right.pow_right _)
    have hcard : Nat.card (ZMod m)ˣ = 2 ^ k := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      dsimp [m]
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      simp
    have hcop : (Nat.card (ZMod m)ˣ).Coprime 3 := by
      rw [hcard]
      exact (by decide : Nat.Coprime 2 3).pow_left _
    obtain ⟨v, hv⟩ := (powCoprime hcop).surjective u
    have hc : (v : ZMod m) ^ 3 = (n : ZMod m) := by
      change v ^ 3 = u at hv
      simpa [u] using congrArg (fun e : (ZMod m)ˣ => (e : ZMod m)) hv
    refine ⟨0, v, 0, 0, ?_⟩
    simpa using hc.symm

private theorem oma_merge_local {n p q : ℕ} (h : p.Coprime q)
    (h1 : (∃ d x y z : ZMod p, (n : ZMod p) + d^3 = x^3 + y^3 + z^3))
    (h2 : (∃ d x y z : ZMod q, (n : ZMod q) + d^3 = x^3 + y^3 + z^3)) :
    (∃ d x y z : ZMod (p * q), (n : ZMod (p * q)) + d^3 = x^3 + y^3 + z^3) := by
  obtain ⟨d1, x1, y1, z1, h1⟩ := h1
  obtain ⟨d2, x2, y2, z2, h2⟩ := h2
  let e := ZMod.chineseRemainder h
  refine ⟨e.symm (d1, d2), e.symm (x1, x2), e.symm (y1, y2), e.symm (z1, z2), ?_⟩
  apply e.injective
  simp only [map_add, map_natCast, map_pow, RingEquiv.apply_symm_apply]
  exact Prod.ext h1 h2

private theorem oma_positive_rep_exists {m : ℕ} [NeZero m] (x : ZMod m) :
    ∃ a : ℕ, 0 < a ∧ a ≤ m ∧ (a : ZMod m) = x := by
  by_cases hz : x.val = 0
  · refine ⟨m, NeZero.pos _, le_rfl, ?_⟩
    rw [← ZMod.natCast_zmod_val x, hz, ZMod.natCast_self, Nat.cast_zero]
  · exact ⟨x.val, Nat.pos_of_ne_zero hz, x.val_lt.le, ZMod.natCast_zmod_val x⟩

private theorem oma_odd_multiple_three_local (n m : ℕ) (hn : Odd n) (h3 : 3 ∣ n) (hm : 0 < m) :
    ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hl : (∃ d x y z : ZMod m, (n : ZMod m) + d^3 = x^3 + y^3 + z^3) := by
    obtain ⟨k, q, hq, he⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    rw [he]
    exact oma_merge_local (hq.coprime_two_right.symm.pow_left k)
      (oma_two_power_local hn k) (oma_odd_local h3 hq)
  obtain ⟨d, x, y, z, hl⟩ := hl
  obtain ⟨D, D0, Dm, hD⟩ := oma_positive_rep_exists d
  obtain ⟨X, X0, Xm, hX⟩ := oma_positive_rep_exists x
  obtain ⟨Y, Y0, Ym, hY⟩ := oma_positive_rep_exists y
  obtain ⟨Z, Z0, Zm, hZ⟩ := oma_positive_rep_exists z
  refine ⟨D, X, Y, Z, D0, Dm, X0, Xm, Y0, Ym, Z0, Zm, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  simpa only [hD, hX, hY, hZ] using hl

lemma oma_odd_multiple_three (n : ℕ) (h : n % 6 = 3) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  by_cases h3 : n = 3
  · subst n
    exact ⟨101, 18, 70, 88, by decide⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, 0 < t ∧ n = 6 * t + 3 :=
    ⟨n / 6, by omega, by omega⟩
  let z := 3 * t ^ 3 + 12 * t ^ 2 + 14 * t + 4
  refine ⟨z + 1, t, 3 * t ^ 2 + 8 * t + 4, z, by omega, ht, by omega, by omega, ?_⟩
  unfold z
  ring

theorem root_H2 : OMA.R_oeis_a389852_R1_H1_R1.H2 := by
  intro n _ _ h3 h2
  have h : n % 6 = 3 := by omega
  intros
  exact oma_odd_multiple_three n h

theorem child_both (h : OMA.R_oeis_a389852_R1_H1_R1.H2) :
    OMA.R_oeis_a389852_R1_H1_R1_H2_R2.H1 ∧ OMA.R_oeis_a389852_R1_H1_R1_H2_R2.H2 := by
  constructor <;> intro n hn hc hm c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 _ _ <;>
    exact h n hn hc (by omega) (by omega) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 fun m hm' =>
      oma_odd_multiple_three_local n m (Nat.odd_iff.mpr (by omega))
        (Nat.dvd_of_mod_eq_zero (by omega)) hm'

theorem OMA.solution : OMA.R_oeis_a389852_R1_H1_R1_H2_R2.H2 :=
  (child_both root_H2).2
