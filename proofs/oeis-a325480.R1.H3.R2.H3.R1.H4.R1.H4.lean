import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1

-- Step oeis-a325480.R1.H3.R2.H3.R1.H4.R1.H4: hypothesis H4 of reduction oeis-a325480.R1.H3.R2.H3.R1.H4.R1
-- Credit: @jmillertasirio
-- Width-36 owner seed certificates for seeds 61 to 70
-- The certificate verifier and certificates are copied from the merged proof
-- proofs/oeis-a325480.R1.H3.R2.H3.lean, which proves all 71 width-36 seeds.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a325480.R1.H3.R2.H3.lean

open private A325480Modular.divisorChoices from OMAReductions.R_oeis_a325480_R1_H3_R2

noncomputable section
namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank
  PreparedTest.mk PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table
  cachedTable readRank compatibleWith remainingGap lowest highest
  from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace Cert

/-- Light check: the pivot rejects every cofactor, whatever the residue mask. -/
def deadAt (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (pivot : ℕ × ℤ) : Bool :=
  (remainingChoices N state pivot.2 unsel).all fun u =>
    (checkedRanks
      (((state.filter (fun a => a.1 != pivot.1)).map
        fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod*u) []
      ((state.filter (fun a => a.1 != pivot.1)).filterMap
        fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))).isNone

theorem foldl_zero {α : Type} (f : ℕ → α → ℕ) (l : List α) (h : ∀ u ∈ l, f 0 u = 0) :
    l.foldl f 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem candidateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    candidateMask N state pivot (remainingChoices N state pivot.2 unsel) allowed = 0 := by
  unfold candidateMask
  apply foldl_zero
  intro u hu
  have hu' := List.all_eq_true.mp h u hu
  simp only [Option.isNone_iff_eq_none] at hu'
  simp only [hu']
  split <;> simp_all

theorem foldl_kill {α : Type} (g : ℕ → α → ℕ) (hz : ∀ x, g 0 x = 0) (l : List α) (x : α)
    (hx : x ∈ l) (hk : ∀ m, g m x = 0) (a : ℕ) : l.foldl g a = 0 := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hk]
      exact foldl_zero g l (fun u _ => hz u)
    · exact ih hx _

theorem stateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (hp : pivot ∈ state) (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    stateMask N state unsel allowed = 0 := by
  unfold stateMask
  refine foldl_kill _ (fun x => by simp) state pivot hp (fun m => ?_) allowed
  split
  · rfl
  · exact candidateMask_dead h m

theorem siftMask_nil (N : ℕ) (rem : List ℕ) : siftMask N rem [] = [] := by
  induction rem with
  | nil => rfl
  | cons p rem ih => simp [siftMask, nextMaskStates]

theorem siftMask_cons (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N (p :: rem) states = siftMask N rem (nextMaskStates N p rem states) := by
  rw [siftMask]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, siftMask_nil]
  · rfl

theorem nextMaskStates_flat (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    nextMaskStates N p rem states = states.flatMap fun s => nextMaskStates N p rem [s] := by
  simp [nextMaskStates]

theorem siftMask_split (N : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N rem states = [] ↔ ∀ s ∈ states, siftMask N rem [s] = [] := by
  induction rem generalizing states with
  | nil =>
    cases states with
    | nil => simp [siftMask]
    | cons s t =>
      simp only [siftMask]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h s (List.mem_cons_self ..)) (by simp)
  | cons p rem ih =>
    simp only [siftMask_cons]
    rw [ih, nextMaskStates_flat]
    constructor
    · intro h s hs
      rw [ih]
      intro t ht
      exact h t (List.mem_flatMap.mpr ⟨s,hs,ht⟩)
    · intro h t ht
      obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
      exact (ih _).mp (h s hs) t ht

/-- A state is finished: its mask dies, or everything below it dies. -/
def Done (N : ℕ) (rem : List ℕ) (state : List (ℕ × ℤ)) : Prop :=
  ∀ a, stateMask N state rem a = 0 ∨ siftMask N rem [(state,stateMask N state rem a)] = []

def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)

def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)

theorem expand_sound {N p : ℕ} {rem : List ℕ} {state : List (ℕ × ℤ)}
    (h : ∀ x ∈ offsets N, valid N state x = true → Done N rem ((p,x) :: state)) (b : ℕ) :
    siftMask N (p :: rem) [(state,b)] = [] := by
  rw [siftMask_cons, siftMask_split]
  intro t ht
  simp only [nextMaskStates, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_filterMap] at ht
  obtain ⟨x,hx,hx2⟩ := ht
  split at hx2
  · rename_i hv
    split at hx2
    · cases hx2
    · rename_i hne
      cases hx2
      rcases h x hx hv b with h0 | h0
      · exact absurd h0 hne
      · exact h0
  · cases hx2

def chkKids (N p : ℕ) (f : List (ℕ × ℤ) → ℕ → Option ℕ) (state : List (ℕ × ℤ)) :
    List ℤ → ℕ → Option ℕ
  | [], c => some c
  | x :: xs, c =>
    if valid N state x then
      match f ((p,x) :: state) c with
      | none => none
      | some c' => chkKids N p f state xs c'
    else chkKids N p f state xs c

def deadIdx (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match state[k]? with
  | some pivot => deadAt N state unsel pivot
  | none => false

def chkNode (N : ℕ) : List ℕ → List (ℕ × ℤ) → ℕ → Option ℕ
  | [], state, c => if c % 16 != 0 && deadIdx N state [] (c % 16 - 1) then some (c / 16) else none
  | p :: rem, state, c =>
    if c % 16 = 0 then chkKids N p (chkNode N rem) state (offsets N) (c / 16)
    else if deadIdx N state (p :: rem) (c % 16 - 1) then some (c / 16) else none

theorem chkKids_sound {N p : ℕ} {f : List (ℕ × ℤ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P s) {state : List (ℕ × ℤ)} :
    ∀ (xs : List ℤ) (c c' : ℕ), chkKids N p f state xs c = some c' →
      ∀ x ∈ xs, valid N state x = true → P ((p,x) :: state)
  | [], _, _, _, x, hx, _ => by cases hx
  | y :: ys, c, c', h, x, hx, hv => by
    rw [chkKids] at h
    by_cases hy : valid N state y = true
    · rw [if_pos hy] at h
      cases hfy : f ((p,y) :: state) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf _ _ _ hfy
        · exact chkKids_sound hf ys c2 c' h x hx hv
    · rw [if_neg hy] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hv hy
      · exact chkKids_sound hf ys c c' h x hx hv

theorem deadIdx_done {N : ℕ} {state : List (ℕ × ℤ)} {rem : List ℕ} {k : ℕ}
    (h : deadIdx N state rem k = true) : Done N rem state := by
  unfold deadIdx at h
  split at h
  · rename_i pivot hk
    exact fun a => Or.inl (stateMask_dead (List.mem_of_getElem? hk) h a)
  · cases h

theorem chkNode_sound (N : ℕ) : ∀ (rem : List ℕ) (state : List (ℕ × ℤ)) (c c' : ℕ),
    chkNode N rem state c = some c' → Done N rem state
  | [], state, c, c', h => by
    rw [chkNode] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      exact deadIdx_done hd.2
    · cases h
  | p :: rem, state, c, c', h => by
    rw [chkNode] at h
    split at h
    · exact fun a => Or.inr (expand_sound
        (chkKids_sound (fun s c c' hs => chkNode_sound N rem s c c' hs) _ _ _ h) _)
    · split at h
      · rename_i hd
        exact deadIdx_done hd
      · cases h


def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

def chkRange (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) : Bool :=
  (chkKids N p (chkNode N rem) (seedSt N i)
    ((List.range' lo (hi-lo)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)) c).isSome

/-- Every first-level offset with index in the range leads to a finished state. -/
def Cov (N p : ℕ) (rem : List ℕ) (i lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → valid N (seedSt N i) ((j : ℤ)-((N-1 : ℕ) : ℤ)) = true →
    Done N rem ((p,(j : ℤ)-((N-1 : ℕ) : ℤ)) :: seedSt N i)

theorem Cov.of {N p : ℕ} {rem : List ℕ} {i lo hi c : ℕ}
    (h : chkRange N p rem i lo hi c = true) : Cov N p rem i lo hi := by
  intro j h1 h2 hv
  obtain ⟨c',hc⟩ := Option.isSome_iff_exists.mp h
  exact chkKids_sound (fun s c c' hs => chkNode_sound N rem s c c' hs) _ _ _ hc _
    (List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨h1,by omega⟩,rfl⟩) hv

theorem Cov.app {N p : ℕ} {rem : List ℕ} {i a b c : ℕ}
    (h1 : Cov N p rem i a b) (h2 : Cov N p rem i b c) : Cov N p rem i a c := by
  intro j hl hh hv
  by_cases hj : j < b
  · exact h1 j hl hj hv
  · exact h2 j (Nat.le_of_not_lt hj) hh hv

theorem Cov.seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (h : Cov N p rem i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact h j (Nat.zero_le _) (List.mem_range.mp hj) hv

theorem seed_zero {N i : ℕ} (hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]


end Cert

namespace Fast

private abbrev pickB {α : Type} (b : Bool) (y n : α) : α := Bool.rec (motive := fun _ => α) n y b

def inP (q : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight 140132362412 q) 1) 1

def dec (N j : ℕ) : ℤ := (j : ℤ)-((N-1 : ℕ) : ℤ)

def decS (N : ℕ) (a : ℕ × ℕ) : ℕ × ℤ := (a.1,dec N a.2)

def fdist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

def vgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.beq (Nat.mod n q) 0 then Nat.succ (vgo q f (Nat.div n q)) else 0

def vq (q n : ℕ) : ℕ := bif Nat.beq n 0 then 0 else vgo q 7 n

def lgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.ble q n then Nat.succ (lgo q f (Nat.div n q)) else 0

def lg (q n : ℕ) : ℕ := lgo q 7 n

def tup (t : PreparedTest) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,PreparedTest.period t,PreparedTest.table t)

def finv (m q t : ℕ) : ℕ :=
  (fun di => bif Nat.beq (Nat.mod (Nat.mul di t) m) 1 then di else (t.gcdA m % (m : ℤ)).toNat)
    (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m)

def prepK (p g m t : ℕ) : Option PreparedTest :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (PreparedTest.mk g m (t.gcdA m % (m : ℤ)).toNat T tb)

def fprepK (p q g m t : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (g,m,finv m q t,T,tb)

def fprepD (N p q : ℕ) (neg : Bool) (d : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (fun g => (fun m =>
      fprepK p q g m ((fun t0 => bif neg then Nat.mod (Nat.sub m t0) m else t0) (Nat.mod (Nat.div d g) m)))
    (Nat.div (Nat.pow q (Nat.succ (lg q (Nat.sub N 1)))) g)) (Nat.pow q (vq q d))

def frank (c f m di T tb : ℕ) : ℕ :=
  (fun ir => bif Nat.blt ir T then Nat.mod (Nat.sub T ir) T else T)
    (Nat.mod (Nat.shiftRight tb (Nat.mul 11 (Nat.mod (Nat.mul di (Nat.mod (Nat.div c f) m)) m))) 2048)

def fcompat (T r : Nat) (ks : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => (fun g => pickB (Nat.beq (Nat.mod r g) (Nat.mod x.2 g)) ih false)
      (Nat.gcd T x.1)) ks

def fcr (c : Nat) (ks : List (Nat × Nat)) (ts : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => List (Nat × Nat) → Bool)
    (fun _ => false)
    (fun t _ ih k =>
      (fun m r => pickB (Nat.blt r m)
        (pickB (fcompat m r k) (ih ((m,r)::k)) true) true)
        t.2.2.2.1 (frank c t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
    ts ks

def fallK (g : Nat → Bool) (q e a : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) g
    (fun _ ih x => pickB (g x) (ih (Nat.mul x q)) false) e a

def fall (f : Nat → Bool) (l : List (Nat × Nat)) (a : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) f
    (fun x _ ih => fallK ih x.1 x.2) l a

def flo : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => flo r (bif Nat.ble a j then a else j)

def fhi : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => fhi r (bif Nat.ble j a then a else j)

def fcap (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) : ℕ :=
  Nat.sub (Nat.sub N 1)
    ((fun a b => bif Nat.ble a b then a else b) (Nat.sub jp (flo st jp)) (Nat.sub (fhi st jp) jp))

def fkn (jp : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q,j) :: r => Nat.mul (Nat.pow q (vq q (fdist jp j))) (fkn jp r)

def fguard (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) : Bool :=
  Nat.ble N 40 && st.all (fun a => inP a.1 && Nat.blt a.2 80) && unsel.all inP

def fdeadAt (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) : Bool :=
  bif fguard N st unsel && inP pv.1 && Nat.blt pv.2 80 then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else Cert.deadAt N (st.map (decS N)) unsel (decS N pv)

def fvalid (N j : Nat) (s : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih =>
    pickB (Nat.beq j x.2) false (pickB (Nat.blt (fdist j x.2) N) ih false)) s

def fdeadIdx (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match st[k]? with
  | some pv => fdeadAt N st unsel pv
  | none => false

def fkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => fkids N p f st n (Nat.succ j) c'
    else fkids N p f st n (Nat.succ j) c

def fnode (N : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | [], st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st [] (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | p :: rem, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      fkids N p (fnode N rem) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 16)
    else bif fdeadIdx N st (p :: rem) (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def fRange (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) : Bool :=
  (fkids N p (fnode N rem) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome


theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

theorem nblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt]

theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp

theorem inP_lt {q : ℕ} (h : inP q = true) : q < 38 := by
  by_contra hq
  have h38 : 38 ≤ q := by omega
  have h0 : Nat.shiftRight 140132362412 q = 0 := by
    change 140132362412 >>> q = 0
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    calc 140132362412 < 2^38 := by norm_num
      _ ≤ 2^q := Nat.pow_le_pow_right (by norm_num) h38
  rw [inP, h0] at h
  exact absurd h (by decide)

theorem inP_prime {q : ℕ} (h : inP q = true) : q.Prime := by
  have hq := inP_lt h
  interval_cases q <;> first | exact absurd h (by decide) | norm_num

theorem vgo_eq {q : ℕ} (hq : q.Prime) : ∀ (f n : ℕ), n ≠ 0 → n < q^f → vgo q f n = n.factorization q
  | 0, n, h0, h => by
    simp at h; exact absurd h h0
  | f+1, n, h0, h => by
    rw [vgo]
    by_cases hd : q ∣ n
    · have hm : Nat.beq (Nat.mod n q) 0 = true := by
        rw [nbeq, decide_eq_true_eq]; exact Nat.mod_eq_zero_of_dvd hd
      rw [hm, cond_true]
      obtain ⟨k,rfl⟩ := hd
      have hk : k ≠ 0 := by rintro rfl; simp at h0
      have hdiv : Nat.div (q*k) q = k := Nat.mul_div_cancel_left k hq.pos
      have hlt : k < q^f := by
        rw [pow_succ'] at h; exact Nat.lt_of_mul_lt_mul_left h
      rw [hdiv, vgo_eq hq f k hk hlt, Nat.factorization_mul hq.ne_zero hk]
      simp [hq.factorization_self]; omega
    · have hm : Nat.beq (Nat.mod n q) 0 = false := by
        rw [nbeq, decide_eq_false_iff_not]; exact fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [hm, cond_false, Nat.factorization_eq_zero_of_not_dvd hd]

theorem vq_eq {q n : ℕ} (hq : q.Prime) (hn : n < q^7) : vq q n = n.factorization q := by
  unfold vq
  by_cases h0 : n = 0
  · subst h0; simp
  · have : Nat.beq n 0 = false := by rw [nbeq, decide_eq_false_iff_not]; exact h0
    rw [this, cond_false]; exact vgo_eq hq 7 n h0 hn

theorem lgo_eq {q : ℕ} (hq : 1 < q) : ∀ (f n : ℕ), n < q^f → lgo q f n = Nat.log q n
  | 0, n, h => by
    have h0 : n = 0 := by simpa using h
    subst h0; simp [lgo]
  | f+1, n, h => by
    rw [lgo]
    by_cases hle : q ≤ n
    · have hm : Nat.ble q n = true := by rw [nble, decide_eq_true_eq]; exact hle
      rw [hm, cond_true, Nat.log_of_one_lt_of_le hq hle]
      have hlt : n / q < q^f := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at h; exact h)
      show lgo q f (n / q) + 1 = _
      rw [lgo_eq hq f (n / q) hlt]
    · have hm : Nat.ble q n = false := by rw [nble, decide_eq_false_iff_not]; exact hle
      rw [hm, cond_false, Nat.log_of_lt (not_le.mp hle)]

theorem lg_eq {q n : ℕ} (hq : 1 < q) (hn : n < q^7) : lg q n = Nat.log q n := lgo_eq hq 7 n hn

theorem small_lt {q n : ℕ} (hq : 1 < q) (hn : n < 128) : n < q^7 :=
  lt_of_lt_of_le hn (le_trans (by norm_num : 128 ≤ 2^7) (Nat.pow_le_pow_left hq 7))

private theorem pickAnd (a b : Bool) : pickB a b false = (a && b) := by cases a <;> rfl

private theorem pickPass (a b c : Bool) :
    pickB a (pickB b c true) true = (bif a && b then c else true) := by
  cases a <;> cases b <;> rfl

theorem fallKStep (g : Nat → Bool) (q e acc : Nat) :
    fallK g q (e+1) acc = (g acc && fallK g q e (Nat.mul acc q)) :=
  pickAnd (g acc) (fallK g q e (Nat.mul acc q))

theorem fallStep (f : Nat → Bool) (q e : Nat) (rest : List (Nat × Nat)) (acc : Nat) :
    fall f ((q,e)::rest) acc = fallK (fun a => fall f rest a) q e acc := rfl

theorem fcompatStep (T r T2 r2 : Nat) (ks : List (Nat × Nat)) :
    fcompat T r ((T2,r2)::ks) =
      ((fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2) && fcompat T r ks) :=
  pickAnd ((fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2)) (fcompat T r ks)

theorem fcrStep (c : Nat) (known : List (Nat × Nat)) (f m di T tb : Nat)
    (rest : List (Nat × Nat × Nat × Nat × Nat)) :
    fcr c known ((f,m,di,T,tb) :: rest) =
      ((fun r => bif Nat.blt r T && fcompat T r known then fcr c ((T,r) :: known) rest else true)
        (frank c f m di T tb)) :=
  let r := frank c f m di T tb
  pickPass (Nat.blt r T) (fcompat T r known) (fcr c ((T,r) :: known) rest)

theorem fvalidStep (N j q i : Nat) (r : List (Nat × Nat)) :
    fvalid N j ((q,i)::r) = (!(Nat.beq j i) && Nat.blt (fdist j i) N && fvalid N j r) := by
  change pickB (Nat.beq j i) false (pickB (Nat.blt (fdist j i) N) (fvalid N j r) false) = _
  cases Nat.beq j i <;> cases Nat.blt (fdist j i) N <;> rfl

theorem fallK_eq (g : ℕ → Bool) (q : ℕ) : ∀ (e acc : ℕ),
    fallK g q e acc = (List.range (e+1)).all fun k => g (acc * q^k)
  | 0, acc => by change g acc = _; simp
  | e+1, acc => by
    rw [fallKStep, fallK_eq g q e, List.range_succ_eq_map (n := e+1), List.all_cons, List.all_map]
    simp [Function.comp_def, pow_succ', mul_assoc]

theorem dc_nil : A325480Modular.divisorChoices [] = [1] := rfl

theorem dc_cons (p e : ℕ) (rest : List (ℕ × ℕ)) : A325480Modular.divisorChoices ((p,e) :: rest) =
    (List.range (e+1)).flatMap fun k => (A325480Modular.divisorChoices rest).map fun d => p^k*d := by
  rw [A325480Modular.divisorChoices]

theorem fall_eq (f : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
    fall f l acc = (A325480Modular.divisorChoices l).all fun d => f (acc * d)
  | [], acc => by change f acc = _; simp [dc_nil]
  | (q,e) :: rest, acc => by
    rw [fallStep, fallK_eq, dc_cons, List.all_flatMap]
    congr 1; funext k
    rw [fall_eq f rest, List.all_map]
    simp [Function.comp_def, mul_assoc]

theorem fcompat_eq (T r : ℕ) : ∀ known : List (ℕ × ℕ), fcompat T r known = compatibleWith (T,r) known
  | [] => rfl
  | (T2,r2) :: rest => by
    rw [fcompatStep, fcompat_eq T r rest]
    simp only [compatibleWith, List.all_cons, nbeq, nmod]
    congr 1

theorem rank_eq (c : ℕ) (t : PreparedTest) : calculateRank c t = (PreparedTest.period t,
    frank c (PreparedTest.factor t) (PreparedTest.modulus t) (PreparedTest.deltaInverse t)
      (PreparedTest.period t) (PreparedTest.table t)) := by
  unfold calculateRank frank readRank
  simp only [nblt, Bool.cond_eq_ite, decide_eq_true_eq]
  rfl

theorem fcr_eq (c : ℕ) : ∀ (ts : List PreparedTest) (known : List (ℕ × ℕ)),
    fcr c known (ts.map tup) = (checkedRanks c known ts).isNone
  | [], known => by change false = _; simp [checkedRanks]
  | t :: rest, known => by
    show fcr c known ((PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,
      PreparedTest.period t,PreparedTest.table t) :: rest.map tup) = _
    rw [fcrStep, checkedRanks]
    simp only [rank_eq, fcompat_eq, fcr_eq c rest, nblt, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
    split <;> simp

theorem inv_unique {m t di : ℕ} (hdi : di % m = di) (h : (di * t) % m = 1) :
    (t.gcdA m % (m : ℤ)).toNat = di := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.mod_zero] at h
    have hd1 : di = 1 := Nat.dvd_one.mp (Dvd.intro t h)
    subst hd1
    have ht1 : t = 1 := by simpa using h
    subst ht1
    first | decide | rfl | simp
  · have hdm : di < m := by rw [← hdi]; exact Nat.mod_lt _ hm
    have hm1 : m ≠ 1 := by
      rintro rfl
      rw [Nat.mod_one] at h
      exact absurd h (by decide)
    have hmz : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have ha : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ℤ) = t.gcdA m % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmz)
    have halt : (t.gcdA m % (m : ℤ)).toNat < m := by
      have := Int.emod_lt_of_pos (t.gcdA m) (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ))
      omega
    have h1 : ((di : ZMod m)) * (t : ZMod m) = 1 := by
      have : ((di * t : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [← ZMod.natCast_mod (di * t) m, h]
      simpa using this
    have hcop : Nat.Coprime t m := by
      apply Nat.coprime_of_mul_modEq_one di
      show (t * di) % m = 1 % m
      rw [mul_comm, h, Nat.mod_eq_of_lt (by omega)]
    have h2 : (t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) = 1 := by
      have hb := Nat.gcd_eq_gcd_ab t m
      rw [hcop] at hb
      have hb' := congrArg (fun z : ℤ => (z : ZMod m)) hb
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero, Nat.cast_one, Int.cast_one] at hb'
      have hc : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = ((t.gcdA m : ℤ) : ZMod m) := by
        rw [← Int.cast_natCast, ha, ZMod.intCast_mod]
      rw [hc, ← hb']
    have he : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = (di : ZMod m) := by
      calc (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m)
          = ((di : ZMod m) * (t : ZMod m)) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) := by rw [h1, one_mul]
        _ = (di : ZMod m) * ((t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m)) := by ring
        _ = (di : ZMod m) := by rw [h2, mul_one]
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) halt hdm

theorem finv_eq (m q t : ℕ) : finv m q t = (t.gcdA m % (m : ℤ)).toNat := by
  unfold finv
  show (bif Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
    then Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m else _) = _
  cases hc : Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
  · rfl
  · rw [nbeq, decide_eq_true_eq] at hc
    rw [cond_true]
    exact (inv_unique (Nat.mod_mod _ _) hc).symm

theorem fprepK_eq (p q g m t : ℕ) : fprepK p q g m t = (prepK p g m t).map tup := by
  unfold fprepK prepK
  cases cachedTable p m with
  | none => rfl
  | some x =>
    obtain ⟨m',T,tb⟩ := x
    show some (g,m,finv m q t,T,tb) = _
    rw [finv_eq]; rfl

theorem prepareTest_K (N p q : ℕ) (d : ℤ) : prepareTest N p q d =
    prepK p (q^d.natAbs.factorization q) (q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q)
      ((d/((q^d.natAbs.factorization q : ℕ) : ℤ)) %
        ((q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q : ℕ) : ℤ)).toNat := rfl

theorem neg_mod (a M : ℕ) : ((-(a : ℤ)) % (M : ℤ)).toNat = (M - a % M) % M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hle : a % M ≤ M := (Nat.mod_lt a hM).le
    have h1 : (((M - a % M : ℕ)) : ℤ) = (M : ℤ) - (a : ℤ) % (M : ℤ) := by
      rw [Nat.cast_sub hle, Int.natCast_mod]
    have h2 : (-(a : ℤ)) % (M : ℤ) = ((M : ℤ) - (a : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have h3 : -(a : ℤ) - ((M : ℤ) - (a : ℤ) % (M : ℤ)) = (M : ℤ) * (-(1 + (a : ℤ) / (M : ℤ))) := by
        have := Int.emod_add_mul_ediv (a : ℤ) (M : ℤ)
        linarith
      rw [h3, Int.mul_emod_right]
    rw [h2, ← h1, ← Int.natCast_mod, Int.toNat_natCast]

theorem prepareTest_nat {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ)) =
      prepK p (q ^ vq q d) (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
        (bif neg then (q ^ (lg q (N - 1) + 1) / q ^ vq q d - d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) %
            (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
          else d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) := by
  have hna : (bif neg then -(d : ℤ) else (d : ℤ)).natAbs = d := by cases neg <;> simp
  have hGd : q ^ vq q d ∣ d := by
    rw [vq_eq hq (small_lt hq.one_lt hd)]; exact Nat.ordProj_dvd d q
  rw [prepareTest_K, hna, ← vq_eq hq (small_lt hq.one_lt hd),
    ← lg_eq hq.one_lt (small_lt hq.one_lt (by omega : N - 1 < 128))]
  generalize q ^ vq q d = G at hGd ⊢
  generalize q ^ (lg q (N - 1) + 1) / G = M
  congr 1
  cases neg
  · show ((d : ℤ) / (G : ℤ) % (M : ℤ)).toNat = d / G % M
    have : (d : ℤ) / (G : ℤ) % (M : ℤ) = ((d / G % M : ℕ) : ℤ) := by norm_cast
    rw [this, Int.toNat_natCast]
  · show ((-(d : ℤ)) / (G : ℤ) % (M : ℤ)).toNat = (M - d / G % M) % M
    have : (d : ℤ) / (G : ℤ) = ((d / G : ℕ) : ℤ) := by norm_cast
    rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hGd), this, neg_mod]

theorem fprepD_eq {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    fprepD N p q neg d = (prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ))).map tup := by
  rw [prepareTest_nat p neg hq hd hN, ← fprepK_eq]; rfl

theorem flo_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun low w => min low w.2) (dec N a) = dec N (flo st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, flo, ← flo_eq N r]
    congr 1
    show min (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : a ≤ j
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [min_eq_left this]; simp [h]
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [min_eq_right this]; simp [h]

theorem fhi_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun high w => max high w.2) (dec N a) = dec N (fhi st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, fhi, ← fhi_eq N r]
    congr 1
    show max (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : j ≤ a
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [max_eq_left this]; simp [h]
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [max_eq_right this]; simp [h]

theorem fcap_eq (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    remainingGap N (st.map (decS N)) (dec N jp) = fcap N st jp := by
  show N - 1 - min (dec N jp - (st.map (decS N)).foldl (fun low w => min low w.2) (dec N jp)).toNat
      ((st.map (decS N)).foldl (fun high w => max high w.2) (dec N jp) - dec N jp).toNat =
    N - 1 - (bif Nat.ble (jp - flo st jp) (fhi st jp - jp) then jp - flo st jp else fhi st jp - jp)
  rw [flo_eq, fhi_eq]
  have h1 : (dec N jp - dec N (flo st jp)).toNat = jp - flo st jp := by unfold dec; omega
  have h2 : (dec N (fhi st jp) - dec N jp).toNat = fhi st jp - jp := by unfold dec; omega
  rw [h1, h2, nble]
  by_cases h : jp - flo st jp ≤ fhi st jp - jp
  · rw [min_eq_left h]; simp [h]
  · rw [min_eq_right (not_le.mp h).le]; simp [h]

theorem fkn_eq (N jp : ℕ) : ∀ (o : List (ℕ × ℕ)), (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    ((o.map (decS N)).map fun (q,y) => q^(dec N jp - y).natAbs.factorization q).prod = fkn jp o
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, List.prod_cons, fkn,
      fkn_eq N jp r (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    show q ^ (dec N jp - dec N j).natAbs.factorization q * _ = q ^ vq q (fdist jp j) * _
    have hn : (dec N jp - dec N j).natAbs = fdist jp j := by
      unfold dec; show _ = (jp - j) + (j - jp); omega
    rw [hn, vq_eq hq.1 (small_lt hq.1.one_lt hq.2)]

theorem dsub (N a b : ℕ) : dec N a - dec N b =
    bif Nat.blt a b then -((fdist a b : ℕ) : ℤ) else ((fdist a b : ℕ) : ℤ) := by
  have hf : fdist a b = (a - b) + (b - a) := rfl
  rw [nblt, hf]; unfold dec
  by_cases h : a < b
  · rw [decide_eq_true h, cond_true]; omega
  · rw [decide_eq_false h, cond_false]; omega

theorem ftests_eq {N : ℕ} (p jp : ℕ) (hN : N ≤ 128) : ∀ (o : List (ℕ × ℕ)),
    (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    (o.filterMap fun a => fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)) =
      ((o.map (decS N)).filterMap fun (q,y) => prepareTest N p q (dec N jp - y)).map tup
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    have ih := ftests_eq p jp hN r (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have e : fprepD N p q (Nat.blt jp j) (fdist jp j) =
        (prepareTest N p q (dec N jp - dec N j)).map tup := by
      rw [dsub]; exact fprepD_eq p _ hq.1 hq.2 hN
    simp only [List.map_cons, List.filterMap_cons, ih, decS, e]
    cases prepareTest N p q (dec N jp - dec N j) <;> simp

theorem rc_eq (N : ℕ) (st : List (ℕ × ℤ)) (x : ℤ) (u : List ℕ) : remainingChoices N st x u =
    A325480Modular.divisorChoices (u.map fun q => (q,Nat.log q (remainingGap N st x))) := rfl

theorem deadAt_fast {N : ℕ} {st : List (ℕ × ℕ)} {unsel : List ℕ} {pv : ℕ × ℕ} (hN : N ≤ 40)
    (hst : ∀ a ∈ st, a.1.Prime ∧ a.2 < 80) (hun : ∀ q ∈ unsel, q.Prime) (hp : pv.2 < 80) :
    Cert.deadAt N (st.map (decS N)) unsel (decS N pv) =
      fall (fun c => fcr c [] ((st.filter fun a => !(Nat.beq a.1 pv.1)).filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2)))
        (fkn pv.2 (st.filter fun a => !(Nat.beq a.1 pv.1))) := by
  have hfil : (st.map (decS N)).filter (fun a => a.1 != (decS N pv).1) =
      (st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N) := by
    rw [List.filter_map]; congr 1
    apply List.filter_congr; intro a _
    show (a.1 != pv.1) = !(Nat.beq a.1 pv.1)
    rw [nbeq]; rfl
  have ho : ∀ a ∈ st.filter (fun a => !(Nat.beq a.1 pv.1)), a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
    intro a ha
    have h := hst a (List.mem_filter.mp ha).1
    refine ⟨h.1,?_⟩
    have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
    omega
  have hcap : fcap N st pv.2 < 128 := by
    have : fcap N st pv.2 ≤ N - 1 := Nat.sub_le _ _
    omega
  have hl : (unsel.map fun q => (q,Nat.log q (remainingGap N (st.map (decS N)) (decS N pv).2))) =
      unsel.map fun q => (q,lg q (fcap N st pv.2)) := by
    apply List.map_congr_left; intro q hq
    show (q,Nat.log q (remainingGap N (st.map (decS N)) (dec N pv.2))) = _
    rw [fcap_eq, lg_eq (hun q hq).one_lt (small_lt (hun q hq).one_lt hcap)]
  unfold Cert.deadAt
  rw [rc_eq, hl, hfil, fall_eq]
  show ((A325480Modular.divisorChoices _).all fun u => (checkedRanks
    ((((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).map
      fun (q,y) => q^(dec N pv.2-y).natAbs.factorization q).prod*u) []
    (((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).filterMap
      fun (q,y) => prepareTest N pv.1 q (dec N pv.2-y))).isNone) = _
  rw [fkn_eq N pv.2 _ ho, ftests_eq pv.1 pv.2 (by omega) _ ho]
  simp only [fcr_eq]

theorem fdeadAt_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) :
    fdeadAt N st unsel pv = Cert.deadAt N (st.map (decS N)) unsel (decS N pv) := by
  unfold fdeadAt
  cases hg : (fguard N st unsel && inP pv.1 && Nat.blt pv.2 80)
  · rfl
  · rw [cond_true]
    simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨hN,hst⟩,hun⟩,hp1⟩,hp2⟩ := hg
    exact (deadAt_fast hN (fun a ha => ⟨inP_prime (hst a ha).1,(hst a ha).2⟩)
      (fun q hq => inP_prime (hun q hq)) hp2).symm

theorem fvalid_eq (N j : ℕ) : ∀ st : List (ℕ × ℕ),
    fvalid N j st = Cert.valid N (st.map (decS N)) (dec N j)
  | [] => rfl
  | (q,i) :: r => by
    rw [fvalidStep, fvalid_eq N j r]
    show _ = ((dec N j != dec N i && decide ((dec N j - dec N i).natAbs < N)) &&
      Cert.valid N (r.map (decS N)) (dec N j))
    have hn : (dec N j - dec N i).natAbs = fdist j i := by
      unfold dec; show _ = (j - i) + (i - j); omega
    have hne : (dec N j != dec N i) = !(Nat.beq j i) := by
      rw [nbeq]; unfold dec
      by_cases h : j = i <;> simp [h]
    rw [hn, hne, nblt]

theorem fdeadIdx_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) :
    fdeadIdx N st unsel k = Cert.deadIdx N (st.map (decS N)) unsel k := by
  unfold fdeadIdx Cert.deadIdx
  rw [List.getElem?_map]
  cases st[k]? with
  | none => rfl
  | some pv => exact fdeadAt_eq N st unsel pv

theorem fkids_eq {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {f' : List (ℕ × ℤ) → ℕ → Option ℕ}
    (hf : ∀ s c, f s c = f' (s.map (decS N)) c) (st : List (ℕ × ℕ)) : ∀ (n j c : ℕ),
    fkids N p f st n j c =
      Cert.chkKids N p f' (st.map (decS N)) ((List.range' j n).map (dec N)) c
  | 0, j, c => rfl
  | n+1, j, c => by
    rw [fkids, List.range'_succ, List.map_cons, Cert.chkKids, fvalid_eq, hf, List.map_cons]
    simp only [← fkids_eq hf st n]
    cases Cert.valid N (st.map (decS N)) (dec N j) <;> rfl

theorem fnode_eq (N : ℕ) : ∀ (rem : List ℕ) (st : List (ℕ × ℕ)) (c : ℕ),
    fnode N rem st c = Cert.chkNode N rem (st.map (decS N)) c
  | [], st, c => by
    have hb : (!(Nat.beq (Nat.mod c 16) 0)) = (c % 16 != 0) := by rw [nbeq]; rfl
    rw [fnode, Cert.chkNode, fdeadIdx_eq, hb, Bool.cond_eq_ite]; rfl
  | p :: rem, st, c => by
    have hk := fkids_eq (N := N) (p := p) (f' := Cert.chkNode N rem)
      (fun s c => fnode_eq N rem s c) st (2*N-1) 0 (c/16)
    have ho : Cert.offsets N = (List.range' 0 (2*N-1)).map (dec N) := by
      unfold Cert.offsets; rw [List.range_eq_range']; rfl
    rw [fnode, Cert.chkNode, fdeadIdx_eq, ho, ← hk, nbeq]
    by_cases h : c % 16 = 0
    · simp only [nmod, h, decide_true, cond_true, if_true]; rfl
    · simp only [nmod, h, decide_false, if_false, Bool.cond_eq_ite]; rfl

theorem fRange_eq (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) :
    fRange N p rem i lo hi c = Cert.chkRange N p rem i lo hi c := by
  unfold fRange Cert.chkRange
  rw [fkids_eq (f' := Cert.chkNode N rem) (fun s c => fnode_eq N rem s c)]
  have hs : ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (decS N) = Cert.seedSt N i := by
    simp [decS, dec, Cert.seedSt]
  rw [hs]; rfl

theorem cov {N p : ℕ} {rem : List ℕ} {i lo hi c : ℕ} (h : fRange N p rem i lo hi c = true) :
    Cert.Cov N p rem i lo hi := Cert.Cov.of (by rw [← fRange_eq]; exact h)

end Fast

namespace Free
open Cert

/-! ### Rank lists: failing depends only on the set of tests -/

theorem cw_cons (r a : ℕ × ℕ) (k : List (ℕ × ℕ)) : compatibleWith r (a :: k) = true ↔
    r.2 % r.1.gcd a.1 = a.2 % r.1.gcd a.1 ∧ compatibleWith r k = true := by
  unfold compatibleWith
  simp [List.all_cons]

theorem cw_nil (r : ℕ × ℕ) : compatibleWith r [] = true := rfl

theorem cr_some (c : ℕ) : ∀ (ts : List PreparedTest) (k : List (ℕ × ℕ)),
    (checkedRanks c k ts).isSome = true ↔
      (∀ t ∈ ts, (calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true) ∧
      ts.Pairwise (fun t t' => (calculateRank c t').2 % (calculateRank c t').1.gcd (calculateRank c t).1
        = (calculateRank c t).2 % (calculateRank c t').1.gcd (calculateRank c t).1)
  | [], k => by simp [checkedRanks]
  | t :: ts, k => by
    rw [checkedRanks]
    by_cases h : ((calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true)
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = true := by simp [h.1, h.2]
      simp only [hb, if_true]
      rw [cr_some c ts, List.pairwise_cons, List.forall_mem_cons]
      simp only [cw_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h, fun u hu => ⟨(h1 u hu).1, (h1 u hu).2.2⟩⟩, fun u hu => (h1 u hu).2.1, h2⟩
      · rintro ⟨⟨_, h1⟩, h2, h3⟩
        exact ⟨fun u hu => ⟨(h1 u hu).1, h2 u hu, (h1 u hu).2⟩, h3⟩
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = false := by
        rcases not_and_or.mp h with h | h
        · simp [h]
        · simp [h]
      simp only [hb]
      constructor
      · intro hh; simp at hh
      · rintro ⟨h1, _⟩
        exact absurd (h1 t (List.mem_cons_self ..)) h

theorem none_of {α : Type} {o : Option α} (h : o.isSome = true → False) : o.isNone = true := by
  cases o with
  | none => rfl
  | some a => exact (h rfl).elim

theorem not_some {α : Type} {o : Option α} (h : o.isNone = true) : o.isSome = true → False := by
  cases o with
  | none => intro h2; cases h2
  | some a => cases h

theorem cr_none_cons {c : ℕ} {t : PreparedTest} {ts : List PreparedTest}
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] (t :: ts)).isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  exact ⟨fun u hu => ⟨(hs.1 u (List.mem_cons_of_mem _ hu)).1, cw_nil _⟩, (List.pairwise_cons.mp hs.2).2⟩

theorem cr_none_perm {c : ℕ} {ts ts' : List PreparedTest} (hp : ts.Perm ts')
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] ts').isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  refine ⟨fun u hu => hs.1 u (hp.mem_iff.mp hu), ?_⟩
  refine (hp.pairwise_iff ?_).mpr hs.2
  intro a b hab
  rw [Nat.gcd_comm]
  exact hab.symm

/-! ### Cofactor lists -/

theorem mem_dc_cons {p e : ℕ} {l : List (ℕ × ℕ)} {d : ℕ} :
    d ∈ A325480Modular.divisorChoices ((p,e) :: l) ↔
      ∃ k, k ≤ e ∧ ∃ d' ∈ A325480Modular.divisorChoices l, d = p^k*d' := by
  rw [Fast.dc_cons]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩

theorem dc_perm {l l' : List (ℕ × ℕ)} (h : l.Perm l') :
    ∀ d, d ∈ A325480Modular.divisorChoices l → d ∈ A325480Modular.divisorChoices l' := by
  induction h with
  | nil => exact fun d h => h
  | cons a _ ih =>
    obtain ⟨p, e⟩ := a
    intro d hd
    rw [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, hk, d', ih d' hd', rfl⟩
  | swap a b l =>
    obtain ⟨p, e⟩ := a
    obtain ⟨q, f⟩ := b
    intro d hd
    simp only [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', ⟨j, hj, d2, hd2, rfl⟩, rfl⟩ := hd
    exact ⟨j, hj, _, ⟨k, hk, d2, hd2, rfl⟩, Nat.mul_left_comm ..⟩
  | trans _ _ ih1 ih2 => exact fun d hd => ih2 d (ih1 d hd)

theorem dc_mono (e e' : ℕ → ℕ) (h : ∀ q, e' q ≤ e q) : ∀ (U : List ℕ) (d : ℕ),
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e' q)) →
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e q))
  | [], d, hd => hd
  | q :: U, d, hd => by
    rw [List.map_cons, mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, le_trans hk (h q), d', dc_mono e e' h U d' hd', rfl⟩

/-! ### The cap only shrinks, and it bounds the new exponent -/

theorem lowest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    lowest x (a :: S) = lowest (min x a.2) S := rfl

theorem highest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    highest x (a :: S) = highest (max x a.2) S := rfl

theorem lowest_le : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S ≤ x
  | [], x => le_refl x
  | a :: S, x => by rw [lowest_cons]; exact le_trans (lowest_le S _) (min_le_left _ _)

theorem highest_ge : ∀ (S : List (ℕ × ℤ)) (x : ℤ), x ≤ highest x S
  | [], x => le_refl x
  | a :: S, x => by rw [highest_cons]; exact le_trans (le_max_left _ _) (highest_ge S _)

theorem lowest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → lowest x S ≤ lowest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [lowest_cons, lowest_cons]; exact lowest_mono S _ _ (min_le_min h (le_refl _))

theorem highest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → highest x S ≤ highest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [highest_cons, highest_cons]; exact highest_mono S _ _ (max_le_max h (le_refl _))

theorem lowest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S = x ∨ ∃ a ∈ S, lowest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [lowest_cons]
    rcases lowest_mem S (min x b.2) with h | ⟨a, ha, h⟩
    · rcases min_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem highest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), highest x S = x ∨ ∃ a ∈ S, highest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [highest_cons]
    rcases highest_mem S (max x b.2) with h | ⟨a, ha, h⟩
    · rcases max_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem gap_cons (N : ℕ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) (x : ℤ) :
    remainingGap N (a :: S) x ≤ remainingGap N S x := by
  unfold remainingGap
  have h1 : lowest x (a :: S) ≤ lowest x S := by
    rw [lowest_cons]; exact lowest_mono S _ _ (min_le_left _ _)
  have h2 : highest x S ≤ highest x (a :: S) := by
    rw [highest_cons]; exact highest_mono S _ _ (le_max_left _ _)
  have h3 := lowest_le S x
  have h4 := highest_ge S x
  omega

theorem valid_iff {N : ℕ} {S : List (ℕ × ℤ)} {x : ℤ} :
    valid N S x = true ↔ ∀ b ∈ S, x ≠ b.2 ∧ (x - b.2).natAbs < N := by
  unfold valid
  rw [List.all_eq_true]
  constructor
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb

theorem exp_le {N : ℕ} {S : List (ℕ × ℤ)} {pv : ℕ × ℤ} {y : ℤ} (q : ℕ) (hp : pv ∈ S)
    (hv : valid N S y = true) :
    (pv.2 - y).natAbs.factorization q ≤ Nat.log q (remainingGap N S pv.2) := by
  rw [valid_iff] at hv
  have hlo : ∃ b ∈ S, lowest pv.2 S = b.2 := by
    rcases lowest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  have hhi : ∃ b ∈ S, highest pv.2 S = b.2 := by
    rcases highest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  obtain ⟨b1, hb1, e1⟩ := hlo
  obtain ⟨b2, hb2, e2⟩ := hhi
  have h1 := lowest_le S pv.2
  have h2 := highest_ge S pv.2
  have h3 := hv pv hp
  have h4 := hv b1 hb1
  have h5 := hv b2 hb2
  have hn : (pv.2 - y).natAbs ≠ 0 ∧ (pv.2 - y).natAbs ≤ remainingGap N S pv.2 := by
    unfold remainingGap
    omega
  by_cases hq : q.Prime
  · exact Nat.le_log_of_pow_le hq.one_lt (le_trans (Nat.ordProj_le q hn.1) hn.2)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

/-! ### One more prime placed keeps a dead pivot dead -/

theorem dead_step {N : ℕ} {S : List (ℕ × ℤ)} {q : ℕ} {U : List ℕ} {pv : ℕ × ℤ} {y : ℤ}
    (hp : pv ∈ S) (hv : valid N S y = true) (h : deadAt N S (q :: U) pv = true) :
    deadAt N ((q,y) :: S) U pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  rw [Fast.rc_eq] at hu
  have hu2 : u ∈ A325480Modular.divisorChoices
      (U.map fun r => (r, Nat.log r (remainingGap N S pv.2))) :=
    dc_mono _ _ (fun r => Nat.log_mono_right (gap_cons N (q,y) S pv.2)) U u hu
  by_cases hq : (q != pv.1) = true
  · have hm : q ^ (pv.2 - y).natAbs.factorization q * u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨_, exp_le q hp hv, u, hu2, rfl⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq, if_true, List.map_cons, List.prod_cons, List.filterMap_cons]
    rw [show ∀ a b c : ℕ, a * b * c = b * (a * c) from fun a b c => by ring]
    cases prepareTest N pv.1 q (pv.2 - y) with
    | none => exact h0
    | some t => exact cr_none_cons h0
  · have hm : u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨0, Nat.zero_le _, u, hu2, by simp⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq]
    exact h0

theorem dead_perm_unsel {N : ℕ} {S : List (ℕ × ℤ)} {U U' : List ℕ} {pv : ℕ × ℤ} (hU : U.Perm U')
    (h : deadAt N S U pv = true) : deadAt N S U' pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  apply h
  rw [Fast.rc_eq] at hu ⊢
  exact dc_perm (hU.symm.map _) u hu

theorem dead_perm_state {N : ℕ} {L L' : List (ℕ × ℤ)} {pv : ℕ × ℤ} (hL : L.Perm L')
    (h : deadAt N L [] pv = true) : deadAt N L' [] pv = true := by
  unfold deadAt at h ⊢
  have hf := hL.filter (fun a => a.1 != pv.1)
  have hk := (hf.map fun (q,y) => q^(pv.2-y).natAbs.factorization q).prod_eq
  simp only [Fast.rc_eq, List.map_nil, Fast.dc_nil, List.all_cons, List.all_nil, Bool.and_true] at h ⊢
  rw [← hk]
  exact cr_none_perm (hf.filterMap _) h

/-- Pairwise validity of a state. -/
def PV (N : ℕ) (L : List (ℕ × ℤ)) : Prop :=
  L.Pairwise fun a b => a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N

theorem PV_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {x : ℤ} (hS : PV N S)
    (hv : valid N S x = true) : PV N ((p,x) :: S) :=
  List.pairwise_cons.mpr ⟨valid_iff.mp hv, hS⟩

theorem PV_head {N : ℕ} {T S : List (ℕ × ℤ)} {a : ℕ × ℤ} (h : PV N (T ++ a :: S)) :
    valid N S a.2 = true :=
  valid_iff.mpr (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1

theorem dead_ext {N : ℕ} {pv : ℕ × ℤ} : ∀ (T S : List (ℕ × ℤ)), pv ∈ S →
    deadAt N S (T.map Prod.fst) pv = true → PV N (T.reverse ++ S) →
    deadAt N (T.reverse ++ S) [] pv = true
  | [], S, _, h, _ => h
  | (q,y) :: T, S, hp, h, hv => by
    have hv' : PV N (T.reverse ++ (q,y) :: S) := by
      simpa [List.reverse_cons, List.append_assoc] using hv
    have := dead_ext T ((q,y) :: S) (List.mem_cons_of_mem _ hp) (dead_step hp (PV_head hv') h) hv'
    simpa [List.reverse_cons, List.append_assoc] using this

/-! ### Covers -/

/-- Every full valid completion of S by the primes U is dead at some pivot. -/
def Cover (N : ℕ) (S : List (ℕ × ℤ)) (U : List ℕ) : Prop :=
  ∀ T : List (ℕ × ℤ), (T.map Prod.fst).Perm U → (∀ a ∈ T, a.2 ∈ offsets N) → PV N (T ++ S) →
    ∃ pv ∈ T ++ S, deadAt N (T ++ S) [] pv = true

theorem cover_leaf {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {pv : ℕ × ℤ} (hp : pv ∈ S)
    (h : deadAt N S U pv = true) : Cover N S U := by
  intro T hT _ hv
  refine ⟨pv, List.mem_append_right _ hp, ?_⟩
  have h1 : deadAt N S (T.reverse.map Prod.fst) pv = true :=
    dead_perm_unsel (hT.symm.trans ((List.reverse_perm T).symm.map _)) h
  have := dead_ext T.reverse S hp h1 (by rwa [List.reverse_reverse])
  rwa [List.reverse_reverse] at this

theorem cover_branch {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ x ∈ offsets N, valid N S x = true → Cover N ((q,x) :: S) rest) : Cover N S U := by
  intro T hT ho hv
  have hq : q ∈ T.map Prod.fst := (hT.trans hU).mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨⟨q', y⟩, ha, hqq⟩ := List.mem_map.mp hq
  simp only at hqq
  subst hqq
  have hpT := List.perm_cons_erase ha
  have hrest : ((T.erase (q',y)).map Prod.fst).Perm rest :=
    List.Perm.cons_inv (((hpT.map Prod.fst).symm.trans (hT.trans hU)))
  have hLL : (T.erase (q',y) ++ (q',y) :: S).Perm (T ++ S) :=
    List.perm_middle.trans (hpT.symm.append_right S)
  have hsym : ∀ {a b : ℕ × ℤ}, (a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N) →
      (b.2 ≠ a.2 ∧ (b.2 - a.2).natAbs < N) := by
    intro a b hab
    exact ⟨fun e => hab.1 e.symm, by omega⟩
  have hv' : PV N (T.erase (q',y) ++ (q',y) :: S) := (hLL.pairwise_iff hsym).mpr hv
  obtain ⟨pv, hpv, hd⟩ := h y (ho _ ha) (PV_head hv') (T.erase (q',y)) hrest
    (fun b hb => ho b (List.mem_of_mem_erase hb)) hv'
  exact ⟨pv, hLL.mem_iff.mp hpv, dead_perm_state hLL hd⟩

theorem cover_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {rem : List ℕ} {x : ℤ}
    (h : Cover N S (p :: rem)) (hx : x ∈ offsets N) : Cover N ((p,x) :: S) rem := by
  intro T hT ho hv
  have e : (T ++ [(p,x)]) ++ S = T ++ (p,x) :: S := by simp
  have h2 := h (T ++ [(p,x)])
    (by rw [List.map_append]; exact (List.perm_append_singleton _ _).trans (hT.cons p))
    (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ho a ha
      · rw [List.mem_singleton.mp ha]; exact hx)
    (by rw [e]; exact hv)
  rw [e] at h2
  exact h2

theorem cover_done {N : ℕ} : ∀ (rem : List ℕ) (S : List (ℕ × ℤ)), PV N S → Cover N S rem →
    Done N rem S
  | [], S, hv, h => by
    obtain ⟨pv, hp, hd⟩ := h [] (List.Perm.refl _) (fun a ha => by cases ha) hv
    exact fun a => Or.inl (stateMask_dead hp hd a)
  | p :: rem, S, hv, h => fun _ => Or.inr (expand_sound
      (fun x hx hval => cover_done rem ((p,x) :: S) (PV_cons hv hval) (cover_cons h hx)) _)

theorem cover_seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : Cover N (seedSt N i) (p :: rem)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    have hpv : PV N (seedSt N i) := by
      unfold PV seedSt
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨by simpa using hx, by simp only; omega⟩
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · exact cover_done rem _ (PV_cons hpv hv) (cover_cons h hx)

/-! ### The free-order checker (shifted natural offsets, as in Fast) -/

/-- Take the prime with index m out of the list of unplaced primes. -/
def gpick : ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, [] => none
  | 0, q :: r => some (q, r)
  | m+1, a :: r =>
    match gpick m r with
    | none => none
    | some (q, rest) => some (q, a :: rest)

theorem gpick_perm : ∀ (m : ℕ) (U : List ℕ) (q : ℕ) (rest : List ℕ),
    gpick m U = some (q, rest) → U.Perm (q :: rest)
  | m, [], _, _, h => by cases m <;> simp [gpick] at h
  | 0, a :: r, q, rest, h => by
    rw [gpick] at h
    cases h
    exact List.Perm.refl _
  | m+1, a :: r, q, rest, h => by
    rw [gpick] at h
    cases hg : gpick m r with
    | none => rw [hg] at h; cases h
    | some w =>
      obtain ⟨q', rest'⟩ := w
      rw [hg] at h
      cases h
      exact ((gpick_perm m r q rest' hg).cons a).trans (List.Perm.swap _ _ _)

/-- One node: digit k+1 = dead by pivot st[k]; digit 0 then digit m = place the prime with index m. -/
def gnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        Fast.fkids N q (gnode N fuel rest) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def gRange (N fuel : ℕ) (U : List ℕ) (m i lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    (Fast.fkids N q (gnode N fuel rest) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome

def gDead (N : ℕ) (U : List ℕ) (i k : ℕ) : Bool :=
  Fast.fdeadIdx N [(3,i),(2,Nat.sub N 1)] U k

theorem fkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (Fast.decS N))) (st : List (ℕ × ℕ)) :
    ∀ (n j c c' : ℕ), Fast.fkids N p f st n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      Fast.fvalid N j' st = true → P ((p, Fast.dec N j') :: st.map (Fast.decS N))
  | 0, j, c, c', _, j', h1, h2, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv => by
    rw [Fast.fkids] at h
    by_cases hj : Fast.fvalid N j st = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact fkids_cov hf st n (j+1) c2 c' h j' (by omega) (by omega) hv
    · have hj2 : Fast.fvalid N j st = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; exact absurd hv hj
      · exact fkids_cov hf st n (j+1) c c' h j' (by omega) (by omega) hv

theorem gdead_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {k : ℕ}
    (h : Fast.fdeadIdx N st U k = true) : Cover N (st.map (Fast.decS N)) U := by
  rw [Fast.fdeadIdx_eq] at h
  unfold deadIdx at h
  split at h
  · rename_i pv hk
    exact cover_leaf (List.mem_of_getElem? hk) h
  · cases h

theorem mem_offsets {N : ℕ} {x : ℤ} (hx : x ∈ offsets N) : ∃ j, j < 2*N-1 ∧ x = Fast.dec N j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem gnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    gnode N fuel U st c = some c' → Cover N (st.map (Fast.decS N)) U
  | 0, U, st, c, c', h => by
    rw [gnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [gnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine cover_branch (gpick_perm _ _ _ _ hg) (fun x hx hv => ?_)
        obtain ⟨j, hj, rfl⟩ := mem_offsets hx
        exact fkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => gnode_sound N fuel rest s c c' hs) st _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) ((Fast.fvalid_eq N j st).trans hv)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases hd : Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
      · exact gdead_cover hd
      · have hd2 := eq_false_of_ne_true hd
        rw [hd2, cond_false] at h
        cases h

theorem seed_map (N i : ℕ) :
    ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (Fast.decS N) = seedSt N i := by
  simp [Fast.decS, Fast.dec, seedSt]

/-- First-level offsets lo ≤ j < hi of the prime with index m are all covered. -/
def GCov (N : ℕ) (U : List ℕ) (m i lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi →
    valid N (seedSt N i) (Fast.dec N j) = true → Cover N ((q, Fast.dec N j) :: seedSt N i) rest

theorem GCov.of {N fuel : ℕ} {U : List ℕ} {m i lo hi c : ℕ}
    (h : gRange N fuel U m i lo hi c = true) : GCov N U m i lo hi := by
  unfold gRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    refine ⟨q, rest, hg, fun j h1 h2 hv => ?_⟩
    have h3 := fkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => gnode_sound N fuel rest s c c' hs) _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega)
      (by rw [Fast.fvalid_eq, seed_map]; exact hv)
    rw [seed_map] at h3
    exact h3

theorem GCov.app {N : ℕ} {U : List ℕ} {m i a b c : ℕ}
    (h1 : GCov N U m i a b) (h2 : GCov N U m i b c) : GCov N U m i a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv
  · exact c2 j (Nat.le_of_not_lt hj) hh hv

theorem GCov.seed {N p : ℕ} {rem : List ℕ} {m i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : GCov N (p :: rem) m i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  obtain ⟨q, rest, e, hc⟩ := h
  refine cover_seed hr hi (cover_branch (gpick_perm _ _ _ _ e) (fun x hx hv => ?_))
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact hc j (Nat.zero_le _) hj hv

theorem gDead.seed {N p : ℕ} {rem : List ℕ} {i k : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : gDead N (p :: rem) i k = true) : checkOwnerSeed N i = true := by
  have h2 := gdead_cover h
  rw [seed_map] at h2
  exact cover_seed hr hi h2

end Free

namespace Cheap
open Cert Fast Free

/-! ### Class kills: one check at the parent kills a whole set of children

At a state st with the prime C still to place, a pivot pv of st and a set zs of offsets for C:
for every cofactor u allowed at st (cap of st, unplaced rest), either the tests of st already fail,
or for every z in zs the tests of the child (C,z) :: st fail. When C does not divide x_pv - z, the
known part of the child equals that of st and its cofactors are a subset, so the child is dead at pv. -/

def fbit (m j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m j) 1) 1

def fbits (n j m : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih i => pickB (fbit m i) (i :: ih (Nat.succ i)) (ih (Nat.succ i))) n j

def ftest (N p jp : ℕ) (a : ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)

def fclass (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (pv : ℕ × ℕ) (C : ℕ) (zs : List ℕ) : Bool :=
  bif fguard N st rest && inP pv.1 && Nat.blt pv.2 80 && inP C && !(Nat.beq C pv.1) &&
      zs.all (fun z => Nat.blt z 80 && Nat.beq (vq C (fdist pv.2 z)) 0) then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap (ftest N pv.1 pv.2)) ||
          zs.all (fun z => fcr c [] (((C,z) :: others).filterMap (ftest N pv.1 pv.2))))
        (rest.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else false

/-- Either list the full bitmap, or recover it from the unused interval
by omitting zero, one, or two further offsets. This only selects candidates
for `fclass`, so soundness does not depend on the encoder. -/
def maskBase (c : ℕ) : ℕ :=
  match Nat.mod (Nat.div c 16) 4 with
  | 0 => 1
  | 1 => 128
  | 2 => 16384
  | _ => 2361183241434822606848

def placed : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,i) :: st => Nat.add (Nat.shiftLeft 1 (Nat.mod i 80)) (placed st)

def slots (st : List (ℕ × ℕ)) (acc : ℕ) : ℕ :=
  Nat.sub (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.add 36 (flo st 35)))
    (Nat.shiftLeft 1 (Nat.mod (Nat.sub (fhi st 35) 35) 80))) (placed st)) acc

def maskBits (st : List (ℕ × ℕ)) (acc c : ℕ) : ℕ :=
  let x := Nat.mod (Nat.div c 64) (maskBase c)
  match Nat.mod (Nat.div c 16) 4 with
  | 0 => slots st acc
  | 1 => Nat.sub (slots st acc) (Nat.shiftLeft 1 x)
  | 2 => Nat.sub (Nat.sub (slots st acc) (Nat.shiftLeft 1 (Nat.mod x 128)))
      (Nat.shiftLeft 1 (Nat.div x 128))
  | _ => x

/-- Read n class checks: digit k (pivot index), then two length bits and a mask of offsets. Returns the union mask. -/
def hcls (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, acc, c => some (acc, c)
  | n+1, acc, c =>
    match st[Nat.mod c 16]? with
    | none => none
    | some pv =>
      (fun m => bif fclass N st rest pv C (fbits 80 0 m) then
          hcls N st rest C n (Nat.lor acc m) (Nat.div (Nat.div c 64) (maskBase c))
        else none) (Nat.mod (maskBits st acc c) 1208925819614629174706176)

/-- Children of st by prime p, offsets j..j+n-1, skipping offsets in mask. -/
def hkids (N p : Nat) (f : List (Nat × Nat) → Nat → Option Nat) (st : List (Nat × Nat)) (mask n j c : Nat) : Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ r => some r)
    (fun _ ih i r => pickB (fbit mask i) (ih (Nat.succ i) r)
      (pickB (fvalid N i st)
        (Option.rec (motive := fun _ => Option Nat) none
          (fun rr => ih (Nat.succ i) rr) (f ((p,i)::st) r))
        (ih (Nat.succ i) r))) n j c

/-- One node. Digit 0, m: place prime m, every child below. Digit 15, m, n, n classes: place prime m,
class-covered children skipped. Digit k+1: dead by pivot st[k]. -/
theorem fbitsStep (n j m : Nat) :
    fbits (n+1) j m = (bif fbit m j then j :: fbits n (Nat.succ j) m else fbits n (Nat.succ j) m) := by
  change pickB (fbit m j) (j :: fbits n (Nat.succ j) m) (fbits n (Nat.succ j) m) = _
  cases fbit m j <;> rfl

theorem hkidsStep (N p : Nat) (f : List (Nat × Nat) → Nat → Option Nat)
    (st : List (Nat × Nat)) (mask n j c : Nat) :
    hkids N p f st mask (n+1) j c =
      (bif fvalid N j st && !(fbit mask j) then
        match f ((p,j) :: st) c with
        | none => none
        | some c' => hkids N p f st mask n (Nat.succ j) c'
      else hkids N p f st mask n (Nat.succ j) c) := by
  change pickB (fbit mask j) (hkids N p f st mask n (Nat.succ j) c)
    (pickB (fvalid N j st)
      (Option.rec (motive := fun _ => Option Nat) none
        (fun r => hkids N p f st mask n (Nat.succ j) r) (f ((p,j)::st) c))
      (hkids N p f st mask n (Nat.succ j) c)) = _
  cases fbit mask j <;> cases fvalid N j st <;> cases f ((p,j)::st) c <;> rfl

def hnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) => hkids N q (hnode N fuel rest) st 0 (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Nat.beq (Nat.mod c 16) 15 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        match hcls N st rest q (Nat.mod (Nat.div c 256) 16) 0 (Nat.div c 4096) with
        | none => none
        | some (acc, c2) => hkids N q (hnode N fuel rest) st acc (Nat.sub (Nat.mul 2 N) 1) 0 c2
    else bif fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

/-- Chunk check: children lo..hi-1 of st by the prime with index m, skipping mask. -/
def hRange (N fuel : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) => (hkids N q (hnode N fuel rest) st mask (Nat.sub hi lo) lo c).isSome

/-- Chunk check: the classes of a class node (children by prime m covered by the union mask). -/
def hClass (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (n mask c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    match hcls N st rest q n 0 c with
    | none => false
    | some (acc, _) => Nat.beq acc mask


/-! ### Soundness -/

theorem fbit_eq (m j : ℕ) : fbit m j = m.testBit j := by
  show Nat.beq ((m >>> j) &&& 1) 1 = _
  rw [nbeq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]

theorem mem_fbits {m z : ℕ} : ∀ (n j : ℕ), z ∈ fbits n j m ↔ j ≤ z ∧ z < j + n ∧ fbit m z = true
  | 0, j => by change z ∈ ([] : List ℕ) ↔ _; simp; omega
  | n+1, j => by
    rw [fbitsStep]
    cases hb : fbit m j
    · rw [cond_false, mem_fbits n (Nat.succ j)]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, by omega, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; rw [hb] at h3; cases h3
        · omega
    · rw [cond_true, List.mem_cons, mem_fbits n (Nat.succ j)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨le_refl _, by omega, hb⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · exact Or.inl e.symm
        · exact Or.inr ⟨by omega, by omega, h3⟩

theorem lgo_mono (q : ℕ) : ∀ (f n n' : ℕ), n ≤ n' → lgo q f n ≤ lgo q f n'
  | 0, _, _, _ => le_refl _
  | f+1, n, n', h => by
    simp only [lgo, nble, Bool.cond_decide]
    by_cases h1 : q ≤ n
    · have h2 : q ≤ n' := le_trans h1 h
      rw [if_pos h1, if_pos h2]
      exact Nat.succ_le_succ (lgo_mono q f _ _ (Nat.div_le_div_right h))
    · rw [if_neg h1]; exact Nat.zero_le _

theorem fcap_cons (N : ℕ) (a : ℕ × ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    fcap N (a :: st) jp ≤ fcap N st jp := by
  rw [← fcap_eq, ← fcap_eq, List.map_cons]
  exact gap_cons N _ _ _

theorem fcr_cons_tup {c : ℕ} {t0 : PreparedTest} {L : List PreparedTest}
    (h : fcr c [] (L.map tup) = true) : fcr c [] (tup t0 :: L.map tup) = true := by
  rw [fcr_eq] at h
  rw [← List.map_cons, fcr_eq]
  exact cr_none_cons h

theorem fclass_dead {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {pv : ℕ × ℕ} {C : ℕ} {zs : List ℕ}
    (h : fclass N st rest pv C zs = true) {z : ℕ} (hz : z ∈ zs) :
    fdeadAt N ((C,z) :: st) rest pv = true := by
  unfold fclass at h
  cases hg : (fguard N st rest && inP pv.1 && Nat.blt pv.2 80 && inP C && !(Nat.beq C pv.1) &&
      zs.all (fun z => Nat.blt z 80 && Nat.beq (vq C (fdist pv.2 z)) 0))
  · rw [hg, cond_false] at h; cases h
  rw [hg, cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hgu, hp1⟩, hp2⟩, hC⟩, hCp⟩, hzs⟩ := hg
  have hz2 := hzs z hz
  simp only [nblt, nbeq, decide_eq_true_eq] at hz2 hp2
  have hgu' := hgu
  simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hgu'
  obtain ⟨⟨hN, hst⟩, hun⟩ := hgu'
  have hfil : ((C,z) :: st).filter (fun a => !(Nat.beq a.1 pv.1)) =
      (C,z) :: st.filter (fun a => !(Nat.beq a.1 pv.1)) := List.filter_cons_of_pos (by simpa using hCp)
  unfold fdeadAt
  have hg2 : (fguard N ((C,z) :: st) rest && inP pv.1 && Nat.blt pv.2 80) = true := by
    simp only [fguard, Bool.and_eq_true, List.all_cons, List.all_eq_true, nble, nblt, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hN, ⟨hC, hz2.1⟩, hst⟩, hun⟩, hp1⟩, hp2⟩
  rw [hg2, cond_true]
  simp only []
  rw [hfil]
  have hkn : fkn pv.2 ((C,z) :: st.filter (fun a => !(Nat.beq a.1 pv.1))) =
      fkn pv.2 (st.filter (fun a => !(Nat.beq a.1 pv.1))) := by
    rw [fkn, hz2.2]; exact Nat.one_mul _
  rw [hkn, fall_eq]
  beta_reduce at h
  rw [fall_eq] at h
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have hd2 : d ∈ A325480Modular.divisorChoices
      (rest.map fun q => (q, lg q (fcap N st pv.2))) :=
    dc_mono (fun q => lg q (fcap N st pv.2)) (fun q => lg q (fcap N ((C,z) :: st) pv.2))
      (fun q => lgo_mono q 7 _ _ (fcap_cons N _ _ _)) rest d hd
  have h1 := h d hd2
  simp only [Bool.or_eq_true, List.all_eq_true] at h1
  rcases h1 with h1 | h1
  · -- the tests of st already fail
    have ho : ∀ a : ℕ × ℕ, a ∈ st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1)) → a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
      intro a ha
      have h := hst a (List.mem_filter.mp ha).1
      refine ⟨inP_prime h.1, ?_⟩
      have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
      omega
    have e1 := ftests_eq (N := N) pv.1 pv.2 (by omega) _ ho
    have e1' : (st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).filterMap (ftest N pv.1 pv.2) =
        (((st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).map (decS N)).filterMap
          (fun (q,y) => prepareTest N pv.1 q (dec N pv.2 - y))).map tup := e1
    rw [e1'] at h1
    show fcr _ [] (((C,z) :: st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).filterMap (ftest N pv.1 pv.2)) = true
    rw [List.filterMap_cons, e1']
    have eC : ftest N pv.1 pv.2 (C,z) = (prepareTest N pv.1 C
        (bif Nat.blt pv.2 z then -((fdist pv.2 z : ℕ) : ℤ) else ((fdist pv.2 z : ℕ) : ℤ))).map tup := by
      have hf : fdist pv.2 z = (pv.2 - z) + (z - pv.2) := rfl
      have hd : fdist pv.2 z < 128 := by omega
      exact fprepD_eq pv.1 _ (inP_prime hC) hd (by omega)
    rw [eC]
    cases prepareTest N pv.1 C _ with
    | none => exact h1
    | some t0 => exact fcr_cons_tup h1
  · exact h1 z hz

theorem fclass_cover {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {pv : ℕ × ℕ} {C : ℕ} {zs : List ℕ}
    (h : fclass N st rest pv C zs = true) (hp : pv ∈ st) {z : ℕ} (hz : z ∈ zs) :
    Cover N (((C,z) :: st).map (decS N)) rest := by
  have h2 := fclass_dead h hz
  rw [fdeadAt_eq] at h2
  exact cover_leaf (List.mem_map_of_mem (List.mem_cons_of_mem _ hp)) h2

/-- Offset j of C is covered by some class check. -/
def ClassOK (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C j : ℕ) : Prop :=
  ∃ pv ∈ st, ∃ zs, fclass N st rest pv C zs = true ∧ j ∈ zs

theorem ClassOK.cover {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {C j : ℕ}
    (h : ClassOK N st rest C j) : Cover N (((C,j) :: st).map (decS N)) rest := by
  obtain ⟨pv, hp, zs, h1, h2⟩ := h
  exact fclass_cover h1 hp h2

theorem fbit_lor (a b j : ℕ) : fbit (Nat.lor a b) j = (fbit a j || fbit b j) := by
  rw [fbit_eq, fbit_eq, fbit_eq]
  exact Nat.testBit_lor a b j

theorem fbit_zero (j : ℕ) : fbit 0 j = false := by
  rw [fbit_eq]; exact Nat.zero_testBit j

theorem hcls_sound (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) :
    ∀ (n acc c acc' c' : ℕ), hcls N st rest C n acc c = some (acc', c') →
      ∀ j, fbit acc' j = true → fbit acc j = true ∨ ClassOK N st rest C j
  | 0, acc, c, acc', c', h, j, hj => by
    rw [hcls] at h; cases h; exact Or.inl hj
  | n+1, acc, c, acc', c', h, j, hj => by
    rw [hcls] at h
    cases hk : st[Nat.mod c 16]? with
    | none => rw [hk] at h; cases h
    | some pv =>
      rw [hk] at h
      simp only [] at h
      cases hf : fclass N st rest pv C (fbits 80 0 (Nat.mod (maskBits st acc c) 1208925819614629174706176)) with
      | false => rw [hf, cond_false] at h; cases h
      | true =>
        rw [hf, cond_true] at h
        rcases hcls_sound N st rest C n _ _ acc' c' h j hj with h2 | h2
        · rw [fbit_lor] at h2
          rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
          · exact Or.inl h3
          · refine Or.inr ⟨pv, List.mem_of_getElem? hk, _, hf, ?_⟩
            rw [mem_fbits]
            have hm := h3
            rw [fbit_eq] at hm
            have hj80 : j < 80 := by
              by_contra hc
              have hx : Nat.mod (maskBits st acc c) 1208925819614629174706176 < 2^j :=
                lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
                  (le_trans (by norm_num : (1208925819614629174706176:ℕ) ≤ 2^80)
                    (Nat.pow_le_pow_right (by norm_num) (by omega)))
              rw [Nat.testBit_eq_false_of_lt hx] at hm
              cases hm
            exact ⟨Nat.zero_le _, by omega, h3⟩
        · exact Or.inr h2

theorem hkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (decS N))) (st : List (ℕ × ℕ)) (mask : ℕ) :
    ∀ (n j c c' : ℕ), hkids N p f st mask n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      fvalid N j' st = true → fbit mask j' = false → P (((p, j') :: st).map (decS N))
  | 0, j, c, c', _, j', h1, h2, _, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv, hm => by
    rw [hkidsStep] at h
    by_cases hj : (fvalid N j st && !(fbit mask j)) = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact hkids_cov hf st mask n (j+1) c2 c' h j' (by omega) (by omega) hv hm
    · have hj2 : (fvalid N j st && !(fbit mask j)) = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; rw [hv, hm] at hj; exact absurd rfl hj
      · exact hkids_cov hf st mask n (j+1) c c' h j' (by omega) (by omega) hv hm

theorem branch_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ j, j < 2*N-1 → fvalid N j st = true → Cover N (((q,j) :: st).map (decS N)) rest) :
    Cover N (st.map (decS N)) U := by
  refine cover_branch hU (fun x hx hv => ?_)
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact h j hj ((fvalid_eq N j st).trans hv)

theorem hnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    hnode N fuel U st c = some c' → Cover N (st.map (decS N)) U
  | 0, U, st, c, c', h => by
    rw [hnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [hnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine branch_cover (gpick_perm _ _ _ _ hg) (fun j hj hv => ?_)
        exact hkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => hnode_sound N fuel rest s c c' hs) st 0 _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) hv (fbit_zero j)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases h15 : Nat.beq (Nat.mod c 16) 15 = true
      · rw [h15, cond_true] at h
        cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
        | none => rw [hg] at h; cases h
        | some w =>
          obtain ⟨q, rest⟩ := w
          rw [hg] at h
          simp only [] at h
          cases hc : hcls N st rest q (Nat.mod (Nat.div c 256) 16) 0 (Nat.div c 4096) with
          | none => rw [hc] at h; cases h
          | some w2 =>
            obtain ⟨acc, c2⟩ := w2
            rw [hc] at h
            refine branch_cover (gpick_perm _ _ _ _ hg) (fun j hj hv => ?_)
            cases hm : fbit acc j with
            | true =>
              rcases hcls_sound N st rest q _ 0 _ acc c2 hc j hm with h1 | h1
              · rw [fbit_zero] at h1; cases h1
              · exact h1.cover
            | false =>
              exact hkids_cov (P := fun S => Cover N S rest)
                (fun s c c' hs => hnode_sound N fuel rest s c c' hs) st acc _ 0 _ _ h j (Nat.zero_le _)
                (by rw [Nat.zero_add]; exact hj) hv hm
      · have h152 := eq_false_of_ne_true h15
        rw [h152, cond_false] at h
        by_cases hd : fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
        · exact gdead_cover hd
        · have hd2 := eq_false_of_ne_true hd
          rw [hd2, cond_false] at h
          cases h

/-! ### Assembly of chunk checks -/

/-- Children lo..hi-1 by the prime with index m, outside mask, are covered. -/
def HC (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi → fvalid N j st = true →
    fbit mask j = false → Cover N (((q,j) :: st).map (decS N)) rest

/-- Children in mask by the prime with index m are covered. -/
def CC (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, fbit mask j = true → fvalid N j st = true →
    Cover N (((q,j) :: st).map (decS N)) rest

theorem HC.of {N fuel : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask lo hi c : ℕ}
    (h : hRange N fuel U m st mask lo hi c = true) : HC N U m st mask lo hi := by
  unfold hRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨q, rest, hg, fun j h1 h2 hv hm => hkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => hnode_sound N fuel rest s c c' hs) _ _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega) hv hm⟩

theorem HC.app {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask a b c : ℕ}
    (h1 : HC N U m st mask a b) (h2 : HC N U m st mask b c) : HC N U m st mask a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv hm => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv hm
  · exact c2 j (Nat.le_of_not_lt hj) hh hv hm

theorem HC.one {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask j q : ℕ} {rest : List ℕ}
    (hg : gpick m U = some (q, rest)) (h : Cover N (((q,j) :: st).map (decS N)) rest) :
    HC N U m st mask j (j+1) :=
  ⟨q, rest, hg, fun j' h1 h2 _ _ => by
    have : j' = j := by omega
    subst this; exact h⟩

theorem CC.of {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {n mask c : ℕ}
    (h : hClass N U m st n mask c = true) : CC N U m st mask := by
  unfold hClass at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    simp only [] at h
    cases hc : hcls N st rest q n 0 c with
    | none => rw [hc] at h; cases h
    | some w2 =>
      obtain ⟨acc, c2⟩ := w2
      rw [hc] at h
      simp only [nbeq, decide_eq_true_eq] at h
      subst h
      refine ⟨q, rest, hg, fun j hj _ => ?_⟩
      rcases hcls_sound N st rest q n 0 c acc c2 hc j hj with h1 | h1
      · rw [fbit_zero] at h1; cases h1
      · exact h1.cover

theorem CC.union {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {a b : ℕ}
    (h1 : CC N U m st a) (h2 : CC N U m st b) : CC N U m st (Nat.lor a b) := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hj hv => ?_⟩
  rw [fbit_lor] at hj
  rcases Bool.or_eq_true_iff.mp hj with h | h
  · exact c1 j h hv
  · exact c2 j h hv

theorem CC.cast {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {a b : ℕ}
    (h : CC N U m st a) (e : a = b) : CC N U m st b := e ▸ h

theorem CC.zero {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {q : ℕ} {rest : List ℕ}
    (hg : gpick m U = some (q, rest)) : CC N U m st 0 :=
  ⟨q, rest, hg, fun j hj _ => by rw [fbit_zero] at hj; cases hj⟩

theorem node_cover {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask : ℕ}
    (h1 : HC N U m st mask 0 (2*N-1)) (h2 : CC N U m st mask) : Cover N (st.map (decS N)) U := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine branch_cover (gpick_perm _ _ _ _ e1) (fun j hj hv => ?_)
  cases hm : fbit mask j with
  | true => exact c2 j hm hv
  | false => exact c1 j (Nat.zero_le _) hj hv hm

end Cheap

theorem r36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide

set_option maxHeartbeats 0 in
abbrev top61 : Free.Cover 36 (Cert.seedSt 36 61) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,61),(2,35)] 0 0 40 0xc582423e46d013f33c90b78b04847c552429fbf7fefbd1fb0000003111f325490a78b04847c3dfbf7efd6bf000000191178421e108787df3bfffc9e70000003226f44dfbf765e6fd0000001888f8aa4853c9fa023ea69010f23c90b787ff5fdfed5eb0000003226f160908faba4c43feeffcfba3f60000006223e62a9214f160908f8029ea6d010f160908fa454043d222021e4ed013f160908f8aa4853c36bb7fffcc7e800000181378421e10afa2b44c4ff5ef5d8c13740000006223e62a9214f14c908798a64843d176ffdffb9e60000006223e66299210f24c90878b7405bc9ca027e2c1211f57498878bdfbbbe75ec000000c447c215f548809fa9b4043c215f41bbfb7feedd8000001888f8a64843c532421e622e1013f316c98a786dfdbdf7764000000c447c582423e10b7842de009f9364c53c216f085bc9b2629e10b7819debf577ac000000c447c522027e485013f23680a78aa4853cc582623e077f6efddf20000003111f0c53c3013ff7efeed8000001812793a4053c0008400800000000064037acff9dfb0000003121f16c98a78aa4853c9d2027e4d9314f00000801002000000190055fbfd57e4000000c487c90a029e47d014f23880a7ab8404fc9ba029e4d5014f160988f8b04c47c0004000010000000064007dadfd85a0000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,61),(2,35)] 0 40 52 0x662c1211f160908fa9b4043d22a021e2c1211f160908f8b04c47dde5f9dfbbb60000006223e6c1211f35490a78b04847c49f2029e6a9214f14c908799f4453ffadbd7abbf60000006223e6c1211f160908f8b04847c8f242de46d013f160908f8b04847ccf2229ffe7fe53d9fb0000003111f330847ccd52429e681215f35490a799e485bc211f368989fa6bdefa7e65e4000000c447cccf242de679216f3534808792a4853ccf242de08a7dfd7787f77ec000000c447cc582423e2c1211f34c9087999e485bcc5db08447c216f34dd9df77eeb48000001888f8b04847c562427e6a9214f33c90b79a04857ccf242de22c1211f160908fa5dc77adf57ec000000c447cc9fa229e666fd114f14c90879b04c47dfef7df79be60000006223e1ff5efdf6f6bc000000c89bc016f34c908793e4453c9f2229e2c1211f160908f8b04847cdf2229e299210f4ffbd766cee18000001888f8229e679216f0853c211f0453c582423e08a79ffdd7af367ec000000c447cd4f242dea6d010f25490a793b404fcc552429e6f1114fbfbbf3f26fd8000001888f98b04847c562427e681215f24480a7998b04847cdb2629e5f5f6ff95fb0000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,61),(2,35)] 0 52 66 0x18b04847c562427e2b1213f24480a7998b04847caebedffabe00000006223e64c1211f004fd10242be2b1213f160908feedffbef47e0000000c447cc952429e4b1213f0cfafffb79bd8000000644de4a9214f25490a787dd3bfffd9e40000003226f4debf765eefc0000001888f8aa4853d4da021e2479216f0ffcbfbfdbbd4000000644de2c1211f5749887fd9ff9f767e8000000c447c582423e2c1211f158909f9224053c582423e2c1211f1315490a7842de299210ff89fb1fee758000001888f98aa4853c532421e6299210f4ddaff7feef98000001888f999264843c932421e2dd016f15490a78b04847c310fd7b7777cefd8000001888f8b04847c552429ea6d010f15490a7a7ddddbff77ec000000c447ccd2a229e2c1211f53680878aa4853c210f34c9087842be67f73effc5bb0000003111f334888a79a44453c582423e515013f160908f93e4053c8f242de299210f085bd5d2621fd675afd5deb0000003111f160908f8229e08a78b04847c114f30c53fdefcddfbbf40000006223e689114f24488a79224453c45b1f8ffefcdffdb9e0000006241e689114f0ffebef7fb3de0000006241e2c1211fffbd27fcefd8000001888f9214453c582423ea6d010f34c90879a64843c90a229e9ff57aff55fb0000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,61),(2,35)] 0 66 71 0x582423e8b1213f44c908798b04847d182423e773feffd4000000003111f133bfbdf7fee800000001888f87bf7afdfbd000000003222f25490a792a4853c582423fbf7beefdd800000003111f25490a788b04847c582423fdf77effd9c00000003111f10853c582423fef7fefedde00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,61),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,61),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed61 : checkOwnerSeed 36 61 = true :=
  Free.cover_seed r36 (by decide) top61

set_option maxHeartbeats 0 in
abbrev top62 : Free.Cover 36 (Cert.seedSt 36 62) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,62),(2,35)] 0 0 40 0x15690a79224053c95a429e485215f0ffddbffd3bb8000000644de10879fbbfd3fe67d8000000c447c55a429e66d010f238809f9214857d60262be6e5114fff7fe7bd6fa0000001888f992b4853c53a421e29d210f15690a79274843c5a26fcff1df55be0000003026f25690a792b4853d55a02de0fabfd7fe97f0000000c087c53a421e29d210f14e9087ac04c57ec9df0fd692c0000006223e62c5211f162908f8b14847c95a429e471213f0853c90a42be2ad214f36e88a79b74453cd5a429f7ef7dc5b9e00000003111f15690a78ab4853c95a429e00a79274843c922023e49d210f14e90878606b77f5f4e60000003120f36a88a7bf9b95fcf3d0000000c447c215f0857c53a421e10878a74843d20262be10af9fbdf7fe5598000000c447c53a421e6229d210f333e90b78a74843c53a421eb01315f53e90b78fbdf776f208000000c447c55a429e481014f0853d10a42be4ed014f14e9087a8ba59188787bdf7f4d758000000c447c53a421eb01315f25690a799244847cc53a421e29d210f032febfded30000001888f8a74843c5b2629e24e5013f033feff5efb0000001888faba4c43c8f2027e6ad1313f5749887aba4c43c05ffbbf7ac40000006223e4d9314f156e809f8b64c53c004800800000000006400dbdfbadf40000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,62),(2,35)] 0 40 52 0x6ad214f54c809f891f485bc2fe6fefddeff000000181278421e6ad214f0801870e1c3840000006045e67d216f48098aff7bf76de7518000000c447cd6a427e6ad214f33e90b79a74843c56a02de6ad214f34e90878a74843c114f33e88a7f937d3fef358000000c447cd5a429e285215f335690a79ab4853cd22423e29d210fff67e3fd6fb0000001888f9ab4853cc214f314e9087ffbbf6f6f7d8000000c447cc016f33e90b793f4053c28472124f34290af9ab4853cd5a429e671114f47f7f6edd0f90000001888f86b4e4447e216eb777bab5d8000000c487c210f35690a79ab4853cd5a429e66d9314fff7fed7cea10000001888f9ab4853c213f38088a7a9c484fca2a027e501114f28088a79a9c484fce02229fb47f9f6adf60000003111f334e90879244053c8a32085fdf5bf7eb7c0000006049e6ad214f18098afbfb777eef7d8000000c447c214f34e90878229e08a78429e69d210f0453c114f33e90b79f7bbf296d7d8000000c447c9ea229e485014f34e9087a464043ccd5a429ffebf9debdf60000003111f324290af91f485bc8fa42de2ad214f37888a7a7fbff71cf7d0000000c447cccfa42de67d216f0ffdbfebf7bb4000000644de685215f25690a799f485bccfa42de7dc4f5febdf60000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,62),(2,35)] 0 52 65 0xab4853c912029e499011f24290af87faedffebdd80000003226f162908f9fabfd3fee7c0000000c447c55a429e2471013f24290afac04c57ff9ff9ef7be80000006223e6485215f54e908792b4853c95a429e471213f0853c90a42be2ad214f54e90878ab4853d4fa42df7e77dc5bde00000003111f53e90b78ab4853c55a429e00a79274843c53a421e4ad214f24e90878ab4853fe17cbfd7bec0000006223e2ad214f15690a792b4853c912029e49d210f248808f91f485bc53a421e18187effff798000000c09bc55a429ffe4e57f3df40000003111f15690a7a214857c8fa42de10878a74843c55a429e901315f58098afffb9f7fe5598000000c447ccd232021e47d216f3ef7beefdefb0000001888f9a54453c55a429e49d210f0853d10a42be69d210f15690a78602fbeff7d560000003226fef79efe9afb0000001888f9a74843c2ff3afdffe5f000000189079a44453cc922229e629d210f58098affd9775fef6d8000000c447c114f34e9087845ef2df97dca0000003121f3828087845ef2ff93dca0000003121f0c53fdcfdbfd7bec0000006223e69d210f25690a799a74843c53a421ea85215fff7faefdeb30000001888f9a74843cd0a229e6485114f0bec7f73fb9fc0000006243e7bebf9ff9df60000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,62),(2,35)] 0 65 71 0x113a421e89d210f44e908792b4853ccd16a427eb47fdffac000000003111f44e908792b4853cefdbfbff7a000000006223e2ad214f328280a78027e00a78ab4853f3dffbcb7b000000006223e4ad214f15690a78ad484ffbdffbff7a800000006223e600a793f404fc8fa42de2ad214ff77fee3def00000001888f98ad484fccfa42dea2376dfbf7fdf00000003213f15a909f92b4853c8fa42de2b5213f0d68299af01200000006041fd44f5febdf00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,62),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,62),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed62 : checkOwnerSeed 36 62 = true :=
  Free.cover_seed r36 (by decide) top62

set_option maxHeartbeats 0 in
abbrev top63 : Free.Cover 36 (Cert.seedSt 36 63) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,63),(2,35)] 0 0 41 0x18ac4853c91242be1572f5ebc72f0000000c08bca2a027e200a793d4053c210f0843c562429e1035fff7eb7b0000000c483f7bdc6f45ad80000006223e2b1214f25890a79a0485bca2a027e10a78a84843c3064e9d3a64600000018917a7f772fed77a0000000c447cc562429e489215f0d9258887c562429e489014f127286014f25890a793d4047c8ea027e1ff71fff8b7f0000000c08fc562429e2b1214f15090879c04c57d53de65eda180000006223e2b1214f54090b78b24847c013f30d71d888fc90242de10879ff47a7fcd7b0000000c447ccc90242de505014f27a809f920485bc542421e7bdffbcb796c0000003111f1509087842be10af842be00a798ac4853c215f0857c542421e10afbe77e7ec43b0000000c447c010f25890a791d404fc9e2029e00878a84843c542421e2b1214f3efddf78ab60000001888f842de10b7842de18f77ffbcf6f0000000c89bcc216f150908798a84843c36496221f164fd6fbed40000001888f8ac4853c91242be501010f0843c5ba027e2b1214f0d71d888fc562429e2a1210f0affdff96420000001888f8b64c53c013f125890a7aba404fc5b2629eb01315f06f7d9fbcb60000001888f8a6404fc013f24090b79364c53c9c2029e2d9314f02fecffbaf20000001888f8a84843c49e2029e1006ffcddf780000000c093c0101000400000000064017f3fd5de80000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,63),(2,35)] 0 41 55 0x35090879a6404fca2a027e08a78ac4853cd92423e18a7fb7f27fdd7b0000000c447cd62429e2b1214f24488a792c4853ca02029e489114f085bcd12229fd5ff1f77dac0000003111f334288a79a14453cd0a229e6b1214f25890a79214453cd0a229e1ae3b111f8b64c53cd0a229f48ffbdf55e80000003111f350908798429e62a1210ffeff8fdbef60000001888f89c04c5bcd2a225e20040000400000000320020022000400000018b76ef2ef67d0000000c0dfcd0242de515013f07fb7e6f6f8f80000006049e6b1214f0857cd62429ffcffb7f5cec0000003111f335890a79a14043cd62429e701014f07f9f9f7bf3f80000006049e6a1210f34090b7ef6eeed5f7b0000000c447ce12229e709114f24880a7945404fcd62429e2a1210f14090b7860dfff1ffde00000003124ff8fedebbcf60000001888f92c4853cd62429e65fdffbef7de40000003111f38088a79404453ca2a027e681216f338088a7ff7bceddf7b0000000c447cd0242de08a78429e08a7842be08a7ff6fef6df3b0000000c447c9f2229e17b3fddf6e7f0000000c087c8ea027e6f9114f37c88a799ac4853ffbff6daebd00000006223e6f5114f37a88a78029e17b7fef7bf5e0000000c093c9ea229e6a1210f35890a78421e2c9211f37a88a79f77da3f8c7b0000000c447c562429e2b9213f15090879a0485bc9b2629f3dffbff7cec0000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,63),(2,35)] 0 55 67 0x15890a78ae484fc542421e2a1210f1509087cb7feffdf380000000c447cc010f15c909f8554bd7af5cb00000003022f28a809f88029e00879a84843c562429e2b9213f48098afed7b8de9b580000000c447c562429e4b1214f2509087945404fc214f15090878608bee5f70e80000003221ffcee5fdbef40000001888f8ac4853cd0242de2a1210f0053cc35c76223f24090b78421e2c9211f3fe0f4ff9af60000001888f99920485bca0a029e009f920485bc542421e7bd7fbcb7d6c0000003111f35288a7a224857c542421e515013f125890a785dcbef7f79f80000003021f15890a78a84843c216f15090878a84843f795f67ef8480000006223e2a1210f28a809f8ac4853c014f315890a78ac4853c562429e2a1210f1509087fe77e7ec47b0000000c447cd42421e289215f24090b791d404fce0a021e2a1210f15890a7fd7bef39f7b0000000c447cd32229e681216f15890a79a24857cc92a423e2a1210f3150908786c92c443fec97adf7de80000003111f34a88a79224857c91242be10879a54453c562429e695114f34090b78ac4853c542421ff5fbbff2c840000003111f34090b7945404fc4962429e491114f44490af9a44453c522229ffdedb3f796c0000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,63),(2,35)] 0 67 71 0x19b453088f892c4853c30c9ea193c0000000019127842bf7dffbdf7c000000003111f3325890a792c4853c013f16e808f9af7fed39f600000000c447c562429e00a785cdffbdffd400000003024f24090b792e484fc542421e10878b24847c572427fddf68ff31c00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,63),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,63),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed63 : checkOwnerSeed 36 63 = true :=
  Free.cover_seed r36 (by decide) top63

set_option maxHeartbeats 0 in
abbrev top64 : Free.Cover 36 (Cert.seedSt 36 64) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,64),(2,35)] 0 0 41 0x15a90a787fbf7efdb9f00000003222f24480a792d4853c9ea029e6ed114f0857ef7eeff97b900000006223e62b5214f0857d50a42de10af842be1fabefd7f76a0000000c88fc215f15a90a7842be19e4befdf3680000000c49bc215f33e8087870d2404de4b5214f25a90a7842be10af84fcec047e1eedffff357a0000000c09bc215f0857c56a429e2b5214f085bc10d7bf7feeec00000018137a00301bb0160000000c447cc9ea023e2cd211f324290b79b94453ff7fef795bb00000006223e10af842be2b5214f0857c96a429e10af842be10b7861bfffaff1580000003226f75dfaf77aac0000001888f842be10afaa1485bc014f0053c54a421e4b5214f0857c215f15290878a94843f95f8bfde1b00000006223e2a5210f15a90a7992d4853c96a429e10af842befbcf6fef4d80000003111f150809f842de10b7842be4ed013f0857cf7e6fedfab00000006223e10af842be10af8ad4853c9da027e2a5210f0857c215f1cb7bff7e480000001888f8af484fc215f0857c204ffb7fdaec0000001810f8027e4ed013f34290b7842de097f3fef9580000003111f0857c912029e2200a79414043c30567eb3f4840000001910f862be0bf7736fdc00000003111f148809f842be10af890bd6100a7842be22e99c621e03ff3ceddd00000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,64),(2,35)] 0 41 55 0x19ad4853c114f0857cc114f0857c114f0453c114f0453c305ff5dffee0000000189078229ebaee7fe2d800000003111f0857c215f0857c210f15a90a7feffcfe9f760000000c447c215f0857c215f0ff7be5fff3e00000006241e6ed013f0857cd4a421e186ffebbff740000000c483fd7da7fde3b00000006223e10af842be10af9a64847cd0a42de6610af9a1485bcd4a421ee3af5fef4d80000003111f0857c215f0857cc54a421e10affeffdbd3f720000000c447c216f134480af842de0081008001000000031fdad3bbfeb40000001813f842be6b5214f0857c215f0843cc114ffddfbdb3ee80000001888f9842be10af925404fc215f28488a79842be4f8fe3defdd00000003111f15e909f9842be10af842be00a78a94843c9fa029e705010f08377efdfbb300000006245e737c7eafdd80000003111f0453c214f0453c215f27a80a78421e08a7842be10affefddb59b720000000c447ccdfa229e10af842be4fd114f0857ccdfa229f7bd7778fdd80000003111f3352908793e4453cdf2229e66f9114ffdffbde76e80000001888f842be10af842be17abfddfae7e0000000c087c215f37a88a7fe9f5fbbf760000000c447c215f15a90a78421e10af8421e610879a1485bc9da027e1087842de699bf3ee79580000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,64),(2,35)] 0 55 70 0x2bd213f154809f842be4bd213f25a90a79294843eb7aeefdfa000000006223e22a5210f176809f8af484ff77fef7ddb000000006223e10af842be10af9224053c215f176809ff69f5fbbf700000000c447c215f15a90a7842be10af8a94843cca2a027e4fd013f176809f8a94843c216f344df9f77ca00000001888f8ad4853c3d9fbbffdab8000000191379224053c96a429e00878ad4853c215fb9fbbfe7ee00000001888f993d4047c54a421e6485216f1529087fe7fdef2f760000000c447c215f0857c56a429e10af92d4853c215f0857c215f085bc30d7ffd7fcac00000019137baafd7bbd560000000c447c215f0857cd0a42de10af8029e2a5210f25a90a7842be10af8a94843c54a421fca7c5fef4d80000003111f15a90a79224053c013f27a80a7842be10af841a3ffd5f1c00000003126f0857ff73eff9fa100000006223e4b5214f152908792d4853c2fdedbf77efc0000001813798a94843ff7beeddfba00000006223e4a1013f24290b7a9e4043c215f276809f842bffbe37f6fdd80000003111f34c88a7842be10af842be499114f24c88a79a64453c215f0857f72ceffdf9a00000006223e610ebcfde7e600000000c487cd2a229e10af842be495114f28a809f9254453cd2a229e10b79ca5ecffbe560000000c447c215f24480a7888029e10af9a44453c56a429ffbf5736fdd00000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,64),(2,35)] 0 70 71 0x25a90a788ad4853c9ea029efbf76fefc000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,64),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,64),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed64 : checkOwnerSeed 36 64 = true :=
  Free.cover_seed r36 (by decide) top64

set_option maxHeartbeats 0 in
abbrev top65 : Free.Cover 36 (Cert.seedSt 36 65) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,65),(2,35)] 0 0 45 0x64a5013f0053c49f2029e6fd114f7bf777cfed80000001888fa244857c942027e66a9210f1549087fd7dbff5f6c0000000c447cdea229e6f5114f327a88a789bc404fc210ffaef1fe7ed80000001888f8b0484fc932029e495013f15490878ae4853cc552421ef7f6efd7da00000003111f3160909fa244857c552421e499013f0053c552421e515013f25c90a79404053c5ba02de2a9210f085bcdda229e6ed114f2bbe1dada180000001888f85f6bfff5ddf00000003023f252809f8aa4843c972429e22d1211f27c80a78aa4843c552421e6e9114ffbd767cee180000001888f8b0484fc552421e2a9210f15490879214053ca12029e4f9013f1549087aa2485bfadbd7abdb600000006223e2a9210f25c90a78027e2f1013f168908f8637defbef5900000003223fbbfb7feead80000001888f842be210af842be2a9210f15c90a7fdffbef4e6c0000000c447c572429e10b79244053d52a027e10b793e4053c3607e223f7bd67fcfe580000001888f8ae4853c582427e2a1013f1549087924404fc014f3168908f8ae4853c216f154908785fd8ff730c0000000c447c572429ea89216f24a809f8027e4b9214f178809f8ae4853c6ebd7bb7b600000006223e2b9214f24a809f9204053c44552421e4ed014f15c90a781ffb4f6f640000000c447c552421e00a79364c53c210f48098af842be6077effc79a00000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,65),(2,35)] 0 45 59 0x15490878aa4843cd3a229e4a1013f15490879a2485bc90a029e608a78aa4843c216f1549087c5f98ff732c0000000c447cd32229e689216f24a809f945404fc932229e2f1013f34c88a79fdd5af76f6c0000000c447c572429e495114f1549087889254453c552421e295114ff3fd69eded80000001888f9a44453cd72429e2a9210f324888a799a2485bc2dbb6fdb6ed80000001890f8aa4843e4ff9efabb600000006223e08a78b4405bc4114f0453cc114ffbf765efed00000001888f8b0484fcd12229e689114f34488a79a2485bc90a029e6f1013f24488a79dc778ff5f6c0000000c447cd0a229e69d211f34288a79c04053cd0a229e6b9214f34288a7fd5fafd5f6c0000000c447cd72429e495013f315490878a44857f6ffdbfbfa600000006223ea89216f0053cd1242de691215f335c90a78aa4843feefcdd9fb600000006223e66b9214f325c90a79c34043cdf2029e6b9214f35c90a799e4453ccf2229ef7bed79b5900000003111f33e88a79c34457ccfa229e608a7800800000000000000c80800100010000000063f2d7f3dfc500000003037f28488a7925404fc972429e2f1013f38488a79ae4853eeffcfbb7b600000006223e2a9210f330453c552421e08a7fdefbfb3f4c0000000c447c582427e701114f35c90a78029e501114f15490879a2485bc4c46edff6ffb600000006223fa77efd5edb00000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,65),(2,35)] 0 59 71 0x572429e2c1213f25c90a78029e2b9016f160909fb1f7bff7d000000000c447cc94a027e224fd014f27c80a79dfbbbe7f400000000c447c582427e4a1013f33160909fed7dbff5f600000000c447d51242de2a9013f325c90a788bc404fc552421fd5de3fdfd800000003111f160909f9264053c92a027e2a9210f15c90a79b9fdbbf7f680000000c447c4c7e37fffffa60000000602de4a5013f154908792e4853c491242de4f9014f15490878aa4843c319dffffde1800000019137fcebb3e7f0c0000000c447c582427e2a9210f15490878aa4843c90a029e509014f27c809f8aa4843cd1242dfd4debd5fdb00000003111f15688a792e4853c92a027e2f1013f168908f8636defbef5900000003223fbb7b7feeed80000001888f925404fc512242be2a9210f15490878ae4853feefdf7a7b600000006223e62a9210f3315c90a78aa4843dcf7dffbeb600000006223e2b9214f252809f9244053d52a027e4fd014f27c80a786c0fc447ff78cff9fdb00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,65),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,65),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed65 : checkOwnerSeed 36 65 = true :=
  Free.cover_seed r36 (by decide) top65

set_option maxHeartbeats 0 in
abbrev top66 : Free.Cover 36 (Cert.seedSt 36 66) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,66),(2,35)] 0 0 46 0x10b78b1484fc216f085bc216f34c809f9224053c9fa029e501114f085bc55a421f2bf17f3d9600000003111f31085bcc216ff7fef7ddea00000001888f8421e4f9114f0843cc210f085bfdffbfa3fa400000006223e10b7842de10b7842de10b793d4453c55a421e6f5114f14a90afb96f7febe500000000c447c216f35690879254053cd02021e10a7842de4f5013f27a80a7842de295215f0857c52a42be19beff7ddb580000000c49bcde2229fefc9fd221200000003111f085bc216f24c80a7842de00b7842de4fd014f16a908ff37c7faef580000000c447d532027e10b793f404fc9ea027e10878af4853fdff9fd3bac00000006223e2bd214f0b5bdbdedcb400000006043e1fbf7efdfb700000000c88bc55a421e10af842de19bfffde7b580000000c89bc55a421fef7dff3e4200000003111f0857c216f085bc922029e10af93d404fc216ff4fafddfab00000001888f842de281010f085bc216f314a90affbbf7eafe580000000c447cc49f2027e610b7842be10b7bbff7bcbd180000000c447c552027e10b78029e10b7842de1b141111f8421e10b7842de6fddb59bd200000003111f15e90a7842de008793d404fc216f162909f8888bfbff77f480000000cc43c5f6bff79a400000006223e2a9011f156908793d4047c9ca023e60ffddbbfd400000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,66),(2,35)] 0 46 60 0x624a1114f3004fc215f085bfdfbbde5eac00000006223e2a9013f085bc90a029e10b7842de49d114f0843c216f34e88a7842dfefcdb59bd200000003111f34c88a78ab4843c922029e4f5013f085bc55a421e113f5bfadf500000000c487f5f6bff79ac00000006223e6bd214f35e90a79254453cd02021e10b793d404fc237fd9ffecb00000001891fdafc7fcff580000000c447cd7a429e2c5213f34888a79a44453c922229e210b7842de666fcfbbed600000003111f0453cd32027e501013f25e90a78421e10af98229feefcfd9f5400000003111f34488a79a24453cd7a429e210a79a24453c215f34488a7842dfefdd4dbf5400000003111f085bcd7a429e685114f085bc97a429e685114f085bc114fd77e9ddeeb00000001888f842de2ad210f340808793f404fc016f31569087fbd7778ff580000000c447c55a421e2ad210f1569087842de6489014f3085bc216f33e88a7e3af5bef6580000000c447ce22229e0087842de10a79c44453ce22229fefcdf5bfd600000003111f38688a79c34453ce1a229e70d114f0857c216f38688a7fbf77ecfd480000000c447c114f0453c92a029e08a78029e608a78229fe3f8fdbfd400000003111f085bc216f28288a79a04043c216f085bc902027e505114f085bce0a229eafed66bbd600000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,66),(2,35)] 0 60 71 0x85bc58a427e10b7842de10b79244053c49fa029e2c5213f085bc57e2ff7b0000000006223e6210b7842df6ffdefbbd000000003111f15690879254857c55a421e62ad210fd7fefe9fe800000001888f842de10b7842de10b7842de4f5013f15690878ab4843d8b7bff7f2800000006223e10b7842de499014f085bc932027e10b793f4053c36aa2221fe2f8ff5feb00000001888faa6404fc216f27e809f93d404fc210f15e90a7faff3fa7f580000000c447c57a429e16b7b7bdbd680000000c087c3f6efdfbf6e0000000191178ab4843c215f085bc444dbdffbbfac00000006621e2ad210ff6beff9fa100000001888f8ab4843c216f085bc922029e10b793d404fc216ff47afddfeb00000001888f9aa4453c57a429e610b78b0405bcc55a421faf6c7fbfd600000003111f09db73ff7f800000000624de2c5213f085bcd2a42be16be77fbbf580000000c087c92a027e10b7842de6a5bcffbed600000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,66),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,66),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed66 : checkOwnerSeed 36 66 = true :=
  Free.cover_seed r36 (by decide) top66

set_option maxHeartbeats 0 in
abbrev top67 : Free.Cover 36 (Cert.seedSt 36 67) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 0 40 0x8b44053c45b262be2e9115f116c98af8021e222e1114f27488af8888bb4057c9d222be22d9315f000102000000000001911a234aa2300000000c09fc5b262be2f5110f116c98af8b94457c5ca22be2d9315f1110057ca32021e2d9315f117a88878b64c57c4116f117288af800000080000000000c82aa7d228100000000604fe22d9315f005bc016f55080a788bc4443c91202be511015f178888788b64453c188de022f16c88a788bc4443c12fff9fffa200000001812fc08000008100000000c813e4e990200000000604fe2d1314f110dbe3fc7f83800000006043e2495015f126e88af89374457c449ea625e2ed110f1176888788b74457c016f16c98afc7e480618700000000c05fc5a2629e2fd116f118098b78254173a0b8c00000003024f16a88af8021e222d5115f1110043c5fa22de22d9012f17288878b64c57c5a202be00000100000000000322920ba426200000001813f8b24453c4444015f17c88b788b84443c44592229e2200b78b24453c1040000420000000064439b012c8400000003027f415c80a7822de2d9315f124480879334457c91202be2d1314f111116c80978b34457c0880804010000000064090610d79000000003027f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 40 46 0x6e9112f37c88a79c04457c115f37c88a78229e701115f28088af9404457c4a22221e4f9114f16c98af8be4043c44e0222be6f9114f4806bfaea00000000180bf89bf4457c4dfa22be6f5114f0443c4110f0057c4110f0443cdea229e1f7efdf8f7600000000c08fc4dfa22be6f5114f000040000000000001921479ee45200000000c09fc4110f384888788893e4457c4df222be6f1114f17280a788bc4453c00024000000000000658f7253531c00000003027f137a88af8ba4c43c16bbbddd6ee00000001811789c14443ce0202be223dddffecfdc00000003114f16c98af89bd4457c440000140000000000065553fd5468800000003027f16c908f8b04853c582429e2d9211f16090a78a64857c5b2423e2d9211f16c908f83dd6fffa5dc00000003024f24e809f9244053c014f10853ca12029e505014f28080a78421e2ed013f0bbdeffee7b800000006047e2b1210f16090a78b04853cd3242be6f1114f16090a784123c080200000000c447c582429e1d6ffaffee400000000c89bc582429e172ff7ffef500000000c09bc2615baadd4600000001890f87d3f6bbfb8400000003226f16090a78ab404fc014f0043c562421e685010f24880a78029e489014f1589087921404fc4e02027e4fd013f27c809f8bc404fc9ea029e2b1210f0857c582429e1b2add56ea300000000c487c5da229e028048424800000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 46 57 0x9a74453cd2a22be695115f1609897883dfbb7efdd800000003023f11116c98af89a54457cd5a225e0002040000000000032e09c90ffe000000001813f91a04443c512021e2e9310f11408887889a44457c44110f0000002020000000019677d58ccc600000000c09fcd4a225e701316f0043c4115f0c57c115f35288979c04c5beafc9befd980000000602fe689115f35e80af9224457c17482022f34488af9c2404bc016f000001000000000001953ffd75cb700000000c09fce2a229e685115f38a88a7889c54453ce2a229e200002000000000000326bfec77ae600000001813f822be1f2bfd5fea700000000c48bc5d2621e18b783ddefdfbddc00000003025f04bc07a03f0000000006045e0087889c04043c43ebf7efdeae00000001891f889a04457d512229e000400000000000003260e5e7d8c000000001813f9a14453cd2a225e289010f34288a78889000000040000000000cb3beedd5eb00000000604fe0f5fbf5cfd700000000c08fce2222be20f7efedfdf500000000c097c44436f6ffb7fc2000000018917f5f7acbbf300000000c05fc115f0457ce02029e20ba410117800400020000000000cbbf9bf0efb80000000604fe63099c22be319110f38488af89404c5bc91202be501114f128880af89bf4043c1efb77ef6ee00000001812f8c64443c4000000008000000006497fa41f90c00000003027f38288af89bf4453ca2a221e685112f0043ca2a221e705115f107bdf7fdbeb80000000604be2705115f18098b79c14457c40000010000000000064974b6e4d0c00000003027f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 57 65 0x22d1014f15a88af8822de08b7822de008782f134043e18b78862de218b78b74053c44116f16480a7800081000000000000c8069be078080000000604fe2d9315f150888792c4457c44572229e24b1115f0e1208093c015f116c98af8021e2d9315f15888af8ac4457c0000804000000000064dd4492599800000003027f16c98af802de24ad115f134c80a7891137bff7f7f600000000c457c455a22be208af8bc4057c5b262be2c5112f045be040000040800000006498b199951000000003027f160889787977efdfbd400000003123f16088978c04c5bc4010f24a80af9244057c44982625e22a9115f10043c582225e208b7800000010000000000caa8512f95100000000604fe6ad114f35688a79a94457cd2a221e6ad114f07bf2ffff5b80000000604be689010f1125688a7883d7abdfbf4c00000003023f35688a7889a94457c4d5a229e13921ffc0400000003017f114888879a84457c010f1125488a789a84457c45b262be6a1115f11000000820000000001935d1ceb06300000000c09fc110f0c43c4110f12408897888c6405bc110f0443c110f8100000102000000019122bffc92400000000c09fc505b262be2489015f138080af889a64457c00808040000000000654f873e4e9c00000003027f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 65 71 0x592427e2b1210f164909f92c4053c96a027e2c1011f164909f9284053c010f258808f89264857c44213f26090a789404053c210f178809f93d4053c36bfbe9fcc00000000191378ac4843c592427e1b7fefff6e000000000c89bc180246110000000006223e22d1114f0c5bc3ae7efdfbe000000001891f88021e491015f0057c314f16888a789424057c010f15c88878822de2d1314f116888a7800020000000000000ca83581b15000000000604fe2c5115f16288af8aa4043c582025e22b5110f12548097889464043c9d2025e22d9315f15a88878b14457c85ba02be28000200100000000032038ae48c0400000001813f86d524049e22ad110f0c5bc57a22be224bd115f11105d278097c443e7f7bfbcec00000001891787cfdfbf7e5c00000003123f156888788b64c57c58a229e00800000000000000324099727c8000000001813f8b44c53c552221e2c1114f15488878b04453c582229e22491015f25c88af9404057c445e202be22a9110f216898a78ae4457c000100000000000006550497d268000000003027f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,67),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,67),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed67 : checkOwnerSeed 36 67 = true :=
  Free.cover_seed r36 (by decide) top67

set_option maxHeartbeats 0 in
abbrev top68 : Free.Cover 36 (Cert.seedSt 36 68) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,68),(2,35)] 0 0 49 0x1ab404fcd42027e2705014f38688a79c34453cdea029e70d114fdfdbf547e400000001888f8b14853c56a421e709114f38488a78b14853ce12229e2509114f89ebfc7fec00000001888f9c14453c932029e10879414453c58a429e16fd9ffbbe600000000c49bf7beffcbb3000000006223e69d215f37a80b78029e1087aa8405bc210f0db308483ce02229fbf76de7d1800000003111f15a90878027e12ffdf7efb600000000c093cdfa027fb777febfd800000003111f15a90878b14853c114f27c88a7929404fc942027e4f9114f27c88a79214053c4a02027e505014f27c809f9be4453cdf2229e2c5214fd633162d6800000001888f879dffffcf1800000003226f16290a798423e66f5114fcbfaff776c00000001888f8b14853cc4f77efedefb000000006223e6689014f28a809faa5485bc58a429e6ed114fdffb8f7de800000001888f8b14853c215f0857c942029e10af89424053c215f16290a7e6e57f3f7400000000c447c56a421e2b5210f16290a792b404fc942027e505014f15a9087e3adffbfb400000000c447c56a421e2c5214f0043c56a421e264fd014f085be3fcff56eb000000006223e499014f24e809f9464053cd3a42be2b5210fdff9ef7fc800000001888f8b14853c53a42be649d013f117e809f8bd404fc9e2029eb3f1feb7c800000003111f34a90b78a8404fc4a0a029e2b5210f16290a7842de3df77efc5000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,68),(2,35)] 0 49 65 0x58a429e2c5214f25080a78ad4843c4a12029e2fd013f16290a7e6e57f3ff400000000c447d52a42de2b5210f15a9087928404fc4013f17a809fcd3dfbaff600000000c447c56a421e2c5214f0043c56a421e264fd014f15a9087c7b9feadf600000000c447c932029e49d013f28c80a79a74857c552229fbf73deffd000000003111f35288a79ad4843c214f35288a79ad4843c94a229fbdb7f4dfd800000003111f35088a7a274857cc942229e22fd013f25088a78ad4843f67a3fd6fb000000006223e69d114f250809f925485bc4a1a029e505014f34e88a7efb9babff200000000c447cd8a429e699114f25280a78ad4843c4932229e0ce0866bc1400000000c083c7f2ff5efb000000006223e499014f26290a799a54453c56a421fbff37efd9800000003111f37680b78029e6a9211f0843d18a429e691114f0453cd22229fbff4fe7d0800000003111f0453c114f34e809f8229e6dd011fdfe97f77ec00000001888f9a24453cd12229e489114f24488a79a24453c56a421e167efdfbf5600000000c48bf7fccbdfab000000006223e4685114f34288a79a24043c56a421e2b5210f36290a79a14453c216f9be9df79ac00000001888f9a5485bcd32029e49d013f0053cd12427e2705014f344909feefca5b7f600000000c447ce2a229e715114f34480a7945404fc912427e10a79c54453ce2a229e715114f34a90b7ef7dc1bfe000000000c447c56a421e16f9dfcffe600000000c487c214f17e809f8229f9ff7f2f7d800000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,68),(2,35)] 0 65 71 0x2cd213f17a80b78029e2d5014f35080b78421e2c5214f0d7ffbbffc8000000006447e695216f5fbb6f3e8000000001888f8ad4843c582023e10ffdf7ffb400000000c093c5fa027f3777feffd000000003111f16290a7992a4847cc56a421f97f5fefed800000003111f16290a7989eafdfdbff600000000c447cc93a42be515013f54a90b78b14853c53a42bfb7f71effd000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,68),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,68),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed68 : checkOwnerSeed 36 68 = true :=
  Free.cover_seed r36 (by decide) top68

set_option maxHeartbeats 0 in
abbrev top69 : Free.Cover 36 (Cert.seedSt 36 69) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,69),(2,35)] 0 0 50 0x1c44453c010f38888a79c0404fcd3242de77fa7f5f79000000003111f352809f8b4484fc4dba02de699216f38688a78b4484feffdb736f2000000006223e2b9210f0453ca12229e489014f15c9087842de15ffcf76fe400000000c49be5fdebbfd2000000006223e2c9214f0843c210f28288a789414453ce0a229e6dedfcff9000000003111f0043c013f168909f9424053c016f28088a78b24853c54242bf7fefad399000000003111f168909f9bf4453c5a2427e009f9294053c010f28880a7940404fcdd2023e4fd114f27a80a7825ffdffbd9000000003026f1797fa87c800000001888f9324853c93a029e26f9114f27c88a79be4453cdf2229f7eefed979000000003111f15c90878bd4453c5a2427e4ad013f3328280a793d4453c5ea229e5daffccf9000000003111f168909f8b4484fca32029e2c9214f0043c5f2027e2f5013f15c9087dffbb70de400000000c447c982023e662b9210fbfb7fefdc800000001888f86c16404de4ad014f25280a78029e2d1213f168909f940404fc5a2427e76eaff1f59000000003111f15c9087925404fcc54242be10b78ae4843effddfbf82000000006223e2d1213f168909f8ae4843c94a027e2a9016f168909f8b4484fcc7bdfbafe2000000006223e2c9214f160808f8b24853c592429e4c9214f168909f8ae4843c9f2029f5f2f5ddf9000000003111f0043cc54242be7feffdff8000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,69),(2,35)] 0 50 65 0x1294053c010f26490a7926485bc013f27a80a78b4484fc216f34c90b7deeb7e79a400000000c447c572421e495013f335090af8ae4843c572421e2b9210fbef77efe0800000001888f8ab4453c55a229e2b9210f25688a79aa405bc95a229e2d1213f31e77eebfc800000001888f9aa4453c952229e4a9114f26490a78b4484fc952229e4f9014f35488a7d7cbd777e400000000c447c582023e600a79424053c94a229e2c9214f168909f9dfcbfb5dc400000000c447c5a2427e0087928404fc942229e4a1114f35088a7df70ff7fe400000000c447cd3a229e2a9013f27a808f8ae4843c215f168909f9a74453c5a2427e69d114fbde7fcfc0800000001888f8b4484fc5a2427e2b9210f156809f929404fc45a2427e2d1213f27d3faffc800000001888f9a54453c5a2427e1346709379ab4847c5a2427e6ad211f8ff5feffc000000001888f8021e709014f37c809f9a44453ceffdbfaf72000000006223e08a79ab4053c114f0453c114f0453c114f35c9087df3bbf3fc000000000c447cd92429e489114f37680b788ae4843c2bfdfafff88000000018907dfb3cf7fe400000000c447c44467bdf3effa000000006621e6109f9c0404fce12c2185b00000000062748e91d21000000003021f168909f9a6485bc016f15c9087993e404fcdf2029e4c9214f16490a7de5bf753e400000000c447c114f0043ce12029e10a78429f7fcfedfe9000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,69),(2,35)] 0 65 71 0x21e009f8b4484fca12029e4fd014f168909f8b24853c54242be7fefadb98000000003111f26490a79274053c45a2427e2d1213f168909f8ae4843e7ddfdb6f2000000006223e2b9210f168909f92b404fccca0a029e2e1211f168909f8ae4843cbb5ff99f2000000006223e2d1213f168909f9464053c5b2029e00878be404fc5ea027e2b9210fb7f76e1fc800000001888f9304047ccc572421f776ffdff9000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,69),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,69),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed69 : checkOwnerSeed 36 69 = true :=
  Free.cover_seed r36 (by decide) top69

set_option maxHeartbeats 0 in
abbrev top70 : Free.Cover 36 (Cert.seedSt 36 70) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,70),(2,35)] 0 0 51 0x715114f35080a78889c54453d61222de6ff9b6bf54000000003111f38888a79a84053c4210f35e90879c44453ce22229e6cd214f7beff8bb2000000001888f9b34853cd9a429e50d114f0047cd52027e50d114f138688a79b95fcffd000000000c447ca12229e10878421e2108782586ac1560000000003021f0843dfcbfd3be8000000006223e2d1014f35e90879414453c014f005bc214f35e90878af4843cd7a421e69d216f7bee2d7f0000000001888f8221e2e1111f16c98af862de501115f044bc9d2225e26e9112f374889789be4453cdf2229e000140000000000003244f71c378000000001813f93f4453c010f248809f89bf4453dff9ef77e8000000006223e2c1011f154809f802de00b7802de6ff4ffb9f4000000003111f37a88a79bd4453c57a421e2cd214f34e90b78941404fcc9ebfd7de8000000006223e610af8029e2d1014f26690a7842beffdc7bf74000000003111f16690a792b404fc014f11005bc59a429e138afc57e0000000000c487def3f77d28000000006223e10b7842de008788924404fc57a421e210b79bbf296df5000000000c447c57a421e2b9013f154809f941404fc372b2221f6eeffdff2000000001888f8b34853c55a027e2bd210f1328280a78af4843cff3fd5be8000000006223e2d5213f24a80a7888bffedeff6000000000c84fc210f16690a78b5484fc5aa427e6ffdbf9f40000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,70),(2,35)] 0 51 67 0xc94a42be00a79284047c99a429eabd210f77ee3dffa000000001888f9284053c93a42de22bd210f16690a7842de1bdf7ffb75000000000c89bdefbbf7e28000000006223e2bd210f15c808f8021e22491013f15e90878927485bcdd794b6fe8000000006223e2b1114f154809f941404fc37efff6fda0000000018907b777feffd000000000c447c59a429e4ad114f15e9087899414053c114f15e90879fa7fab7d000000000c447c952229e495014f25488a78421e2cd214f16690a78b34853cc59a429eff5bf9f40000000003111f35288a79284053c014f135288a7b7e7beffd000000000c447c59a429e10a788af4843ddfbfb7fe8000000006223e69d114f35290af9928404fca1a029e2cd214f27c80a79a74453d9f8ff5be8000000006223e699114f052e4cb9728000000006045e699114f15e90879264453cd32229e699114f085bcd32229edf47fbcd4000000003111f34a88a782efdbfdfbc000000003024f24a88a79ac405bc210f34a88a7847efbf7dd8000000003121f34e90b7847efbf7df0000000003121f7eedbcfa2000000001888f802de691114f35080a78029e226a5215f7f2e5dffa000000001888f8af4843c4457a421e08a78a94857dffb9f7ec8000000006223e6a9013f34e90b79c34053cd9a429e16c2485b00000000031748e91d22000000001810f88ba5908b7999a7485bcd4a42be0b512a29400000000313a4748e90000000001810f8429e6bd210f35290af9af4843c214f0dffdfafea800000000644def7dfd37f4000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,70),(2,35)] 0 67 71 0x552027e0087924404fc459a429e7fcf7bff4000000003111f160808f8aa404fc54a42be2f5016f16690a79afd3feefd000000000c447c57a421e2bd210f16690a7927485bc4a0a027e64f5febff4000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,70),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,70),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed70 : checkOwnerSeed 36 70 = true :=
  Free.cover_seed r36 (by decide) top70


end A325480Modular

end

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1.H4 := by
  intro i hi hlo
  interval_cases i
  · exact A325480Modular.seed61
  · exact A325480Modular.seed62
  · exact A325480Modular.seed63
  · exact A325480Modular.seed64
  · exact A325480Modular.seed65
  · exact A325480Modular.seed66
  · exact A325480Modular.seed67
  · exact A325480Modular.seed68
  · exact A325480Modular.seed69
  · exact A325480Modular.seed70
