import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R1

-- Step oeis-a325480.R1.H3.R2.H3.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a325480.R1.H3.R2.H3.R1.H1.R1
-- Credit: @edjez
-- H3 := ∀ i < 20, 15 ≤ i → A325480Modular.checkOwnerSeed 36 i = true
-- The certificate checkers and their soundness proofs (namespaces Cert, Fast, Free, Cheap) are copied
-- from @adammcarter: Cert from the merged proofs/oeis-a325480.R1.H3.R2.H1.lean (PR 225442), and
-- Fast, Free and Cheap from PR 227235 (proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean).
-- The seed certificates are copied from the merged sibling proofs
-- proofs/oeis-a325480.R1.H3.R2.H3.R1.H1.R2.H1.lean (seed 10) and
-- proofs/oeis-a325480.R1.H3.R2.H3.R1.H1.R2.H2.lean / .R2.H3.lean (seeds 11 to 24).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225442
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235
-- The certificates below cover width-36 seeds 15 to 19 (fail-first prime order, class kills).

open private A325480Modular.divisorChoices from OMAReductions.R_oeis_a325480_R1_H3_R2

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

def fcompat (T r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (T2,r2) :: rest => (fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2) && fcompat T r rest

def fcr (c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => false
  | known, (f,m,di,T,tb) :: rest =>
    (fun r => bif Nat.blt r T && fcompat T r known then fcr c ((T,r) :: known) rest else true)
      (frank c f m di T tb)

def fallK (g : ℕ → Bool) (q : ℕ) : ℕ → ℕ → Bool
  | 0, acc => g acc
  | e+1, acc => g acc && fallK g q e (Nat.mul acc q)

def fall (f : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => f acc
  | (q,e) :: rest, acc => fallK (fun a => fall f rest a) q e acc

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

def fvalid (N j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (_,i) :: r => !(Nat.beq j i) && Nat.blt (fdist j i) N && fvalid N j r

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

theorem fallK_eq (g : ℕ → Bool) (q : ℕ) : ∀ (e acc : ℕ),
    fallK g q e acc = (List.range (e+1)).all fun k => g (acc * q^k)
  | 0, acc => by simp [fallK]
  | e+1, acc => by
    rw [fallK, fallK_eq g q e, List.range_succ_eq_map (n := e+1), List.all_cons, List.all_map]
    simp [Function.comp_def, pow_succ', mul_assoc]

theorem dc_nil : A325480Modular.divisorChoices [] = [1] := rfl

theorem dc_cons (p e : ℕ) (rest : List (ℕ × ℕ)) : A325480Modular.divisorChoices ((p,e) :: rest) =
    (List.range (e+1)).flatMap fun k => (A325480Modular.divisorChoices rest).map fun d => p^k*d := by
  rw [A325480Modular.divisorChoices]

theorem fall_eq (f : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
    fall f l acc = (A325480Modular.divisorChoices l).all fun d => f (acc * d)
  | [], acc => by simp [fall, dc_nil]
  | (q,e) :: rest, acc => by
    rw [fall, fallK_eq, dc_cons, List.all_flatMap]
    congr 1; funext k
    rw [fall_eq f rest, List.all_map]
    simp [Function.comp_def, mul_assoc]

theorem fcompat_eq (T r : ℕ) : ∀ known : List (ℕ × ℕ), fcompat T r known = compatibleWith (T,r) known
  | [] => rfl
  | (T2,r2) :: rest => by
    rw [fcompat, fcompat_eq T r rest]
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
  | [], known => by simp [fcr, checkedRanks]
  | t :: rest, known => by
    show fcr c known ((PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,
      PreparedTest.period t,PreparedTest.table t) :: rest.map tup) = _
    rw [fcr, checkedRanks]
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
    rw [fvalid, fvalid_eq N j r]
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

def fbits : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, j, m => bif fbit m j then j :: fbits n (Nat.succ j) m else fbits n (Nat.succ j) m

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

/-- Read n class checks: digit k (pivot index), then an 80-bit mask of offsets. Returns the union mask. -/
def hcls (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, acc, c => some (acc, c)
  | n+1, acc, c =>
    match st[Nat.mod c 16]? with
    | none => none
    | some pv =>
      (fun m => bif fclass N st rest pv C (fbits 80 0 m) then
          hcls N st rest C n (Nat.lor acc m) (Nat.div (Nat.div c 16) 1208925819614629174706176)
        else none) (Nat.mod (Nat.div c 16) 1208925819614629174706176)

/-- Children of st by prime p, offsets j..j+n-1, skipping offsets in mask. -/
def hkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) (mask : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st && !(fbit mask j) then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => hkids N p f st mask n (Nat.succ j) c'
    else hkids N p f st mask n (Nat.succ j) c

/-- One node. Digit 0, m: place prime m, every child below. Digit 15, m, n, n classes: place prime m,
class-covered children skipped. Digit k+1: dead by pivot st[k]. -/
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
  | 0, j => by simp [fbits]; omega
  | n+1, j => by
    rw [fbits]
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
      cases hf : fclass N st rest pv C (fbits 80 0 (Nat.mod (Nat.div c 16) 1208925819614629174706176)) with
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
              have hx : Nat.mod (Nat.div c 16) 1208925819614629174706176 < 2^j :=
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
    rw [hkids] at h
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
theorem s15c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 0 14 0x4521111500000000f977ebbf5d80311f500000001fef7fffe5fe0314f000000003870e1c3070e300000001f7e5dfbf5efd222f00000001d4327a864f50200000001ebf4fd7f1faf124f3352113300000001b7f7df6f5fbe010f100000001fff6fffd5fff213f3333200000001daf4bded5a5e112f4441500000000fb77ffee6f80314f500000000feb7ffff6fe0210f3100000000fff6fbff6fff213f32200000000fef7ffdf6ffb014f200000000ffb7ffef6fff210f100000000cfc779f96f3f0000000007f756fed2dfd124f1000000003ff3ffff6bff214f34000000000013ffff6ffd214f3000000009af7b9cd6bdc112f331111110000000046851a3460d02000000003850e1c3070c322f1000000007ff4ffff77ff213f32000000007ff7efff75ff014f22000000003ff7f7ff76ff014f32000000007ff3ffbf77ff214f31120000000054327a8647502000000007ae7bf5d67eb124f3414000000000df7efff76fb211f3333000000005ed5a5af62d2112f334000000003ff37fff7bff214f000000000a952a54295210000000037e79fbf7afd222f3340000000003f3ffff7bbf214f33000000001ef73def7b9e112f1000000001ef6ffff7de0213f000000001ff6ffff7dff213f3322000000001df7ffbf7df7014f33333000000001ef6bdaf795e112f333000000000162c48b162c20000000006a55ab56ad50000000000af5ead72e5e332f3333000000000ef7bcef7ade112f241140000000001e7dfbf7e80212f33320000000003f3ffdf7fbf214f3221220000000003e7dfbe7ebd212f3330000000000f7bdce7b9e112f30000000001b7ffff7fdf110f0000000000f3bdcf7bce2000000000073def73def022f000000000071def639ef10000000000b56f7b5ea7022f0000000000e72def73c620000000000735af73ded122f000000000071def53cef00000000000f79d2f7bce322f212240000000000f7bdef7bce012f222112000000000073def73def012f22111120000000000b5ef7b5ee7012f11000000000033d6d71deb00000000000f7bde77bce222f222220000000000b77efd7be7013f220000000000f7effe7feb211f4140000000000f7bffe67ef315f440000000000f7efff7deb211f1111144000000000077bdcf7bc6212f4000000000033ffff7feb215f44114000000000007bdef7bce212f0000000000f15c246de2117f4000000000053ffff7ff4214f3000000000027f53f29f5300000000005746fa77d3221f3322000000000077effb7ff3211f2000000000076ffff6ff7213f3311000000000037d2fb69713000000000036f99f7cc3223f3000000000057b5eb6bd2112f222 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 14 22 0x511500000002fdf7ef9f0000311f331300000007fcf7ff9e7fe0314f300000007ffd3ffdf7ffc214f2213300000007fe76ffcf7ff9114f3200000007fff3efdf7fff214f2223300000007fe77f7cf7ff9114f3200000007fff3ffcf7fff214f300000000fff3ffdf6fff214f33333300000003ded6a5cf6b52112f445100000007bdf7efef7800211f33322200000006fff7dfee7bff314f200000007fff3fbef7fff214f3200000007fff3feef7fff214f200000007fff3ffcf7fff214f33330000000000f5ffef7f6f111f443000000000017fdef7ef5113f3000000019ef798cf7bcc112f3115000000077f77ffe67000314f45100000007f9f7eff77f80211f1500000007fef3fff67fe0314f100000007fff2fff77fff214f3000000077bf776f76efd300000003fff7a7f77f4f020f300000003acf775976eb3000000007db77fb267f6d324f3511300000005fff7bff477ff314f330000000007f3fff77f7f214f333000000035af6b5a57b5a112f345100000005fef6fffb7fe0213f32200000007bff7f7fb7eff014f33322200000003def7b5eb7bda112f45000000077ff7fffc7000315f3551113300000003def7bded7bc0212f00000003def7bdad7bde2000000077bd6f7bd6f7b022f5512122300000003def7bded7bde212f000000077bc6f7b5677b100000003def7bde57bde222f00000007bd677bdc37bd000000003def7bdec7bde222f1000000000f32dea51d6f0000000001ef7bded79de222f30000000000f7bffd7fef111f000000033ef7ffa47def117f331100000007fee7fffc7fe0314f000000055a956ad42b54300000003f7c7dfbe7efc222f333000000005ab56ad42b56300000000f7e7dfbe6efd222f33200000003ded7bdee6bde112f41000000036ad356da36c0100000002bef5f7af3d60321f100000003fff37fff3fff214f351400000003abd7757b2eaf000000003edf4f5bf1fb7124f255112400000000fdf7f9fb3ff3010f333331330000000003e7dfbf3ebd212f3333000000000017efff3ff9211f300000003def731ef3b98112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 22 30 0x2243300000007ff73dfff7ff0214f2100000007bfe7dfff6ffe113f300000007fff35fff7fff214f333200000005fff6dfef7fff213f3400000006d3f7da777b4f100000006bdf7d7b67af7324f300000003fff3dfff3fff214f31000000001cf38e79473c1000000005fe44ff637fb223f333300000003ce671de7339e112f43000000077df7efff7000211f343300000007fdb7efff7ff8111f3400000007fdf5efff7ffb111f33000000075ff6ebff7c00013f232200000006fff6efbf7dff010f323300000007cff66f9f6cff310f2300000007dff7afff77ff113f000000073fb1edcf6e7f000000007fcf7e5ff3ff9121f3512200000007d7f7ebbf75ff113f33300000005fff6effd7fff213f3400000001fdf7efff5ffb111f3331111111140000000002f5ebd72f5e112f33000000035ab4adad5a5e112f31000000077ff3f7ff7000214f33300000007ebf7f7ff7b80113f300000007fef7f7ff3fe0111f5100000007efd7f7ff7bfc113f2513400000007bef6f7df7efb114f33200000007fff3f7bf7fff214f33200000007eff7f7fd7bff113f5100000000eff7f7ff6bff113f3333000000035ad6b5ad6b5e112f421300000007bff5fbef7800011f2223300000007f6f7fbff7de0114f5300000007f777fbff7df0114f234000000018ee7b8c77bdc300000007bde553de76a8022f00000005eb73daf53def000000007bde37bde77bd122f00000007bde57bde77bd100000006f7b5eb7b5ef7022f2221224400000003def7b9ef7bde012f00000007bde76bde77bd100000006f7b5eb7b5ef7022f000000077bd2f3bd6d7b000000007bde773de77bd122f100000004f7b5ea7b5ef7000000007bde77b5e77bd122f0000000739c6739c6739100000003def7b9cf7bde322f00000007bde77bce77bd100000003def7b9ef7bde022f00000006b5a56b5856b51000000077bd6f3bd6f7b022f3300000003dcf799ee3bce300000003bde77bde37bd122f41000000005ab6a9ed535630000000035277b9a17bd022f000000000f13cae70de70000000001de77bde75bd122f0000000007b5a37b5ed30000000000de77bde76bd122f0000000003d6f21d6f7b00000000006f7b9ef7b5e222f33311340000000001e77bde77bd112f40000000000d5b1e36ac830000000000e77bde77ad122f000000000006739c67391000000000037b9ef7bda222f000000000017b9ef7bdc20000000000077bde77bd122f000000050a61a14d3429015f443300000007faf7fdff7ee0113f321400000007fdf7e9ff7ffb211f3333300000003def7b9ef7bdc112f33331300000007f1f7febe7f80314f3100000007fcf7eeff7fe0211f333200000007fdf7feef7f7f113f3200000007e5f7fcbc7f97300000006b7f7d6fd7adf124f33000000003fd7feff73ff111f3300000003daf7bced7bde112f4432300000007fef6ff7f7fbf113f33300000007eff7fd7f7fbf014f33330000000007e7ff7f7b7f111f3300000003def6bd6f7b5e112f443531500000003edf77fbf6e00114f33300000007ff73ffbf7fdf113f2300000007ff77bfbf7fdf113f35212300000006ffb7fd9f6dff111f33300000007ff77ffb77fdf113f3333000000038ef3bd8779de112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 30 38 0x300000003ffd7feff0000111f455155000000057bd7efdf3000313f30000000773d667bd6f00100000003d6d7bdef7b00322f000000019cd79cce7bc03000000067ac6f73d6760122f000000077bd2b7bd6f58100000005ef53def73dec022f00000006f7956f7b5eb4000000003dec5bdef73dc222f22000000075bd677ad6f78100000003dec73def73dc222f2200000005eb51def53cec000000003ce979de75bdc222f2000000077bd6f5bd6b78100000003ded7bdef7bdc022f000000067bc6f63d6778100000005ef53def73dec022f220000000771d6f7386f78100000006f795ef7b5ef4022f000000029e57b90f3bdc2000000077bd6f7bd6f78022f1000000077ad6f7ad6f78100000003de57bdef3bdc022f1000000077bd6f7b56b78100000003ded7bde77bdc322f2200000003d6d7b5e97bd83000000077bd6e7bd6f70022f2000000077bd4f3bc6e78100000007bd877bde57bc022f000000007bd6f7bd6f78000000000ded7bdef6bdc322f000000001cd79cce79cc3000000001bc6f73d6578122f0000000000d7b96f7bcc2000000000053def73dec022f14000000000043bdef71d43000000000056b7bd6f50122f4000000000013ffff7ff8215f0000000236d15c246de0117f444300000007d9e3edf176c03000000077d47bfa75fc0123f31100000007ff63fffe7ff0314f333200000005ffe6feff7ffe213f3100000007ffe3fffe7ffe214f1100000003ffe3fffe3ffe314f3300000001dc67bcee3bde112f24333000000077df3ffdf7ec0111f3100000006abe355fd2afe1000000057ce2be7d5f3e223f3333100000005fff2fffe7fff213f14000000002bf355fd22fe1000000007cf2be7d573e223f31000000001ff2ffff7dff213f344000000000003efff7ffa211f00000003dce3bdee71de112f443500000007fbf5fffb7f80313f3500000003fef5fffe7fe0113f300000007ffb1ffff7ff8214f3200000007fff1f7ff7fff214f333311112400000006feb5f5bf2dfd011f3310000000566b4b35959ad300000000dfe46ff437fb223f3111120000000139c59ce64e73100000001afd4d7eb4bf5223f3333000000035ab5b5ad5bda112f3233352000000057cf2be7d5f3e0000000053fb69fdf4fef123f3200000007fff2ff7f7fff214f333300000002def6bd6f7bde112f24243300000006fef77fff3fe0113f21400000007fdf56fff7ffb211f33000000053ff77a7f7ff4000000007f4f77f696fff320f31100000006e3e25c7d5b8f000000003ff767fec4ffd324f333300000002daf53d6d7ade112f4433000000076ff7bfff5e00114f00000003dec7bdef6bde100000007bde73bde77bc022f13344000000037bd4b1bd6e58000000003def3b5ef79de222f200000003de67bdeb33de100000006f7b5af7b5ed7022f300000000f535aa7a1af5000000001def3bdef59de222f34114440000000000e7bdef73de012f00000005afe7a7fb5fdf117f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 38 49 0x500000006eff7ffbf6000311f211500000006ffd7fffb6000314f111200000006fff7ffbf6000011f500000006fff7ffb76000311f00000006fff7fffb6000314f500000006fff7ffbe6000311f5515500000000def7bdef4000312f00000006e992fd324000215f444334440000000356f7bdeb7000112f33343433000000039ef5b9ef7800112f44500000007def7fffb7c00313f34443000000039ef7bdcf7800112f444344100000007eff3fbff7e00214f34443000000018ef7b8cf7a00112f3311500000007f4f7ffbe7f00314f2100000007f5e7efff7f00211f3100000007f7f3fdff7f00214f5515500000004409122440900000000005b376edcb3700322f10000000077f6ffff7700213f300000003d6e7bdef7300112f435100000007f8f7efff7f80211f200000005fbf6ffff7f80213f3333300000003daf6bdef7b00112f34335200000007edf7fdff7f80014f31000000003df6ffff7bc0213f00000003dcf7bdef7bc0112f3551150000000376e7dfbf7000212f4100000007feb3ffff7fe0214f200000007fef3bfff7fe0214f200000007fef3fdff7fe0214f1200000007fef7ff9e7fe0314f3100000001fef3ffff5fe0214f33000000035eb7bdaf5bc0112f431000000077d77efff7000211f333200000007ff73fdff7ff0214f200000007ff37ffbf7ff0210f333000000035e77bdaf7bd0112f33130000000777b7fefe7000314f3100000007f7b3ffff7f00214f5112400000006feb7fdbf6de0311f3200000007fdb7efff7ff8211f32200000007fdb7ffbf7ff0014f35100000005ffb6fffb7ff8213f3330000000356b7adab7bd0112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 49 71 0x35100000002f7f7ffbf0000311f42100000003fdd7efff0000211f2512000000037df3efdf0000011f444345100000002fff7ffbb0000311f00000003d6d38deb0000112f33100000005f7f3ffff4000214f434552500000005fee7f77f0000011f333100000005fff3fffb4000214f4400000001d467bdea0000112f = true := by
  decide +kernel

theorem seed15 : checkOwnerSeed 36 15 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s15c1).app ((Cheap.HC.of s15c2).app ((Cheap.HC.of s15c3).app ((Cheap.HC.of s15c4).app ((Cheap.HC.of s15c5).app (Cheap.HC.of s15c6))))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,15),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s16c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 0 19 0x1141420000000ffbc7ff78ffef015f141111000000094a529424294a10000000ef7b5ef78def7023f100000006318463184631100000003def7bdec7bde023f2220000000fb9e3f73c7ee7015f41140000000738c6739c6720200000002d6b5ad6a5ac0323f00000006b5a56b5a56b0200000003deb7bdee7bd8123f21122300000007fef7f7fe3ffd012f11000000025294a5084a52100000007bde77bde77bd023f000000056b52d6b42d6b000000003def7bde67bde123f0000000139c6739c4739200000001def7bdee5bde323f112222000000068eb2d1d65a3a015f42114300000003fef4ffde9ffb015f4423511400000001fbf5ff7e9fef014f2300000000d6b5ad2a5ad63000000016b52d6b48d6b022f1333200000000bf65fb2ed97e012f1111100000000def7bde66bde3000000007bd6f7b4ef7b123f000000006b52d6b0ad6b100000000d6b5ad6a4ad63000000007394e738ce73033f2200000000ff177fe2effc015f000000005ef7bdee70003000000001de77bdef400123f000000005ff7fffef7ff116f000000003ff7fffefbff115f000000001ce339ce719c2000000000f73def6bdef022f10000000006318c4218c61000000001de77bdef5bd022f000000000394e738cc730000000000ef7bdee78de322f0000000009714b8a5c521000000001f83fc1ee0ff022f0000000003d79ffcfee42000000000fd2fed6f6bc022f122424000000000be7df7efaf7012f000000000f53ced6ace70000000000ef7bdee78de323f34000000000037f7fefedb211f000000000fd7bf7efcfb114f000000000421084210000000000000356f7bcef70122f000000000777fffeff7f110f000000000394e738ce3000000000001c77bdef7bc123f0000000002b5ad6a5a9600000000001e76bdef7bd223f0000000001e773def7bd10000000003d6f7bcef3b023f1110000000001e77bdef6bd10000000003b5ef7adeb7023f0000000003d7e5fafcbf015f3440000000001b777feffdf211f320000000001f7fedeffdf114f3440000000001b7f7feff9f211f30000000001e77bdef79d113f0000000000f7fffeffef115f3000000000077dffefff7112f22000000000007fffefffe115f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s16c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 19 33 0x22240000000e7394e728ce7310000000bdef6bdee7bde023f00000000d6b4ad6a5ad60000000017bd6f7bccf7b123f4300000003ff767feecffd015f222333133400000007bde77bdef780112f0000000ce7314e729ce0000000007bda77bdef7b8122f00000007bde37bdef7bd20000000def735ef6bdef022f0000000d6b5256b4ad6b000000007bda75bded7bd222f0000000a5693152a49ce300000007bde773def7bd122f10000000d6b5256b4ad6b000000007bde77b9ef7bd122f00000007bde77bdaf7bd20000000ef7b56f7adef7022f00000002de51256e28d2300000003bde77bdeb7bd222f333311144400000000b5e77bdae7bd212f3311444000000003de77bdef3bd212f440000000001f75ffeffd7211f440000000000f75ffeffe7211f0000000dadb353baabcf111f0000000529421294a52910000000bdef7bdee7bde023f2221100000001294252948529100000000f7b5cf7adef7023f1200000002fff65ffecbff015f2300000007fff7effeffdf010f42211113330000000ebbe7d77cfaef015f423323200000007ff37f9fecffe012f0000000529425094a52910000000bdef7bdee7bde023f5500000009ffd7fefec000112f2220000000ffff7defeffff214f22230000000def73def6bdef013f441210000000529424214a52920000000ad6b5ad6a5ad6023f11133340000000007d7bf7efd7b114f2000000075bf6eb7edd6f015f25130000000efbf7dfbefd80012f551340000000efbd7dfbefdf4112f22320000000ffdf7ffbcfff7114f1220000000631846318c63110000000b5ad6b5ac6b5a023f444241142220000000aeef75ddeebbb015f4440000000f7bd6f7acef7800000000bded7bdee7bdc123f1112220000000edf57dbeafb7d015f5100000007bff7fef60000311f5511500000007afd7bf76f800213f330000000f45f22fd07e8b000000009fac75676b3f5222f522230000000f7ef5fbf6efdf013f0000000ccd666b12599a1000000077fb3fdd6eeff022f33340000000001f7bff6febf111f300000007bde77bd6f7bd113f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s16c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 33 46 0x40000000711c6739ce40020000000bd6f7bdee7800123f000000018c2318c6300010000000ed7b5ef7adc00023f0000000695a56b5ad40020000000bdee7bdee7800123f110000000bdef7bcee780010000000dcf73def6bc00023f0000000cc731ce729c0000000000bdef7bde67800323f10000000f97a7f2f4fc00015f200000001e1d63c3ac60020000000f6eb7edd6fc00025f00000003d6f7bdee0000300000007b5e77bde0000223f44100000007b1e77bdef70020000000f73d6f7bcef00023f0000000bd4f7bdee7b00300000007b5e77bdef700023f111111111000000007394e738ce00000000001b5e77bded700223f10000000056f7bdee730030000000035e77bdef700223f00000001e1d63c3ac700215f44100000004a1214a52948000000000f7b56f7bcef00123f11110000000f7bd6f7acef0010000000bdaf7bdee7b80023f4000000003bd6f7bceb001000000001af7bdee7b80323f00000006eb76dd6edb80015f400000009cc739ce639c0000000007bd677bdef780123f0000000bdcb7bdee7bc030000000ef5b5ef7adec0023f10000000b58d6b5ac6b40000000007bde77b9ef780123f100000004a5214a52948010000000bdcf7bde67bc0323f10000000efd37dfa6fbc0015f44420000000bde77bdee7bc010000000dee73def6bde0023f000000039cc739ce738010000000e7294e738ce60023f11220000000ffcf7effe7fe0012f111111144111410000000004e77bdef720213f000000061a52c34a58602000000065c14cb829960025f0000000d6b52d6b48000100000005bd677bdec000223f20000000485214a52940010000000bde77bdee7800323f000000094a5094a42940100000007bd657bdef7b0223f0000000def739ef6bde010000000bde77bdee7bd0023f21220000000dff779feef7f0115f0000000def73daf6bde0100000007bd677bdef7b0023f00000006b5256b5ad6b000000000def73de76bde0123f0000000b5a56b5ac6b50000000007bd677bcef7b0223f00000007bd677bd6f7b020000000def73def6bde0123f000000002f73def6b9e01000000003d677bdef3b0223f30000000cdf759b66fbe0016f244200000005ad225ad6b5a820000000ef7b4ef7adef0123f0000000ef7b5af7adef010000000bdeb7bdee7bd8023f1121000000000c2318c6318800000000077b5ef7ad6f0123f33000000055fb6abf6d578015f251111121340000000def43def6b400013f131000000018c431846318c20000000eb795ef5adef4023f2200000007efd7bf7efdf8114f2130000000fbfe7fefed800011f3223120000000dffe7ff5efbfe112f32300000007bde77bdef7bc113f00000007bce37bdef7a020000000dee73def6bde0123f3000000039ce339ce739c00000000def73dcf6bdef123f000000003de37bdef7bd2000000006f73def6b5ef123f330000000ffef3bdfef7dd016f2220000000c631046308c63100000007bde57bdef7bd222f120000000ce731ce729ce7000000007bde57bdaf7bd222f3330000000e29714b8a5c521000000098bc45e62f317022f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s16c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 46 71 0x1500000005ffe7ff7e0000012f51500000007f777bffc0000012f2111125100000007f7f7bffc0000012f00000005f7a5bef40000215f211200000003ffd6fffa8000215f11120000000ddf77fbeec000215f44114400000006b5a56b52c00010000000adef7bde66000323f0000000ef9b7df36e000015f155110000000f37e5ffeef000012f000000071e52f3ca500020000000b71756e2ea000025f11111110000000ba5a57cb4a80020000000bbac57758a800025f = true := by
  decide +kernel

theorem seed16 : checkOwnerSeed 36 16 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s16c1).app ((Cheap.HC.of s16c2).app ((Cheap.HC.of s16c3).app (Cheap.HC.of s16c4))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,16),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s17c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 0 16 0x100000007bde77bdc7780000000003dcf7bded7bc0123f1000000025214a5294a50200000005ad635ad435a0023f100000007bde77bdc77bc000000003dee7bded7bde123f100000006b5a56b5856b5000000003def5bded7bde123f00000003def73ded7bde100000007bde77bdc77bd023f100000006b5a56b5856b5000000003def7bdcd7bde123f1553551111111242222000000025294a5214a521000000014a5294a5294a023f100000000def7bded6bde1000000007bd6f7bd6f7b023f233000000000037fefd5ffb011f2200000003fc217f852ff0015f000000034ad6b5ad2a00300000001ef73def5bc00123f00000000e331ce719c801000000037bd6f7bdaf00023f000000035ad6b5ad2b40000000001ee73def5bde0123f111211522000000037ff3ffddbeff012f00000000e731ce619ce7100000003def7bded3bde023f11233200000003ea51fd493fa9015f22222400000001dfb77efddbf7014f000000019ce739cc539c000000000f7b5ef59def7123f000000011855ba18c2ed100000000fbe37ed5df5b026f3100000000fbf77ffdef80114f221400000000ff76effdefbf211f314440000000007f3ff7def7d111f3000000007bd6f7bdef7b013f000000001de77bdcf4001000000005ef7bded7000022f000000004e739ce530000000000002de77bdcf600122f4251111440000000014a5294852940000000005ac6b5ad635a222f000000007394e739c6730000000003de67bdcf7bd122f22211144000000003de77bdcf7bd112f0000000025210a5094a51000000005ef7bded73de022f12000000007ff7bfbdf7ff114f000000003de77bd4f7bd1000000006f73def5b5ef022f1333320000000040820410208100000000007643b21d10e122f000000000e739ce539ce0000000003bd6f7bdeb7b123f13241000000001bf67fedfdff111f3000000000bd7af1cbd7a10000000017e7dfbd7cfd023f34410000000003f77fedfd7f111f3000000001294a529485210000000009425294a529023f0000000005a56b58d60010000000003d6f7bdee00223f2000000000ad4b5ad6a5a20000000007b5ef79def7123f000000000bd6e7bdee7b20000000007b5ef79def7123f22000000000fd7fefdf6ff012f130000000000b5ef79dee71000000000073def5bcef023f0000000007d5eefdbeaf016f340000000007c7fffdff7c214f414000000000776effdff3f211f33130000000003d6f7bdef7b113f220000000003f7bffdffaf112f111440000000000f7bded7bc0112f4414114000000000156b7bdef50212f0000000001d4f7bdef5b20000000000f5bded7bde122f1000000000037ad8d1bde10000000001d6c7bdef4b222f0000000000f7bded6bde10000000001d6f7bdef5b022f11000000000037bd8d1b9e10000000001d6f7bdeb1b222f10000000000253da952963000000000056e7bdef53222f000000000037bded7bda1000000000016f7bdef5b022f3000000000075effdef92111f221100000000002788cd51c03000000000016f7b5ed7b122f3000000000037effdf9bb111f2000000000007fffdfffd115f2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s17c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 16 31 0x222222333000000118c6318c4318c00000000a5294a5294a52123f2222222230000001def73def5bdef013f20000000318c6218c631820000001ef7a5ef79def6123f20000001f7fe7effdfdff015f551150000000f7bd6f7bc0000013f4400000019ce7394e5380000000000f5bd6f7bdec00123f00000018c6318461180000000000f73d6f7bdef00123f111111100000003def7b5ed7bde0000000077bd6f7bd6f7b123f1123341340000000003d6f7bdef7b113f330000000e93f1d27d3a4f015f51550000000dfbf7ebdc0000313f2244000000000007fbfd7fee111f0000000fff77fbfddffe012f4200000000def7bded6bde1000000007bd6f5bdef7b022f00000017ffb7fdfdefff012f2222222230000001def73def5bdef013f4511500000017efd7bf7c0000114f0000000f73d6f73def0020000001ef7b5ef79de00123f0000001ef6b5ef79dee010000001bdef7bd6d7bc0023f0000001ef7b4ef79def710000000f7bd6f73def7b023f0000001ef7b5ee79def710000001def73de75bdef023f0000000d6b52d635ad6b20000001ef7b5ef39def7123f00000002f7b5ef799ef7100000001ef73de75bdef023f000000004a529425214a30000000077b5ef79d6f7123f340000000003f7bf7dffaf212f4000000000077ff7dffe7115f00000007f6f6fe3db7b7016f2322222220000000f7bd6f7bdef7b013f510000001f3ff3ffddf800112f11100000017bde773dcf7bd10000000f7bd6f79def7b023f1122220000001facf7f59dfeb3015f40000001ad6b4ad695ad610000000f7bd6f7adef7b223f0000000421004200842100000001bdef73ded7bde123f2320000001dfff67fedffb3016f550000000ff7f7bff40000211f100000013def6bde500003000000077bd6f7b50000222f51150000001af7f7bfb58000311f10000000f6bd6d7b5ee0020000001def73def5bc00022f5500000014e653ca75290010000000b73d6f5b5ef00222f00000015ad635ad4b58000000000b79d6f5b5ef40222f40000000b4a75b5a53ad0300000014aa525a552d201000000037b54f1b5ee70232f5200000016b5a56b50d6b000000000e7b96f735ef78222f11220000000f7ad6f5b56f7b20000001bdef7bde57bde022f00000015ad635ad4b5ad00000000f7bd6e6b5ef73222f00000011c4f728607b9430000000f7bd6f735ef7b222f0000000d7bd6f6a5ef7b20000001bdef7bde57bde022f120000001ce731ce719ce700000000f7bd2f7b1ed7b222f0000000f7bd6d7b4ef6b200000007bde77bd4f7bd022f5000000036bd6f7b5af7b200000001ef73def5bdef022f0000000016b5ad615ad60000000003bd6f7b5eb7b222f1000000001ea788c551c43000000001bd6f7a5ed7b222f000000000bd2f7b5ec7b20000000007b5ef71def7022f33130000000003f2ffd5febf011f300000003e537e860b8bd111f4150000001bffd7fef98000012f4150000001fbff5ffe9f800012f000000094a1294a1294830000001ef7b5ef79def0023f21000000094a5214a1294a30000001ef7b56f79def7123f11000000094a5294a1294a00000001ef7b5ef71def7123f1123200000009bf9537f1a6fe015f415550000000dfbf7efdc8000314f51311113000000018c6318c43000000000006a5a56b58d600123f10000000a529425284a52300000007bde77bdcf7bd123f110000000739c67398e73910000000ef7b5ef78def7023f1000000004a5294a4214a3000000003de77bdcf7bd023f300000009efd73df8e7bf015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s17c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 31 39 0x20000000f9f367cf9f00000000001db997cfddb800324f30000001ef7b5eb79def0100000017bda77bdcf7b8023f3000000031886310c631830000001ef7b5ef79def0123f330000000fb7b7f97dbdf8016f200000016b5856b58d60000000001bd6d7bded7b00323f15140000001effd7fbfd7fec011f113411440000000001846318c63010000000002d6b5ad6b58023f410000000001d77ff9ffdc012f0000001fd7c7faf9ff5c015f2150000001fbfe5ffedf800012f2111000000001de77bdcf5bc1000000000f63def5bdee023f10000000001635ad4b58c10000000000e7bded7bde023f0000001f37e7e6fdfcde015f20000000e7390e731ce7320000001def73def5bdef123f0000000000b1ad695ad60000000000173def5bdcf123f0000001ca7a245e53d1210000001afc53ffd5e2df026f2222110000001294a52148529410000000f7bd4f7bdef7b023f11000000094a509425294a20000001ef7b5ef79def7123f000000094a5094a1294a20000001ef7b5ef79def7023f133330000000f8bd5f179be2f015f22331314240000000f7bd6f7bdef7b113f0000001294a42948529400000000f7bd6f5bdef7b123f3333314440000000f7bd6f73def7b213f0000000006308c6118c60000000000bd6f7bdee7b123f20000000fffd6f57dfef7016f5300000017fbf77fed0000111f222220000000c621046318c60200000018c6310c6118c030000000b5ad635ad6b40033f110000001ce7314e719ce7000000017bde75bdcf7bd123f00000017bde773dcf7bd10000000f7bd677bdef7b023f1133511112220000000c631046118c6320000000318c6318c631810000000529425294a529033f11111110000000001f77ff9ffdf012f300000012a6f254dd4a9b015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s17c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 39 47 0x4150000001bbfd7fefd8000012f150000001faff5ffedf800112f100000017bdc77bdcf00010000000f3bd6f7bde800023f1111100000017bde77bd8f00010000001eb7b5ef79d800023f151500000000bfb7fdf5e800012f0000000badd575b9a800015f1000000179de77bdcf40000000001bdcf7bded7800123f0000000d4b52d6b5ac0000000001bde77bded7800123f1110000000e5394e729cc0020000001bdef7bded7800023f10000001bdd777badec00015f4440000001deb73def5bc0010000000f6bd6f7bdee00023f0000000e6294e739ce0020000001dee73def5bc00123f0000000e6394e739ce0000000001def73de75bc00123f0000000729c6739ce60000000001def73ded5bc00123f0000001def73def1bc0010000001ee7b5ef79de00023f000000006394e739ce00200000001ef73def59c00123f000000006f73def5b4001000000006bd6f7bde600223f000000030855ba18c20010000000a62f7e5511600026f4151111110000000c4310c6318c0010000001ad6b5ad695800023f11521112140000000c6310c6318c00100000019c6739ce53900323f10000001ef7b1ef79de0010000001de773def5bd00023f11110000001bd6f7bd6d7b0030000001ef7b5ef79de00123f11510000000ff3f7dffcff00012f00000006f7b5ef795e00100000003d6f7bded7b00323f00000000f7b5ef79ce0010000000073d6f7bdef00023f0000000014a52948520010000000073d6f7bde700223f00000019d2633a4c6700015f20000001bdad7bded7b8030000000f7bd6f7bdef00122f112000000005af7bded73803000000007bd6f7bde700122f0000000a89544aa055002000000137b93dcdce680022f442111110000000e7194e739ce40000000017bde77b5cf780123f10000000318c63188630010000001ef5b5ef79dec0023f0000000d6952d6b4ad40200000007bde77bdcf780023f1000000007194e739ce40000000001cc739ce519c0323f100000006f9d4df389bc0015f41110000001bdef7bdad7bc010000000f7ad6f7bdef60023f2100000000f6b5ef79dee0000000001def7bded5bc0123f00000017fcf2ff9d5fe0015f4150000001f7f73ffddf000012f10000000521425294a500100000018c6318c611800000000013946739cc7300333f1211111140000001dee73def5bde0113f11220000001ffe77f7fdbff0012f15220000001dff67ff7dfbf0012f0000001def73ded5bde0100000017bd677bdcf7b0023f11111000000001b777fedfdf0011f000000000f73def5bce01000000000735ef79def0023f411000000000137f7fcffd0011f10000001e3277c64df8c0015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s17c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 47 71 0x42440000000dfbf7efdc0000214f5511500000013def7bded0000312f41555500000015dbf7efdd0000313f00000016b5a56b58000000000000773d6f7bd0000222f1111200000017bff7fefd0000311f4500000017fff7ffec0000314f555500000015fbf7efd50000313f0000001297d4bea50000212f150000001bf7f7fefd8000014f41140000000addb376e98000200000019f3e7cf990000123f0000001be7d73ef98000012f14111400000019fee73fddc000015f41144510000001edff6fff5e000012f10000001eefb3ddf56000015f424515550000001f3ef5fbf5e000113f25211220000001b5ef7bded7000012f12222520000001e7df3f7edd000013f20000001f7ff5fffcf000314f2515520000001f7ef5f3f5e000113f1242515550000001f7ef5fbe5e000113f5511000000017bf7efddb000313f0000000035a56b58d0000000000017bd6f7bdc000122f0000000c3661b30d9000212f = true := by
  decide +kernel

theorem seed17 : checkOwnerSeed 36 17 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s17c1).app ((Cheap.HC.of s17c2).app ((Cheap.HC.of s17c3).app ((Cheap.HC.of s17c4).app (Cheap.HC.of s17c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,17),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s18c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 0 21 0x1140000001ad635ad6b5ad010000003def73dee3bde0023f110000002739c67388e73900000003bdef7b5eb7bde123f0000001ce731ce239ce720000002f7bd6f7a9ef7b023f133220000003f3d67e7a9fcf5015f5555550000001bdef7bde00000312f0000000c6310c630000000000002bdef7bde20000322f00000016f735ef730000200000033def73de30000322f110000003dfff7bff2c000314f550000003b5cf6bde2700030000001e57b5ef63d000222f0000001cf6b5ee73dee020000003bdef7bde37bc0022f140000002d6d4016b2b40810000001af795ed73def4222f5510000003cc6725e633d2f10000001ef7b56f73def7222f150000001ee7b5cf73def720000003def73def3bdef022f0000002739c67390e73900000001ef7b5ef33def7222f000000016b52d6b1ad6b000000002f7b5ef739ef7222f33333000000057ed71fb3be1b111f555500000015fbf7efd90000314f410000001ef7b4ef79def720000000f7bd6f7b9ef7b123f11000000017bd6f7b9cf7b100000000f7b5ef79def7023f200000016ffe6dff8dbff015f550000000eff77ffeae000114f50000000ff7d7fffaff00214f1300000007cf972e78f9f310000000dfbf7efdabf7e023f2230000000fff77ff6afffd114f3220000000a5294a5284a52100000004a5214a5294a5023f5115500000003def7bdeb0000012f11500000007bef7ffda7800314f00000004c731ce731c00200000003def7bdeb7800122f00000004e731ce731c00000000003cef7bdeb7a00122f000000056b52d6b12d68000000003ded7bdeb7bdc322f000000018c6118c2318c1000000067394e7394e73000000002d6b5ad6b5ad6232f000000056b52d6b12d6b000000003def6bdeb7bde122f300000002d6b5ac6b5ad6200000005ef73def33def022f52211222000000039ce739ca739c000000002d6b5ad6b5ad6222f00000004e731ce731ce7200000003def7bde37bde122f51111333000000005ef7bdeb73de312f244444000000000376fdfb77af213f30000000285542aa1550a0000000010ec07643321d122f00000002e7b5ef7b9e00200000001ef73def3bc00123f2000000035ad6b5a92b40000000001ee73def3bde0123f00000001ad615ad2b5ad100000002f7b5ef7b9ef7223f00000002f7b5cf7b9ef7200000001ef73def3bdef123f00000002108421080210000000001ef73def33def123f33300000003e6f5dffb37ee016f00000000e9d3a74a9d3a000000001bf76fdfbd7ef124f00000000bde77bdae7bc000000000f7a5ef7bcef6223f2000000004f448bca6a24100000000f5a77efbad7b026f1000000007fd7fffbf7ff115f000000000ef7bdeb7a0030000000027b5ef7bda00223f4000000003735ef7bdaf02000000001e77bdeb7bd0123f21110000000039c67398e3390000000001ef7bdea7bde123f410000000003f6fff3fbbf012f241000000000017f7fbbbfd012f000000002d77ddaafbb5015f0000000007b5ef7bdc002000000000f73def3bc00022f23130000000017356f7b9cf72000000000f735e63bdef122f21220000000001c67398e53900000000003b5ee7bdcb7222f000000000ef75ffbb93f111f3110000000001f7bff3fedf111f000000000ff77ffbfedf112f2230000000001f77ffbffdf112f22222 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s18c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 21 33 0x2220000000e7384e739ce72100000037bde67bdaf7bc023f11000000139ce639c8739c30000000e7394e739ce73123f11100000037e7e6fcf9df9f015f2222212111111123333330000003949f7293ae527015f230000001ffff7bffbff7f010f2240000002f7bd6d7b9ef7b00000003def73d6f3bdef123f13330000003e9ff7d3fbfa7f015f1550000002fff77f3fa0000011f00000012f7b1e57b00002000000277bd6f7b90000122f00000018c6318463000000000002b7bd6f7b98000122f00000035ad6352d2800000000001cf7b5e77bc000222f0000001a77b5e57bd00020000002f7bd6f7b9e000122f000000339ce731ca738000000002f7ad6f7b9ef60122f0000002f6b96f7b1eb7810000001ef7b5e77bdef0022f0000001ef795a77bded420000002f7bd6f7b9ef78122f10000001ce731c6739ce700000002f7bd6d7b9ef7b122f0000001ef7b5e73bdef720000002f7bd6f7b9ef7b022f3440000000007f777fbff5f211f3000000217e9797bbfe5f111f33330000003effd7fbfb7fef011f1333300000017fff7f6bbffff016f44420000003bdeb7bd6b7bd830000001ef7b5ef7bdef0023f0000002d6b52d631ad6b00000001ef7b1ef7bdef7123f110000003bdef7bd637bde30000001ef7b5ef73def7223f00000001ce739c6339ce300000006f7b5ef7b5ef7123f22330000000f7bb1ef733dee015f24112220000003ffcd7ff9afff3015f44440000000611846318c40020000003bdef7bdcb7800023f2211133300000037bde77bdaf780113f10000001ce731ce539ce0000000037bd677bdaf7b0123f100000014a5014a5294a420000002f7bd6f799ef78023f1100000037bde75bdaf7bd10000003def73ded3bdef023f10000003bdef7b9cb7bde300000037bde77bdaf7bd023f100000037bde77bcaf7bd10000003bdef7bdcb7bde023f0000000631846310c63120000003bdef7bdc37bde323f112222222000000265c14cb839970015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s18c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 33 47 0x412410000003fb777f6ebf800015f550000001edff7ffb80000312f140000003f9ff7fefbd800011f0000003dc7735ef3bc0000000003bde77bdeb7800123f110000000057b5ef7bd4002000000005ef7bdeb7000123f0000001f9f76fdfbf400114f1110000001ce731ce719c0010000001bcef7bde97a00323f0000003fefc7fdf9fe00015f555550000003d73f7efdbb000314f150000003fb7f5ffebf800012f0000003de773def3bc0000000001ee7b5ef7bde00123f0000001290a5294a520010000002f73d6f7b9ef00023f0000001ef6b5ef7bde0010000003bd6f7bdeb7b00023f22111240000001ef7b5ef7bde00113f111110000001ef7b5ef5bde00100000037b5e77bdaf700023f00000035a5635ad2b50000000001ef7b5ef73de00123f4000000000352d6b1ad0000000000017b5ef7bdc00223f511150000000007b5ef7bde00213f0000001d0093a012740000000002e2225c440b800225f44000000074a3251d28e8010000003abbd5deaaf500022f40000002d6952d6b1ad40000000037bdc77bdaf780123f0000001ad4a5ad6b5ac0200000037bde77bdaf780123f1400000017bde77bd8f78010000001bdcf7bde97bc0323f140000003bfdc77fb8efc0015f44411144140000003e7e77cfcaf9e0015f244200000016b5256b5ad60000000003de773def3bd00122f0000001ef731ef7bdef020000003def73def3bde0122f0000003def71def3bde010000001ef735ef7bdef0022f110000003def739ef3bde010000003bde77bdeb7bd0022f0000001ef735ef5bdef020000003def73ded3bde0122f0000001ad635ad6b5ad000000003def73dee3bde0122f0000002529425290a52010000001ef735ef73def0222f0000000739467398e73000000001ef735ef79def0222f3331000000000177fefbffd0014f300000018044026013000100000027073039c1ce00022f2240000001ef7a5ef7bdef0100000037bda77bdaf7b8023f110000002739867398e73800000001ef7b5e77bdef0123f21100000000b5a56b5ac6b02000000007b96f7b9ef78023f000000000eb7bdeb7ad830000000007b5ef7bdef0023f0000002bbfa577f1aef8015f2221100000016b5856b5ad6b400000002f7bd6f3b9ef78123f113330000003bcfc779f9ef3c015f22241100000018c6208c6318c6200000037bde67bdaf7bc123f1100000037bde773daf7bc10000002f7bc6f7b9ef7a023f100000037bde77bd2f7bc10000003bdee7bde37bde323f111133300000001110022200444200000030af2615e0c2bc025f000000318c6318c2318c00000001ef7b1ef7bdef7123f222220000003ffff5effbfbff110f33311440000002fbbf5f77bbeef014f3344000000000075dffbff77211f0000001ef7b5ef7bdef7013f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s18c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 47 71 0x1bdef7bde8000020000001ef7b5ef780000023f0000002aeed75dda000020000000ff9f1ff3a0000025f55500000035fbf7efdb0000014f2200000037dff6fff30000012f1100000035fff6bffa0000215f41414140000003bbe7777cb8000015f51550000003df3f7efdb8000114f4441440000003df6b7bed3c000015f20000000cfa67d33a800000000003e67f33f99e000222f550000003f7df7effb7000012f1110000002f7bd6f799e0001000000373de77bdaf000023f150000003f7ff3ffd3f000112f0000003b50b77a12e00020000002e6ca5cd91b000025f = true := by
  decide +kernel

theorem seed18 : checkOwnerSeed 36 18 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s18c1).app ((Cheap.HC.of s18c2).app ((Cheap.HC.of s18c3).app (Cheap.HC.of s18c4))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,18),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s19c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 0 16 0x44000000025e77bd277bd0300000005ef73def73de0222f00000005ef325ef73d28200000006f7b5ef735ef0022f30000000617a4ef035677000000005ef719ef73ccf222f2100000003de379de71bde100000005af73ded73def022f00000003daf72de57b9e100000006f7b5ef735ef7022f440000000739d6d7946b6b000000003de77b5e73bda122f00000005ef73daf73def200000007bde77bd677bd022f200000003cef7b8e77bdc300000005ef73def73def022f00000002dcf7bd667bde100000005ef73de773def222f00000003caf7bdc57bde100000006bde77b5677bd022f51200000001ef33dce71dee200000003def7ade77bd6022f00000001cef7b9e75bdc300000000f735ef731ef7022f44000000000ff6fff77ebf211f3333000000000036eff77fbb211f00000003ef35c2475e7b117f333500000003fbd7fff7bffc210f400000003ffe7fff7bffa213f34400000003ffe5fff7bffb213f2400000003ffe7bff7bffb213f32200000003bff7f7f7beff014f5300000003dff7fbf7bf7f014f3400000000fbf7fff7afff210f14000000007fe7fff7b7fb213f33333300000001ef4192f7a4c9112f3400000001ff67fff7dff0213f22400000001dfe6fff7dfbe211f322144000000017ef5fbf7cfdf212f0000000183060c1010600000000017ef5bbf7cfdf222f22400000001da66d3769bb4000000000f9d7ceb655f3321f2400000001ffe7eff7dffb213f2300000001ffb7f7f7dffe214f33454000000005ff6fff7d7bf211f34000000001bf7fff7ddff210f3333300000001ef6186f790c3112f4114500000000e7f7bfb5ec00311f344400000000dfd6fff7efbc211f334400000000ffe7fbf7effb213f333344000000000016fff7efbd211f00000000ef53daf7aded112f45000000007eb7fff7f7e0214f4000000007f67fff7f7f0213f33344144000000001624583162c52000000006cd1b366c59b022f22000000007fb7fff777fe214f333000000006e73de7735ef112f5115000000002ef5fbf7ea00212f3324000000001ff6fff7fbbf211f44000000003fe77ff7fbfb213f3333440000000007e7fff7fb7b213f440000000003e7fff7fbbb213f3000000002f725ef7b92f112f343344000000001ff6dff7fdbf211f322000000001fe7ffe7fdfb213f22000000001fe7fff3fdfb213f33000000000773dee3bdef112f000000000735ed53def01000000000e73d6f73ce0022f11141000000000fb67ff3fe98211f000000000d16e9f74eb820000000006d7b7b5bcec321f24000000000fb5fff7fefe215f24142000000000bf6dff6feb7211f0000000007b5ef73daf70000000000f73cef7bcef222f000000000ac6f795667b0000000000f73d6f7bcef222f000000000ef7b9e77ade3000000000de77bd6f6bd022f000000000dd5eee7767b0000000000fb6fcb7ecbf321f000000000ef7bd677ade30000000007b5ef73def7022f14221112220000000006f7bde37ade012f11000000000ff17fc2fe5f1000000000bd3ded6f6f7021f414000000000ff7eff6dcff315f111410000000007f67ff3fe1f211f40000000003f6fff7febf011f41414440000000000b6fdb7ecaf311f3000000000f15c246de2b117f30000000007b7fff7ff78214f33240000000007f6fdf7ff3f211f322000000000777ffe7ff7d014f440000000007f6fff3ff3f211f3420000000007b7fff7df7e214f334000000000007fff7ff7a213f000000000733dce39d6e112f2330000000001f6fff7ff9f111f330000000000f6fff7ffaf111f311000000000054dee2ef75300000000006699f7ccf3223f00000000001774b7a5f530000000000665f72fb97221f334124000000000075ffa7fd77011f42140000000000779ff4ffe7011f331100000000006799f7cc732000000000055dee2ef75323f000000000017f4b7a5b530000000000665f72fb97221f30000000000725eb6bd27112f33000000000036fff7ffbb111f23344000000000006fdf7ffbe211f3112000000000007fee7ff76013f1322000000000006fff7dfbe211f33000000000003dce39dee112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 16 22 0x50000006ffff7ffd20000314f340000005ef7b5ef53def000000007bdeb7bdc77bd8322f0000002f7b465795a728000000073ced7b9c77bdc322f0000002def61d6d7b5eb20000007bdef5bdc77bde322f0000001deb70ced5bc6700000007bdef79dc77bde322f0000002def63c6d7b5eb20000005ef7b5ef53def7022f220000002def63d6d7b5eb200000077bda733d6d79d122f30000000bdeb6bdc65b5e30000000def73ced6b9e7222f23320000006b7f95c7d6ff2b117f550000003efff7ffa00000311f443510000007fcff6ffe7fe00211f3251143300000042321190848464000000074df86fd27e9bc321f5231330000003e9de4efa77d3a20000007cb7e5bf25f96e321f440000001cf3a39e6473ce00000007fbe33f7c7fef8124f0000004fba75d3e69f741000000765fb0fd87ecbf321f230000007fdff6ffe7ffbf211f230000007fffb77fe7fffe214f5130000005fffe7bfe7fffb213f3220000007fbff7f7e7feff014f00000016fec37b65bfb210000007df3f6f9e77cff023f33000000005f92fcc7e6bf200000000bfe5ff67eb7f121f3431433000000003ef5f7e7b77d111f33332343443000000000025ff67fb7b111f33000000000015ffe7ff7d111f00000025ef4012e7a409112f500000037fff7fff20000314f4410000003fdff6fff3fc00211f5111330000002fe7f7f3f3f800313f50000003ff7f7fff2ff00314f50000003ffdb7fff3ffc0214f35140000001fffc7fff3fff8213f300000031db363b63c76c00000002fbfc4f7f1beff124f110000003fcfd779f2ff3f30000001fff537fe27ffd124f5130000002dc7661b71db8e100000037abb55de2ef57021f5230000001fffe7fbf3fffb213f3130000003fffb7ffb3fffe214f5320000003fdff6ffe3ffbf211f120000000fffe7fff2fffb213f34300000000ffe7fff3effb213f333320000003545525aa2ad2d112f4350000001effe7fff5e000213f10000001fbfb7fff5f800214f350000001ffbb7fff5ff80214f50000001ffeb7fff5ffe0214f322111440000000b162458b162c4100000011e3c78f143c78322f130000001fffe3fff5fffb213f000000135f90fcd5e6bf20000001ef1f58fb47de3321f130000000dfec6bf617fb120000001e5de72ef5977b023f3220000001f7ff7eff5fdff014f220000001fbff7f7f5feff014f540000001ff7f7fef5ffdf014f230000001fffb7ff75fffe214f120000001fffb7ffd5fffe214f51400000007dff6fff57fbf211f4300000003ffe7fff5bffb213f333333230000000caa61865530c3112f444451100000007eff6fff6de00314f50000000ffbf7fff2ff80313f1130000000fddf7fbf6ff40314f5140000000fdef6fff6ffa0211f3130000000fffe3fff6fffb213f130000000fffe6fff6fffb213f230000000fffb77ff6fffe214f21143000000071cf38e70c73c00000000beeb5d752fbad123f540000000ff7f7fef6ffdf014f5140000000fdff6ff76ffbf211f2220000000fff77ffa6fffd314f110000000fcfd7f9d2ff3f300000007ff56ffc2dffd124f5140000000f33e799f4ccfb20000000bbdd5dee0ef75323f00000006ddf7dbb67b77100000005ffe6bff457ff324f333330000000c28725e143d2f112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 22 27 0x44310000007fbfb7fbf7f800214f45330000006ffb77fbf7df80111f300000068d18342851a3430000003f7ed5fbf7efdc122f21340000007fdfb3fbf7ff7e114f240000007ff7f6fbf7fdff113f240000007fffb77bf7fffe214f240000007fffb7dbf7fffe214f320000005f33e798f7ccfb200000037e7d3f2e5f9f6123f340000007fffb7fbd7fffe214f333340000001f7ef5fbf5efdf112f333333300000035ab525ad5ad2d112f550000003efff7fdb00000311f4455500000039ef33dcf79c0020000007bce57bde72a00122f00000035ef53d8f7ade020000007bde77bde77bd0322f140000004bdcf525e67b9210000003def719cf7bccf222f140000003bdce38de671ce30000005ef7b5ad73ded7022f30000006d3bd67495eb3b00000007bdef7b5e77bde322f240000007bde7739e73b9e300000077ade779d6f7bd022f51100000073cef7b8e77bdc30000003dcb73dce5bdef022f00000035ef53d877aded20000005e37b5ed13def7022f5200000039ef33dce79dee20000007bdef7bde77bde022f00000000b7b5e553def3000000001de77bde71bde122f0000000007b5ed73def70000000000ef7bde77ade322f300000033ef75e067defb117f50000002ffff7fef00000313f44445550000007f57f7eef7fc00114f551130000007bcfd6fef7f600111f5530000007ef7f7feb7fd00311f51330000007ff9f7fcf7fe40113f0000004fd676b2f59fa020000007bbed5fee7f760121f30000007fffb7fef7fff8214f32300000008fc447e223f1120000007f1df68ef7c77f123f531430000007ff9f77cf7fe7f113f3240000007fffb7fcf7fffe214f55141244000000251d20e8474a3a00000004bde56f27797bc121f51200000057cfa3e695f3ea20000007f1df78eb7c77f123f0000007dcbe65e62fb9720000007bbfd5fee7f77f121f00000017cfa3e6d1f3ea20000002ff977fcb3fe5d123f5330000000bffd7fef6f7ff111f3300000007fdf7fef77f7f113f34300000001fdf7fef7df7f113f333330000003844325c221d2e112f44550000003bfff7ff768000314f550000007cfff7ff37c000311f550000006feff7ff73fe00313f325330000003ffbb7ff76ffe8314f32140000005fffe5ff77fffb213f22140000003ffbf6ff76ffef314f521340000003feff77d76ffbf314f5140000005fffe7bf77fffb213f35240000005fffe7ef77fffb213f5130000007becb77d17efb2000000059fbf33d7767ef124f3333000000003fe7ff77fbff111f3333333300000019ef300c779806112f44555150000003b7ef5fbb78000212f35000000525e96f4b7a00010000006e7b77dbb6d000321f10000007fbfb7ffb7f800214f450000007ffbb7ffb7ff80214f0000001ff5f3feb67fc030000007fbda7f7b5fec0124f30000004fd636b3b59fa82000000747fa3fd17e8f8321f0000003e7ed7cf96f9f830000007fb1d7f637fec4124f140000007fffb3ffb7fffe214f140000007fffb7dfb7fffe214f530000007fdff7fbb7ff7f014f00000057f9f2fd375fe710000002ff7d5fcb2bfdf324f3130000007fffb7ff97fffe214f320000001fffb7ffb5fffe214f5514320000000efef7f7b6bdfd111f33300000001ff77ffb7dfdf113f300000000fff7ffb7edff111f333000000000017ffb7fdfd111f3000000312913d8948dec112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 27 31 0x4555530000007bdef7bde70000012f351300000035ee739af70000000000039dcf79de64000322f42400000056a534ab529e0000000007bd6f7bde77b00322f0000005bdaf7ade77b8010000006f7bd6b7b5ef00022f00000077b9a73bd4d78000000007bdcf7bde77bc0322f55331333400000079def7bce77bc0112f0000007bcea7bde75bde100000077bde73bd6f7bc022f2211400000039ef539cf7adee0000000799ef3bcc77bde322f0000006d7bd636b5ef3b00000007bdef6bde77bde322f4400000037ada71bd6d38d00000007bdef73de77bde322f53311221240000007bdef5bde77ade012f0000007bd6f73da37b9e10000006f7bd6b7b5ef7b022f000000399cf79cc27bce30000001ef7b5af73def7022f00000013cef7b9e57bdc30000000f7bd6a7b5ef73022f3144200000001ab300cd518062000000035ef7b9a77bdc122f00000003dee5bde732de100000001ef739ef7bdef022f2200000000ef339cf78dee2000000005ef7bd276bde322f3440000000015c512c2e6890000000005e77ade733d6122f3311144000000001ef7bde77bde012f1140000000005731cf2bdae0000000001ef6bce7795e122f344114140000000000b7bde75bde112f000000000077b5e67bd210000000000739ef7bde7222f00000000000739d6f7bc00000000000139ef7bded222f000000000007bff7fffe215f0000005890e23db121d4117f34445530000007eefb7dff7fa00114f30000003f7eb5dbf7efd820000007bf7a7dfb77ef8122f3240000007f7ff7cff7fdff014f551220000007ebff7d5f7faff114f333400000001ffe7dff7dffb213f3333300000019ef33ccf799e6112f34550000006dfff7eff3c000313f510000005f7fe7eff7f000213f4510000007fcff6eff7fe00211f4330000007fddf7eff7f7c0113f3230000007fdfe7eff7f7fe113f30000007c73e28f14f8e730000002ffd76ebf75ffa121f240000007f7ff76ff7fdff114f22340000007f7fb7cff7fdfe114f2240000007fdff6e7f7ffbf211f300000074bfa5ed27e97f30000002ffd77ebb75ffa121f320000007fdff7efe7f7ff113f3320000003ffdf7eff37ffb111f330000000fdff7eff6f7ff113f33300000000069124c1a64d0000000000577ebf75f7a121f000000000392ecd7e6bf20000000001f7cff67fb3121f330000002d456246a2b52b112f0000003ffff7f7f00000314f44430000007feff7f7f7fa00113f30000007ffdb7f7f7ffc0214f22211430000003f3f77e7f6fcf0114f221130000005fbfe3f7f77efe114f33340000007fdff4f7f7ffbf211f230000007feff6f7f7fbff113f521230000005fbff377f77eff114f2340000007fdff6b7f7ffbf211f3520000007feff7f6f7fbff113f520000007feff7f7b7fbff113f320000000fffb7f7f6fffe214f5400000003eff7f7f7bbff113f333333330000002d6d6016b6b40b112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 31 38 0x2240000003d4753dee3b00020000006f7bd6b7b5e000122f00000039af131cd79d800000000677a56f3b56f70122f0000006b7b9675b5ef3810000005ef795ef73def0022f0000006f72d6d7b16f7810000003def53def7bdec022f00000039ef13d8f79dec200000077bdc77bd6f7bc022f310000004aa594e552de7000000007bded7bd677bdc322f510000006e7bd6b715ef58100000076bdc77b56f7bc022f0000000dc753dee2bdec2000000073dc77b96f7bc022f31000000000553deb6bd6c20000000003d675b5ef38122f000000000353def7bdac20000000001c77bd6f7bc022f0000000000d4f7b5ea681000000000053def7bdec022f0000002b7f17db56fe2c117f330000003dffe7ff700000111f2440000003dee43def72c00000000076ade77b56f600122f00000072b067795077b010000003def63def7bde0222f140000007bde85bde76ad830000005ef7a5ef73def0022f1400000046f3a5a371d6d000000007bde653de73b9e322f00000052bde64956f33410000003def63def7bdee022f0000005ef7a5af73ded6000000077bde76bd6f3bc122f00000036bde75356f7ac10000007bdee7b5e77bde322f30000003def63daf7bdee200000077ade77bd6f7bc022f53100000073cee7b8e77bdc30000003dcb63dee5bdee022f0000005e37a5ef13def600000003def63de77bdee222f20000007bdee3bdc771de300000057bde76bd6f7b4022f0000003dab63dec5bdee20000007bdee7bde77bde022f00000001d6e7b5e35bda300000001ab63ded59dee222f340000000007e7fff7ff7a214f300000023ef25c247de7a117f435130000007b5ff2ffd78000111f355350000007d77f3bfd5c000111f351350000007f2ff37fd3f800111f0000001dcf734ef7bc0010000007bdef3bde77800322f330000007996f3bcc77b0030000003de773def7bd00122f0000006f7bd2f7b5ef0000000007bdaf3bde77b80322f330000007bdc90bde74a4030000003dc573dee3bdc0222f0000003dc763dee3bdee200000077bde37bd6f7bc022f0000006e7bd2f735ef7b00000003def72def7bdef222f0000003def721ef7bd2f20000006bdef3b5e77bda022f220000003cee73dc773def20000007bdeb3bde75bde022f0000006f7bd2f7b5ef7b00000003def73deb7bdef222f0000003ded72def2bd6f10000001ef7b1ef73def7022f00000003d6d1b5e36ada300000005ef33def71def122f332114400000001ef73def7bdef012f34000000002b92f795cd7b000000000cf73dee7adef122f333330000005991e2bdb323d5117f44242342430000006fff35fff7bff0114f0000004fd634b3f59fa820000007fbbb5dfe6ff70121f2140000003d4305a864f50c200000066efd4ddf79bbc124f30000007fffa5fff7fffe214f30000007dcbe41f72fb97200000066f735b9b5cdee021f0000003870e1c3870e1c00000000b162458b162c520000006cd9b146c59b36332f340000007f7ff5eff7fdff014f220000007fffb5f7f7fffe214f340000007fdff5fbf7ff7f014f320000001bef717de66fbd00000002ff7d5fcf2bfdf324f33333144000000007ef5fbf7e7df212f33144000000001ef5fbf7eddf212f3333144000000000035fbf7efdb212f3300000001ef0180f780c0112f30000003fdff6fff00000111f300000077dff6fff70000111f320000007bcef6bde77a0030000003def72def7bc00022f30000006bd676b5e37bd030000001def72cef7b9e0222f200000073ced6b9e77bdc30000003def52def7bdec222f00000035ef50daf7aded20000007bdef4bde77bde322f00000035ef52caf7aded20000005ef7b4ef73def7022f1200000035ef52d2f7aded20000006f53d6f7a1ef7b122f220000006f52c6f3a1677b100000037bde65bd6f7ad022f0000006bd6f6b4e37bda30000003def72def7bdef022f0000001def72ce77b9e720000006f7ad4f7356e7b122f320000003cee72de673def20000007bdef6bde77bde022f0000000bdeb6bde65b5e30000000def72def6bdef222f00000001de763de71b9e300000000f7b4ee73def7022f4000000000ff6fff7febf211f333000000336f54e266deab117f3510000005bffe77ff78000213f30000005ebef777b7b80030000003fadf76ff37800121f430000007feff77ff3fe00111f4330000007febf77ff3ff80111f30000007fffb77ff7fff8214f32140000005fffe57ff7fffb213f5140000005fffe73ff7fffb213f3340000007fffb77df7fffe214f2140000002fcff578f6bf3f30000007beeb77cd7efba124f0000005abed57687b57d30000007dcbe65f52fb97221f5553114420000003bef777de6efbd114f0000003dfcd73f92f7f330000002a7ff54ff3a9ff124f0000000891224481122400000001f7ef57bf5efdf222f3200000003ffb77ff7bffe214f3344000000000fe77ff7fefb213f3330000003983311cc19cce112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 38 44 0x3bd6f7bde0000030000003de773def00000222f50000006ff7f7fff20000314f340000005ed725ef63d60010000003de773def7bd00222f0000003de733def7bd0020000005ef7b5ef73de00022f50000005af7956d73de0010000003de7525ef7bd00222f0000001ef7054f73860010000007bd6f5bde77b00322f0000007bd6f79de77b0030000003de773def7bd00222f0000003de773cef7bd0020000005ef7b5ef73de00022f0000005ef4b5e7725e0010000003de773d6f7bd00222f00000056f7b5ab73de0010000003de773daf7bd00222f0000007bd6b6bd675b0030000003de773de77bd00222f0000005bd2f7adc57b0030000003de773ded7bd00222f430000002b7715c356fe00117f4444550000003fbbf7fff6f800315f0000003dcb73def7bc0020000007bdaf7bde77800322f1000000677352f3b1ad0010000005bd2f7ade57b00322f40000003daa73ded5bd8020000007bdaf7bde77b80022f0000002e7bc6d735ef00100000077b9e77bd6f780022f0000006f7a92f7b54f0010000003deb73def7bd80022f0000007bdaf6bde77b8030000006f7bd6f7b5ef00022f00000075b9e77ad4f78000000007bda773de73b80322f10000006f7b92f5b5cd0010000007bdaf7bde77b80322f40000000ef3b5e773de8000000003deb73def3bd80222f0000000c7b46f635a70000000001bdaf7ade57b80322f0000000779d2c7b46d00100000003da773de73b80322f000000027ad6f3352b00100000001eb73def7bd80222f000000007bd4a7b5ee00000000000eb73def7ad80222f000000007bd6f3b5e7001000000006b73def7b580222f414000000001bd6e7b5e9001000000000b73def5b980022f0000005890e23db12180117f4443550000007e7df7ffb7f000311f0000007bccf7bde77a0030000003ded73def7bc00022f5100000067bd2773d6d78010000002dec73d6f73dc0022f51100000073b1a779d0d78010000005ef5b5ef73dec0022f1400000076bdc67b56f70010000006f79d6f7b5eb40022f200000077bdc57bd6e68010000005cf5b5ee73dac0022f00000067bca553d6568010000003c6d73de37bdc0022f200000077bde36bd6f18010000005ef5b5ef73dac0022f130000006f28c6f795674000000007bdc7735e73b80322f0000007bdcf7b9e77bc0300000077bde77bd6f780022f00000057bdc52ad6e68010000003ded73def7bdc0022f0000005ef1a5ef71d6c000000007bdcf7bd677bc0322f1000000799cf7bcc77bc0300000077b5e77bd2f780022f5100000073bd6779c6b78010000007bd4f7bde37bc0022f31100000003ccf799e67bc0300000007bde753d6f780122f000000013d677b969780100000000f5b5cf73dec0022f11000000000ce3bde770c03000000000da773d6d680122f0000000001a779d0d7001000000000573def7bd40222f40000000001f6fff7ff80011f000000236d15c246de00117f53515350000003d7af5ebd00000112f444510000007f9ef6fff7f800211f33150000003fcef7fbf6fe00314f4250000003ffcf7fff6ffc0314f255111511440000003bfc55fe66ff20113f50000007ffea7fff7ffe0214f220000005ffee3fff7ffe0213f320000007ffeb7f7f7ffe0214f3531220000003f7ef7efb6fde0314f5520000007fdef6ffd7ffa0211f50000001ffaf7fff5ffe0210f311440000000f7ef5fbf6efc0212f3330000002d2863d694b5e0112f2550000007aff77ffb78000311f550000007cff77ffb7c000311f550000007ebf77ffb7f800311f40000007a5e77bd27780030000003dcf73def7b800122f40000003de773def7b90010000007bd677bde77b00322f0000003deb739ef7bd8010000006f7b56f7b5ef00022f410000007bdc773de73b8030000003ded739ef7bdc0122f21000000356f63dab7bde0100000077bd677bd6f7b0022f0000003caf735e57bda000000007bde73bde77bd0322f0000003dcf72dee7bde010000006f7b56f7b5ef70022f10000003dab725cd5bd2020000007bde77bde77bd0322f00000039ef33dcb79de020000006f7b56f7b5ef70022f5100000038ee635c7335a010000001ef734ef73de70022f500000005eb735ef53da0100000003ce77ade77bd0022f000000025e36bd271b50300000001ef73def7bde0022f00000000ef73def7a9e01000000007b56f7b5ef70022f333000000599162bdb323d0117f3444531330000007ddbb7efd7bc00312f550000007fedb7ffb7fe00114f4350000006ffbb7fff3ff80313f333140000007fdfb4fff7ffb8211f215400000067b734b9e5cf6810000003e9db4efa77d38221f520000007bffb77ff7eff8014f0000007fffb7bff7fff8214f332220000003fff97fdf2fff8314f0000000dfe86fe637fb020000007ebf375e97afc8123f55122000000346891a3468d1820000004993264c913260100000071e3878f163c78332f55111140000000a142050a14280000000071e3878f063c78322f53351111142220000000b162458b162c02000000254a952a50a950322f0000000387061c3070e010000001d7ab5ebd5af58322f00000003ffb7fff7bff8214f00000000a102850214280000000017eb5fbf7cfd8222f344000000000fb6fff7feb8211f33330000003983301cc19c08112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 44 71 0x35500000036fff7ffb00000311f44550000003eeff7ffb00000311f351250000003dfde7ef700000011f431350000002ffff77ff00000313f452150000003edff6dfb00000311f3550000003efff7fbb00000311f4400000013c85509e00000212f1100000053ade779d4000000000005ef7b56f700000122f00000007f3a507440000200000058d8e27db00000127f520000002bffb7fff60000315f00000025ee73daf6000000000006d7bd677b40000122f30000006b9eb6bde60000300000067bde77bd60000022f0000006bdaf7bde6000030000006f7bd6f7b40000022f250000002ffdf7eff60000011f331220000006effe7ffb60000311f1130000002f7bd677b0000010000000ef7b5ef720000022f000000693902f7f20000217f000000677bd6f7b40000000000063def7bde60000322f4400000073ced5bde70000300000035ef73def70000022f112200000077bff5ffe70000011f5500000076fff7dfb70000311f5500000037fff7eff60000315f400000073deb6bce70000300000035ef73def70000222f00000075bdc27ad60000000000073def7bdc70000322f5555500000073def7bde70000012f4000000636f95c6c60000117f5500000078fff7ffb78000311f551500000079dbf7efd78000313f550000007bfdb7ffb78000015f5550000007bfe77ffc78000015f550000003afff7ffb38000311f000000591c73e3b20000200000078d8e77df18000127f0000003dfff7fff00000314f4550000007ceff7ffb7c000311f434000000715f90fcd7c00020000005dbef5f7e78000021f4344430000003dc7719ee38000112f31150000007e5ff6ffb7e000311f50000007efef7ffd7e000014f33211520000005efef7b7b7a000311f5150000003effb7fef6e000314f50000007effb7ff77e000214f520000003efff7ffb6e000314f4500000002fff7ffb7a000311f000000681663340320002000000146c518a362000122f443211440000005f5fe7bff7c000310f550000006f6ff7fff3f000313f5211540000002f77f5fef6b000314f210000007f5f76fff7f000211f34450000007f7fb7fef7f000214f0000002346851a24600010000007c79f3e7c79000322f0000002f3b71dbc2d00010000003e6df76fb37000321f51000000035ff6fff7b000211f0000001d4773cee3b000112f0000003fbff7fff00000314f100000077bfb7fff70000214f511150000003fabb7ff76f800314f550000006fbbf7fff3f800313f410000007fbf97fff7f800214f3220000005fbfe6fff7f800213f510000005fbfe7dff7f800213f0000005abd657ab6b80020000007db3f6f9f77800023f550000000fbff7fff1f800313f1500000007bff3fff67800314f300000003808081e04000200000034aa525a552800122f45150000006edff6ffb60000311f50000007bdfb7fff78000214f10000007ddff6fff7c000211f51150000003f9fe7fff4f800314f550000006fcff7fff3fc00313f410000007fdf76fff7fc00211f550000006fdfb7fff3fc00313f000000769fa5fda7ec0030000007dcfe67f73f800021f320000007fdfb6fff7fc00214f10000007fdfb77ff7fc00214f410000007fdfb7f7f7fc00214f10000007fdfb7fdf7fc00214f51220000003fdfe7fef4fc00314f51150000003fdfe7ffd4fc00314f4551100000001dbf7efd7bc00312f500000001dff7fff3dc00313f3000000298b2254d59400112f4451350000003bebf7ff768000314f50000007defb7fff7c000214f2515200000037ef76fff6de00314f4510000007fcff2fff7fe00211f30000005f23e789f7cc0020000002fcfd7efe3f600023f520000006feff7fdf3fe00313f51120000003fcff7faf6fe00314f5500000003cff6fff7be00211f43300000019ef33ccf79800112f = true := by
  decide +kernel

theorem seed19 : checkOwnerSeed 36 19 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s19c1).app ((Cheap.HC.of s19c2).app ((Cheap.HC.of s19c3).app ((Cheap.HC.of s19c4).app ((Cheap.HC.of s19c5).app ((Cheap.HC.of s19c6).app (Cheap.HC.of s19c7)))))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,19),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R1.H3 := by
  intro i hi hlo
  interval_cases i
  · exact A325480Modular.seed15
  · exact A325480Modular.seed16
  · exact A325480Modular.seed17
  · exact A325480Modular.seed18
  · exact A325480Modular.seed19
