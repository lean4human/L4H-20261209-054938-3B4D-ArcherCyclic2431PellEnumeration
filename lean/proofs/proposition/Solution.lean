import Mathlib
import Target

/-! Part 0: basic definitions -/

/-- successor of `x` along the cyclic order `w` -/
def apNxt (w : List ℕ) (x : ℕ) : ℕ := w.getD ((w.idxOf x + 1) % w.length) 0

/-- one-line form reconstructed from a standard cycle word -/
def apOne (w : List ℕ) : List ℕ := (List.range w.length).map fun i => apNxt w (i + 1)

def apCW (p : List ℕ) : List ℕ := archerPellCycleWord p

def apCyc (n : ℕ) (w : List ℕ) : Prop :=
  w.length = n ∧ w.Perm (List.range' 1 n) ∧ w.getD 0 0 = 1

def apRotOK (w : List ℕ) : Prop := ∀ r : ℕ, ¬ archerPellContains1324 (w.rotate r)

/-- standard cycle words of the counted permutations -/
def apGood (n : ℕ) : Set (List ℕ) :=
  {w | apCyc n w ∧ ¬ archerPellContains2431 (apOne w) ∧ apRotOK w}

noncomputable def apCnt (n : ℕ) : ℕ := (apGood n).ncard

def apMid (w : List ℕ) : List ℕ := (w.drop 1).take ((w.drop 1).idxOf 2)

def apTail (w : List ℕ) : List ℕ := (w.drop 1).drop ((w.drop 1).idxOf 2 + 1)

theorem apCW_eq (p : List ℕ) : apCW p = (List.range p.length).map fun i =>
    ((fun x => p.getD (x - 1) 0)^[i]) 1 := rfl

theorem apCW_len (p : List ℕ) : (apCW p).length = p.length := by
  simp [apCW_eq]

theorem apCW_getD (p : List ℕ) (i : ℕ) (hi : i < p.length) :
    (apCW p).getD i 0 = ((fun x => p.getD (x - 1) 0)^[i]) 1 := by
  rw [apCW_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem apCW_zero (p : List ℕ) (h : 0 < p.length) : (apCW p).getD 0 0 = 1 := by
  rw [apCW_getD p 0 h]; rfl

theorem apCW_succ (p : List ℕ) (i : ℕ) (hi : i + 1 < p.length) :
    (apCW p).getD (i + 1) 0 = p.getD ((apCW p).getD i 0 - 1) 0 := by
  rw [apCW_getD p (i+1) hi, apCW_getD p i (by omega), Function.iterate_succ_apply']

/-! Part 1: list access helpers -/

theorem apMemRange (n x : ℕ) : x ∈ List.range' 1 n ↔ 1 ≤ x ∧ x ≤ n := by
  rw [List.mem_range']; constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem apNodup {n : ℕ} {w : List ℕ} (h : w.Perm (List.range' 1 n)) : w.Nodup :=
  h.nodup_iff.mpr (List.nodup_range' 1)

theorem apMem {n : ℕ} {w : List ℕ} (h : w.Perm (List.range' 1 n)) (x : ℕ) :
    x ∈ w ↔ 1 ≤ x ∧ x ≤ n := by
  rw [h.mem_iff, apMemRange]

theorem apLen {n : ℕ} {w : List ℕ} (h : w.Perm (List.range' 1 n)) : w.length = n := by
  rw [h.length_eq, List.length_range']

theorem apGetD_idx {w : List ℕ} {x : ℕ} (hx : x ∈ w) : w.getD (w.idxOf x) 0 = x := by
  have h := List.idxOf_lt_length_of_mem hx
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_idxOf h

theorem apIdx_getD {w : List ℕ} (hw : w.Nodup) {i : ℕ} (hi : i < w.length) :
    w.idxOf (w.getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ hi]
  exact hw.idxOf_getElem i hi

theorem apGetD_mem {w : List ℕ} {i : ℕ} (hi : i < w.length) : w.getD i 0 ∈ w := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem apGetD_inj {w : List ℕ} (hw : w.Nodup) {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    (h : w.getD i 0 = w.getD j 0) : i = j := by
  have := congrArg (fun x => w.idxOf x) h
  rwa [apIdx_getD hw hi, apIdx_getD hw hj] at this

/-! Part 2: successor along a cycle word -/

theorem apNxt_getD {w : List ℕ} (hw : w.Nodup) (hpos : 0 < w.length) {i : ℕ} (hi : i < w.length) :
    apNxt w (w.getD i 0) = w.getD ((i + 1) % w.length) 0 := by
  unfold apNxt; rw [apIdx_getD hw hi]

/-- iterating the successor from position `i`, staying before the wrap -/
theorem apNxt_iter {w : List ℕ} (hw : w.Nodup) (hpos : 0 < w.length) :
    ∀ t i : ℕ, i + t < w.length → (apNxt w)^[t] (w.getD i 0) = w.getD (i + t) 0 := by
  intro t
  induction t with
  | zero => intro i hi; simp
  | succ t ih =>
    intro i hi
    rw [Function.iterate_succ_apply', ih i (by omega), apNxt_getD hw hpos (by omega)]
    have : (i + t + 1) % w.length = i + t + 1 := Nat.mod_eq_of_lt (by omega)
    rw [this]
    congr 1

theorem apIdx_zero {w : List ℕ} (hw : w.Nodup) (h1 : w.getD 0 0 = 1) (hpos : 0 < w.length) :
    w.idxOf 1 = 0 := by
  rw [← h1]; exact apIdx_getD hw hpos

theorem apCW_one {n : ℕ} {w : List ℕ} (hc : apCyc n w) : ∀ i : ℕ, i < n →
    (apCW (apOne w)).getD i 0 = w.getD i 0 := by
  obtain ⟨hlen, hperm, h1⟩ := hc
  have hw := apNodup hperm
  have hpos : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · exfalso
      have : w = [] := List.length_eq_zero_iff.mp h
      rw [this] at h1; simp at h1
    · exact h
  have hlen1 : (apOne w).length = w.length := by simp [apOne]
  have hone : ∀ x, 1 ≤ x → x ≤ n → apNxt w x = (apOne w).getD (x - 1) 0 := by
    intro x hx1 hx2
    have hmem : x ∈ w := (apMem hperm x).mpr ⟨hx1, hx2⟩
    unfold apOne
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show x - 1 < w.length by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1; omega
  have hstep : ∀ x, (fun x => (apOne w).getD (x - 1) 0) x = if 1 ≤ x ∧ x ≤ n then apNxt w x else
      (apOne w).getD (x - 1) 0 := by
    intro x
    split_ifs with h
    · exact (hone x h.1 h.2).symm
    · rfl
  -- key invariant: within range the iterate equals iterated successor
  have key : ∀ i : ℕ, i < n → ((fun x => (apOne w).getD (x - 1) 0)^[i]) 1 = (apNxt w)^[i] 1 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      have hmem : (apNxt w)^[i] 1 ∈ w := by
        have e : (apNxt w)^[i] (w.getD 0 0) = w.getD (0 + i) 0 :=
          apNxt_iter hw hpos i 0 (by omega)
        rw [h1] at e
        rw [e]; exact apGetD_mem (by omega)
      have hb := (apMem hperm _).mp hmem
      show (apOne w).getD ((apNxt w)^[i] 1 - 1) 0 = apNxt w ((apNxt w)^[i] 1)
      rw [← hone _ hb.1 hb.2]
  intro i hi
  rw [apCW_getD _ i (by omega)]
  rw [key i hi]
  have e : (apNxt w)^[i] (w.getD 0 0) = w.getD (0 + i) 0 := apNxt_iter hw hpos i 0 (by omega)
  rw [h1] at e
  rw [e]; simp

theorem apCW_one_eq {n : ℕ} {w : List ℕ} (hc : apCyc n w) : apCW (apOne w) = w := by
  apply List.ext_getElem
  · rw [apCW_len]; simp [apOne, hc.1]
  · intro i h1 h2
    have hi : i < n := by have := h1; rw [apCW_len] at this; simp [apOne] at this; have := hc.1; omega
    have := apCW_one hc i hi
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
    exact this
theorem apOne_len (w : List ℕ) : (apOne w).length = w.length := by simp [apOne]

theorem apOne_getD {w : List ℕ} {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ w.length) :
    (apOne w).getD (x - 1) 0 = apNxt w x := by
  unfold apOne
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show x - 1 < w.length by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1; omega

theorem apNxt_mem {n : ℕ} {w : List ℕ} (hperm : w.Perm (List.range' 1 n)) {y : ℕ}
    (hy : y ∈ w) : apNxt w y ∈ w := by
  unfold apNxt
  apply apGetD_mem
  apply Nat.mod_lt
  have := List.idxOf_lt_length_of_mem hy
  omega

theorem apNxt_inj {n : ℕ} {w : List ℕ} (hperm : w.Perm (List.range' 1 n))
    (hpos : 0 < w.length) {y z : ℕ} (hy : y ∈ w) (hz : z ∈ w)
    (h : apNxt w y = apNxt w z) : y = z := by
  have hw := apNodup hperm
  have key : ∀ y, y ∈ w → w.idxOf (apNxt w y) = (w.idxOf y + 1) % w.length := by
    intro y hy
    unfold apNxt
    apply apIdx_getD hw
    exact Nat.mod_lt _ hpos
  have k1 := key y hy
  have k2 := key z hz
  rw [h] at k1; rw [k2] at k1
  have a1 := List.idxOf_lt_length_of_mem hy
  have a2 := List.idxOf_lt_length_of_mem hz
  have hm : w.idxOf y + 1 ≡ w.idxOf z + 1 [MOD w.length] := k1.symm
  have hm2 : w.idxOf y ≡ w.idxOf z [MOD w.length] := Nat.ModEq.add_right_cancel' 1 hm
  have he := hm2.eq_of_lt_of_lt a1 a2
  have e3 : w.getD (w.idxOf y) 0 = w.getD (w.idxOf z) 0 := by rw [he]
  rwa [apGetD_idx hy, apGetD_idx hz] at e3

theorem apOne_mem {n : ℕ} {w : List ℕ} (hc : apCyc n w) : (apOne w).Perm (List.range' 1 n) := by
  obtain ⟨hlen, hperm, hst⟩ := hc
  have hw := apNodup hperm
  have hpos : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · exfalso
      have : w = [] := List.length_eq_zero_iff.mp h
      rw [this] at hst; simp at hst
    · exact h
  have hnd : (apOne w).Nodup := by
    unfold apOne
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    have mx : x + 1 ∈ w := (apMem hperm _).mpr ⟨by omega, by omega⟩
    have my : y + 1 ∈ w := (apMem hperm _).mpr ⟨by omega, by omega⟩
    have := apNxt_inj hperm hpos mx my hxy
    omega
  rw [List.perm_ext_iff_of_nodup hnd (List.nodup_range' 1)]
  intro x
  rw [apMemRange]
  constructor
  · intro hm
    unfold apOne at hm
    obtain ⟨i, hi, hie⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hi
    rw [← hie]
    have := apNxt_mem hperm ((apMem hperm (i+1)).mpr ⟨by omega, by omega⟩)
    exact (apMem hperm _).mp this
  · rintro ⟨hx1, hx2⟩
    have hxm : x ∈ w := (apMem hperm x).mpr ⟨hx1, hx2⟩
    set k := w.idxOf x with hk
    have hklt : k < w.length := List.idxOf_lt_length_of_mem hxm
    unfold apOne
    by_cases hk0 : k = 0
    · have hx1' : x = 1 := by
        have := apGetD_idx hxm
        rw [← hk, hk0] at this
        rw [← this]; exact hst
      have hlast : w.length - 1 < w.length := by omega
      have hpred := apGetD_mem hlast
      have hb := (apMem hperm _).mp hpred
      apply List.mem_map.mpr
      refine ⟨w.getD (w.length - 1) 0 - 1, List.mem_range.mpr (by omega), ?_⟩
      have e1 : w.getD (w.length - 1) 0 - 1 + 1 = w.getD (w.length - 1) 0 := by omega
      rw [e1, apNxt_getD hw hpos hlast]
      have : (w.length - 1 + 1) % w.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [this, hst, hx1']
    · have hpred : k - 1 < w.length := by omega
      have hm := apGetD_mem hpred
      have hb := (apMem hperm _).mp hm
      apply List.mem_map.mpr
      refine ⟨w.getD (k - 1) 0 - 1, List.mem_range.mpr (by omega), ?_⟩
      have e1 : w.getD (k - 1) 0 - 1 + 1 = w.getD (k - 1) 0 := by omega
      rw [e1, apNxt_getD hw hpos hpred]
      have : (k - 1 + 1) % w.length = k := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hklt]
      rw [this, hk, apGetD_idx hxm]
/-! Part 3: recovering one-line form from the cycle word -/

theorem apCyc_of {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hw : (apCW p).Perm (List.range' 1 n)) (hn : 1 ≤ n) : apCyc n (apCW p) := by
  refine ⟨by rw [apCW_len]; exact apLen hp, hw, ?_⟩
  apply apCW_zero
  rw [apLen hp]; omega

def apF (p : List ℕ) (x : ℕ) : ℕ := p.getD (x - 1) 0

theorem apF_mem {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ n) : 1 ≤ apF p x ∧ apF p x ≤ n := by
  have hpl : p.length = n := apLen hp
  have : apF p x ∈ p := by
    unfold apF
    exact apGetD_mem (by omega)
  exact (apMem hp _).mp this

theorem apF_inj {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) {x y : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ n) (hy1 : 1 ≤ y) (hy2 : y ≤ n)
    (h : apF p x = apF p y) : x = y := by
  have hpl : p.length = n := apLen hp
  unfold apF at h
  have := apGetD_inj (apNodup hp) (i := x - 1) (j := y - 1) (by omega) (by omega) h
  omega

theorem apFiter_mem {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) (hn : 1 ≤ n) :
    ∀ t : ℕ, 1 ≤ (apF p)^[t] 1 ∧ (apF p)^[t] 1 ≤ n := by
  intro t
  induction t with
  | zero => simp; omega
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact apF_mem hp ih.1 ih.2

theorem apCW_getD_iter (p : List ℕ) (i : ℕ) (hi : i < p.length) :
    (apCW p).getD i 0 = (apF p)^[i] 1 := apCW_getD p i hi

theorem apFiter_inj {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) (hn : 1 ≤ n) :
    ∀ t a b : ℕ, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n →
      (apF p)^[t] a = (apF p)^[t] b → a = b := by
  intro t
  induction t with
  | zero => intro a b _ _ _ _ h; simpa using h
  | succ t ih =>
    intro a b ha1 ha2 hb1 hb2 h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    have fa := apF_mem hp ha1 ha2
    have fb := apF_mem hp hb1 hb2
    have := ih _ _ fa.1 fa.2 fb.1 fb.2 h
    exact apF_inj hp ha1 ha2 hb1 hb2 this

theorem apF_period {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hw : (apCW p).Perm (List.range' 1 n)) (hn : 1 ≤ n) : (apF p)^[n] 1 = 1 := by
  have hpl : p.length = n := apLen hp
  have hmem := apFiter_mem hp hn n
  have hin : (apF p)^[n] 1 ∈ apCW p := (apMem hw _).mpr hmem
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hin
  have hjn : j < n := by rw [apCW_len, hpl] at hj; exact hj
  have hje' : (apCW p).getD j 0 = (apF p)^[n] 1 := by
    rw [List.getD_eq_getElem _ _ hj]; exact hje
  rw [apCW_getD_iter p j (by omega)] at hje'
  by_cases hj0 : j = 0
  · rw [hj0] at hje'; simpa using hje'.symm
  · exfalso
    have hsplit : (apF p)^[n] 1 = (apF p)^[n - j] ((apF p)^[j] 1) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [hsplit] at hje'
    have mj := apFiter_mem hp hn j
    have hfix : (apF p)^[n - j] 1 = 1 := by
      apply apFiter_inj hp hn j
      · exact (apFiter_mem hp hn (n - j)).1
      · exact (apFiter_mem hp hn (n - j)).2
      · omega
      · omega
      · calc (apF p)^[j] ((apF p)^[n - j] 1) = (apF p)^[j + (n - j)] 1 := (Function.iterate_add_apply _ _ _ _).symm
          _ = (apF p)^[n] 1 := by rw [show j + (n - j) = n by omega]
          _ = (apF p)^[n - j] ((apF p)^[j] 1) := hsplit
          _ = (apF p)^[j] 1 := hje'.symm
    have hlt : n - j < n := by omega
    have hpos : 1 ≤ n - j := by omega
    have e : (apCW p).getD (n - j) 0 = 1 := by
      rw [apCW_getD_iter p (n - j) (by omega)]; exact hfix
    have e0 : (apCW p).getD 0 0 = 1 := apCW_zero p (by omega)
    have := apGetD_inj (apNodup hw) (i := n - j) (j := 0) (by rw [apCW_len, hpl]; omega)
      (by rw [apCW_len, hpl]; omega) (by rw [e, e0])
    omega

theorem apOne_CW {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n))
    (hw : (apCW p).Perm (List.range' 1 n)) (hn : 1 ≤ n) : apOne (apCW p) = p := by
  have hc := apCyc_of hp hw hn
  have hpl : p.length = n := apLen hp
  have hwl : (apCW p).length = n := hc.1
  apply List.ext_getElem
  · rw [apOne_len, hwl, hpl]
  · intro i h1 h2
    have hi : i < n := by omega
    have hxm : i + 1 ∈ apCW p := (apMem hw _).mpr ⟨by omega, by omega⟩
    set k := (apCW p).idxOf (i + 1) with hk
    have hklt : k < n := by have := List.idxOf_lt_length_of_mem hxm; omega
    have hval : (apCW p).getD k 0 = i + 1 := apGetD_idx hxm
    have hL : (apOne (apCW p))[i] = apNxt (apCW p) (i + 1) := by
      rw [← List.getD_eq_getElem (d := 0)]
      have := apOne_getD (w := apCW p) (x := i + 1) (by omega) (by omega)
      rwa [Nat.add_sub_cancel] at this
    rw [hL]
    unfold apNxt
    rw [← hk]
    by_cases hkn : k + 1 < n
    · have hmod : (k + 1) % (apCW p).length = k + 1 := by
        rw [hwl]; exact Nat.mod_eq_of_lt hkn
      rw [hmod]
      have hs := apCW_succ p k (by omega)
      change (apCW p).getD (k + 1) 0 = _
      rw [hs, hval, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem _ _ h2]
    · have hke : k + 1 = n := by omega
      have hmod : (k + 1) % (apCW p).length = 0 := by
        rw [hke, hwl, Nat.mod_self]
      rw [hmod, hc.2.2]
      -- p[i] = apF p (i+1) = f (cw[k]) = cw next = f^[k+1] 1 = f^[n] 1 = 1
      have hper := apF_period hp hw hn
      have : p[i] = apF p (i + 1) := by
        unfold apF; rw [Nat.add_sub_cancel]; rw [List.getD_eq_getElem _ _ h2]
      rw [this, ← hval]
      rw [apCW_getD_iter p k (by omega)]
      have e2 : (apF p)^[k+1] 1 = (apF p) ((apF p)^[k] 1) := Function.iterate_succ_apply' _ _ _
      rw [hke, hper] at e2
      exact e2

/-! Part 4: the counted set in cycle-word form -/

theorem apRotOK_iff (w : List ℕ) :
    apRotOK w ↔ ∀ r : Fin w.length, ¬ archerPellContains1324 (w.rotate r.val) := by
  constructor
  · intro h r; exact h r.val
  · intro h r
    by_cases h0 : w.length = 0
    · have : w = [] := List.length_eq_zero_iff.mp h0
      subst this
      intro hc
      obtain ⟨a, _⟩ := hc
      exact Fin.elim0 a
    · have hpos : 0 < w.length := Nat.pos_of_ne_zero h0
      have := h ⟨r % w.length, Nat.mod_lt _ hpos⟩
      rwa [List.rotate_mod] at this

theorem apTarget_ncard (n : ℕ) (hn : 1 ≤ n) :
    (archerPellCyclicAvoiders n).ncard = apCnt n := by
  unfold apCnt
  symm
  apply Set.ncard_congr (fun w _ => apOne w)
  · intro w hw
    obtain ⟨hc, h2431, hrot⟩ := hw
    refine ⟨apOne_mem hc, ?_, h2431, ?_⟩
    · show (apCW (apOne w)).Perm (List.range' 1 n)
      rw [apCW_one_eq hc]; exact hc.2.1
    · show ∀ r : Fin n, ¬ archerPellContains1324 ((apCW (apOne w)).rotate r.val)
      rw [apCW_one_eq hc]
      intro r
      exact hrot r.val
  · intro a b ha hb hab
    have := congrArg apCW hab
    rwa [apCW_one_eq ha.1, apCW_one_eq hb.1] at this
  · intro p hp
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    have hc := apCyc_of hp1 hp2 hn
    refine ⟨apCW p, ⟨hc, ?_, ?_⟩, apOne_CW hp1 hp2 hn⟩
    · rw [apOne_CW hp1 hp2 hn]; exact hp3
    · intro r
      have := hp4 ⟨r % n, Nat.mod_lt _ (by omega)⟩
      have hl : (apCW p).length = n := hc.1
      have e : (apCW p).rotate r = (apCW p).rotate (r % n) := by
        rw [← hl]; exact (List.rotate_mod _ _).symm
      rw [e]
      exact this

/-! Part 5: pattern occurrences via natural-number indices -/

theorem apGet_getD {w : List ℕ} (i : Fin w.length) : w.get i = w.getD i.val 0 := by
  rw [List.getD_eq_getElem _ _ i.2]; rfl

theorem apRot_len (w : List ℕ) (r : ℕ) : (w.rotate r).length = w.length := List.length_rotate _ _

theorem apRot_getD {w : List ℕ} (r k : ℕ) (hk : k < w.length) :
    (w.rotate r).getD k 0 = w.getD ((k + r) % w.length) 0 := by
  have hk' : k < (w.rotate r).length := by rw [apRot_len]; exact hk
  rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  exact List.getElem_rotate w r k hk'

theorem apC1324_of {w : List ℕ} {a b c d : ℕ} (ha : a < b) (hb : b < c) (hc : c < d)
    (hd : d < w.length) (h1 : w.getD a 0 < w.getD c 0) (h2 : w.getD c 0 < w.getD b 0)
    (h3 : w.getD b 0 < w.getD d 0) : archerPellContains1324 w := by
  refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, hd⟩, ha, hb, hc, ?_, ?_, ?_⟩
  · rw [apGet_getD, apGet_getD]; exact h1
  · rw [apGet_getD, apGet_getD]; exact h2
  · rw [apGet_getD, apGet_getD]; exact h3

theorem apC2431_of {w : List ℕ} {a b c d : ℕ} (ha : a < b) (hb : b < c) (hc : c < d)
    (hd : d < w.length) (h1 : w.getD d 0 < w.getD a 0) (h2 : w.getD a 0 < w.getD c 0)
    (h3 : w.getD c 0 < w.getD b 0) : archerPellContains2431 w := by
  refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, ⟨d, hd⟩, ha, hb, hc, ?_, ?_, ?_⟩
  · rw [apGet_getD, apGet_getD]; exact h1
  · rw [apGet_getD, apGet_getD]; exact h2
  · rw [apGet_getD, apGet_getD]; exact h3


/-! Part 6: splitting the cycle word at the entry 2 -/

theorem apPos2_lt {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) : w.idxOf 2 < n := by
  have := List.idxOf_lt_length_of_mem ((apMem hc.2.1 2).mpr ⟨by omega, hn⟩)
  rwa [hc.1] at this

theorem apPos2_pos {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) : 1 ≤ w.idxOf 2 := by
  rcases Nat.eq_zero_or_pos (w.idxOf 2) with h | h
  · exfalso
    have hm : 2 ∈ w := (apMem hc.2.1 2).mpr ⟨by omega, hn⟩
    have := apGetD_idx hm
    rw [h, hc.2.2] at this
    omega
  · exact h

theorem apGetD_two {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) :
    w.getD (w.idxOf 2) 0 = 2 :=
  apGetD_idx ((apMem hc.2.1 2).mpr ⟨by omega, hn⟩)

theorem apNe_nil {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 1 ≤ n) : w ≠ [] := by
  intro h; have := hc.1; rw [h] at this; simp at this; omega

theorem apHead {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hne : w ≠ []) : w.head hne = 1 := by
  have := hc.2.2
  cases w with
  | nil => exact absurd rfl hne
  | cons a t => simpa using this

theorem apSplit {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) :
    w = 1 :: (apMid w ++ 2 :: apTail w) := by
  have hlen := hc.1
  have hk := apPos2_lt hc hn
  have hk1 := apPos2_pos hc hn
  have hne := apNe_nil hc (by omega)
  have hidx : (w.drop 1).idxOf 2 = w.idxOf 2 - 1 := by
    rw [List.drop_one]
    apply List.idxOf_tail_of_head_ne hne
    rw [apHead hc hne]; omega
  have hdt : w.drop 1 = w.tail := List.drop_one
  have hlen1 : (w.drop 1).length = n - 1 := by rw [hdt, List.length_tail, hlen]
  have hsplit := List.take_append_drop ((w.drop 1).idxOf 2) (w.drop 1)
  have hlt : (w.drop 1).idxOf 2 < (w.drop 1).length := by rw [hidx, hlen1]; omega
  have hdrop := List.drop_eq_getElem_cons hlt
  have hval : (w.drop 1)[(w.drop 1).idxOf 2] = 2 := List.getElem_idxOf hlt
  have htail : w = 1 :: w.tail := by
    have h := List.cons_head?_tail (l := w) (a := 1) (by
      cases w with
      | nil => exact absurd rfl hne
      | cons a t => simp only [List.head?_cons, Option.mem_def, Option.some.injEq]; exact apHead hc hne)
    exact h.symm
  have hmid : apMid w = (w.drop 1).take ((w.drop 1).idxOf 2) := rfl
  have htl : apTail w = (w.drop 1).drop ((w.drop 1).idxOf 2 + 1) := rfl
  have e : w.tail = apMid w ++ 2 :: apTail w := by
    rw [hmid, htl, ← hdt]
    conv_lhs => rw [← hsplit]
    rw [hdrop, hval]
  rw [e] at htail
  exact htail


/-! Part 7: index access in the split word -/

theorem apGetD_cons_zero (a : ℕ) (l : List ℕ) : (a :: l).getD 0 0 = a := rfl

theorem apGetD_cons_succ (a : ℕ) (l : List ℕ) (i : ℕ) : (a :: l).getD (i + 1) 0 = l.getD i 0 := rfl

theorem apGetD_cat_left {l1 l2 : List ℕ} {i : ℕ} (h : i < l1.length) :
    (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h]
  exact List.getElem_append_left h

theorem apGetD_cat_right {l1 l2 : List ℕ} {i : ℕ} (h : l1.length ≤ i) (h2 : i < l1.length + l2.length) :
    (l1 ++ l2).getD i 0 = l2.getD (i - l1.length) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
  rw [List.getElem_append_right h]

theorem apSplit_len {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) :
    (apMid w).length + (apTail w).length + 2 = n := by
  have h := congrArg List.length (apSplit hc hn)
  simp only [List.length_cons, List.length_append] at h
  have := hc.1
  omega

theorem apGetD_mid {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {i : ℕ}
    (hi : i < (apMid w).length) : w.getD (1 + i) 0 = (apMid w).getD i 0 := by
  have e := congrArg (fun l => l.getD (1 + i) 0) (apSplit hc hn)
  skip
  rw [e, show 1 + i = i + 1 by omega, apGetD_cons_succ]
  exact apGetD_cat_left hi

theorem apGetD_pos2 {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) :
    w.getD (1 + (apMid w).length) 0 = 2 := by
  have e := congrArg (fun l => l.getD (1 + (apMid w).length) 0) (apSplit hc hn)
  skip
  rw [e, show 1 + (apMid w).length = (apMid w).length + 1 by omega, apGetD_cons_succ]
  rw [apGetD_cat_right (le_refl _) (by simp)]
  simp

theorem apGetD_tail {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {i : ℕ}
    (hi : i < (apTail w).length) :
    w.getD (2 + (apMid w).length + i) 0 = (apTail w).getD i 0 := by
  have e := congrArg (fun l => l.getD (2 + (apMid w).length + i) 0) (apSplit hc hn)
  skip
  rw [e, show 2 + (apMid w).length + i = (1 + (apMid w).length + i) + 1 by omega, apGetD_cons_succ]
  rw [apGetD_cat_right (by omega) (by simp; omega)]
  have e2 : 1 + (apMid w).length + i - (apMid w).length = i + 1 := by omega
  rw [e2]
  rfl

theorem apSplit_idx {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) :
    w.idxOf 2 = (apMid w).length + 1 := by
  have hnd : w.Nodup := apNodup hc.2.1
  have hnotmid : 2 ∉ apMid w := by
    intro hmem
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hmem
    have hv : w.getD (1 + i) 0 = 2 := by
      rw [apGetD_mid hc hn hi, List.getD_eq_getElem _ _ hi, hxi]
    have e : w.getD (1 + i) 0 = w.getD (1 + (apMid w).length) 0 := by
      rw [hv, apGetD_pos2 hc hn]
    have hlen := apSplit_len hc hn
    have hwl := hc.1
    have := apGetD_inj hnd (by omega) (by omega) e
    omega
  have e := congrArg (fun l => l.idxOf 2) (apSplit hc hn)
  skip
  rw [e]
  have h2n : (2 : ℕ) ≠ 1 := by omega
  rw [List.idxOf_cons_ne _ (Ne.symm h2n), List.idxOf_append_of_notMem hnotmid]
  simp

theorem apGetD_zero1 {n : ℕ} {w : List ℕ} (hc : apCyc n w) : w.getD 0 0 = 1 := hc.2.2

theorem apMid_mem {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {x : ℕ} (hx : x ∈ apMid w) :
    3 ≤ x ∧ x ≤ n := by
  have hxw : x ∈ w := by rw [apSplit hc hn]; simp [hx]
  have hb := (apMem hc.2.1 x).mp hxw
  have hnd : w.Nodup := apNodup hc.2.1
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  have hxv : (apMid w).getD i 0 = x := by rw [List.getD_eq_getElem _ _ hi, hxi]
  have hv := apGetD_mid hc hn hi
  rw [hxv] at hv
  have hlen := apSplit_len hc hn
  have hwl := hc.1
  have hne1 : x ≠ 1 := by
    intro h
    have e : w.getD (1 + i) 0 = w.getD 0 0 := by rw [hv, h, hc.2.2]
    have := apGetD_inj hnd (by omega) (by omega) e
    omega
  have hne2 : x ≠ 2 := by
    intro h
    have e : w.getD (1 + i) 0 = w.getD (1 + (apMid w).length) 0 := by
      rw [hv, h, apGetD_pos2 hc hn]
    have := apGetD_inj hnd (by omega) (by omega) e
    omega
  omega

theorem apTail_mem {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {x : ℕ} (hx : x ∈ apTail w) :
    3 ≤ x ∧ x ≤ n := by
  have hxw : x ∈ w := by rw [apSplit hc hn]; simp [hx]
  have hb := (apMem hc.2.1 x).mp hxw
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  have hxv : (apTail w).getD i 0 = x := by rw [List.getD_eq_getElem _ _ hi, hxi]
  have hv := apGetD_tail hc hn hi
  rw [hxv] at hv
  have hnd : w.Nodup := apNodup hc.2.1
  have hlen := apSplit_len hc hn
  have hwl := hc.1
  have hne1 : x ≠ 1 := by
    intro h
    have e : w.getD (2 + (apMid w).length + i) 0 = w.getD 0 0 := by rw [hv, h, hc.2.2]
    have := apGetD_inj hnd (by omega) (by omega) e
    omega
  have hne2 : x ≠ 2 := by
    intro h
    have e : w.getD (2 + (apMid w).length + i) 0 = w.getD (1 + (apMid w).length) 0 := by
      rw [hv, h, apGetD_pos2 hc hn]
    have := apGetD_inj hnd (by omega) (by omega) e
    omega
  omega

/-! Part 8: structure (Fact 2.1) -/

theorem apRot0_1324 {w : List ℕ} (hr : apRotOK w) : ¬ archerPellContains1324 w := by
  have := hr 0; rwa [List.rotate_zero] at this

theorem apMidTail_lt {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    {a b : ℕ} (ha : a ∈ apMid w) (hb : b ∈ apTail w) : b < a := by
  have hnd : w.Nodup := apNodup hc.2.1
  have hlen := apSplit_len hc hn
  have hwl := hc.1
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hb
  have hav : w.getD (1 + i) 0 = a := by rw [apGetD_mid hc hn hi, List.getD_eq_getElem _ _ hi, hia]
  have hbv : w.getD (2 + (apMid w).length + j) 0 = b := by
    rw [apGetD_tail hc hn hj, List.getD_eq_getElem _ _ hj, hjb]
  have ha3 := (apMid_mem hc hn ha).1
  have hb3 := (apTail_mem hc hn hb).1
  by_contra hcon
  push Not at hcon
  have hne : a ≠ b := by
    intro h
    have e : w.getD (1 + i) 0 = w.getD (2 + (apMid w).length + j) 0 := by rw [hav, hbv, h]
    have := apGetD_inj hnd (by omega) (by omega) e
    omega
  have hlt : a < b := by omega
  apply apRot0_1324 hr
  apply apC1324_of (a := 0) (b := 1 + i) (c := 1 + (apMid w).length)
    (d := 2 + (apMid w).length + j) (by omega) (by omega) (by omega) (by omega)
  · rw [hc.2.2, apGetD_pos2 hc hn]; omega
  · rw [apGetD_pos2 hc hn, hav]; omega
  · rw [hav, hbv]; omega

theorem apMid_ne_nil_head {w : List ℕ} (h : apMid w ≠ []) : w.getD 1 0 = (apMid w).getD 0 0 ∧
    0 < (apMid w).length := by
  have hpos : 0 < (apMid w).length := List.length_pos_of_ne_nil h
  refine ⟨?_, hpos⟩
  show w.getD 1 0 = ((w.drop 1).take ((w.drop 1).idxOf 2)).getD 0 0
  have e1 : w.getD 1 0 = (w.drop 1).getD 0 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have htake : 0 < ((w.drop 1).take ((w.drop 1).idxOf 2)).length := hpos
  rw [e1, List.getD_eq_getElem _ _ (by rw [List.length_take] at htake; omega),
    List.getD_eq_getElem _ _ htake, List.getElem_take]

theorem apTail_sorted {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) : ∀ i j : ℕ, i < j → j < (apTail w).length →
      (apTail w).getD i 0 < (apTail w).getD j 0 := by
  intro i j hij hj
  obtain ⟨hc2, hml⟩ := apMid_ne_nil_head hmid
  have hlen := apSplit_len hc hn
  have hwl := hc.1
  have hnd : w.Nodup := apNodup hc.2.1
  -- c2 is in mid
  have hc2mem : (apMid w).getD 0 0 ∈ apMid w := apGetD_mem hml
  have hlast : (apMid w).getD ((apMid w).length - 1) 0 ∈ apMid w := apGetD_mem (by omega)
  have hbig : ∀ x ∈ apTail w, x < (apMid w).getD ((apMid w).length - 1) 0 :=
    fun x hx => apMidTail_lt hc hn hr hlast hx
  have hti : (apTail w).getD i 0 ∈ apTail w := apGetD_mem (by omega)
  have htj : (apTail w).getD j 0 ∈ apTail w := apGetD_mem hj
  have hi3 := (apTail_mem hc hn hti).1
  have hj3 := (apTail_mem hc hn htj).1
  have hvi : w.getD (2 + (apMid w).length + i) 0 = (apTail w).getD i 0 := apGetD_tail hc hn (by omega)
  have hvj : w.getD (2 + (apMid w).length + j) 0 = (apTail w).getD j 0 := apGetD_tail hc hn hj
  by_contra hcon
  push Not at hcon
  have hne : (apTail w).getD i 0 ≠ (apTail w).getD j 0 := by
    intro h
    have e : w.getD (2 + (apMid w).length + i) 0 = w.getD (2 + (apMid w).length + j) 0 := by
      rw [hvi, hvj, h]
    have := apGetD_inj hnd (by omega) (by omega) e
    omega
  have hgt : (apTail w).getD j 0 < (apTail w).getD i 0 := by omega
  -- rotation by k+1 = 1 + mid.length, starting at 2
  have hk : 1 + (apMid w).length < n := by omega
  apply hr (1 + (apMid w).length)
  have hrl : (w.rotate (1 + (apMid w).length)).length = n := by rw [apRot_len, hwl]
  -- positions in rotated word: 0 -> 2; 1+i -> tail i; 1+j -> tail j; n-1 -> c2
  have r0 : (w.rotate (1 + (apMid w).length)).getD 0 0 = 2 := by
    rw [apRot_getD _ _ (by omega), Nat.zero_add, hwl, Nat.mod_eq_of_lt hk, apGetD_pos2 hc hn]
  have ri : (w.rotate (1 + (apMid w).length)).getD (1 + i) 0 = (apTail w).getD i 0 := by
    rw [apRot_getD _ _ (by omega)]
    have e : (1 + i + (1 + (apMid w).length)) % w.length = 2 + (apMid w).length + i := by
      rw [hwl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [e, hvi]
  have rj : (w.rotate (1 + (apMid w).length)).getD (1 + j) 0 = (apTail w).getD j 0 := by
    rw [apRot_getD _ _ (by omega)]
    have e : (1 + j + (1 + (apMid w).length)) % w.length = 2 + (apMid w).length + j := by
      rw [hwl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [e, hvj]
  have rl : (w.rotate (1 + (apMid w).length)).getD (n - 1) 0 = (apMid w).getD ((apMid w).length - 1) 0 := by
    rw [apRot_getD _ _ (by omega)]
    have e : (n - 1 + (1 + (apMid w).length)) % w.length = (apMid w).length := by
      rw [hwl, show n - 1 + (1 + (apMid w).length) = n + (apMid w).length by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    have : w.getD (apMid w).length 0 = w.getD (1 + ((apMid w).length - 1)) 0 := by
      congr 1; omega
    rw [this, apGetD_mid hc hn (by omega)]
  apply apC1324_of (a := 0) (b := 1 + i) (c := 1 + j) (d := n - 1) (by omega) (by omega) (by omega)
    (by omega)
  · rw [r0, rj]; omega
  · rw [rj, ri]; omega
  · rw [ri, rl]; exact hbig _ hti

/-! Part 9: the tail is an initial segment when the middle block is nonempty -/

theorem apSplit_nodup {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) :
    (1 :: (apMid w ++ 2 :: apTail w)).Nodup := by
  have := apNodup hc.2.1
  rwa [apSplit hc hn] at this

theorem apMem_split {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {x : ℕ} :
    x ∈ w ↔ x = 1 ∨ x ∈ apMid w ∨ x = 2 ∨ x ∈ apTail w := by
  conv_lhs => rw [apSplit hc hn]
  simp

theorem apCover {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {x : ℕ}
    (h3 : 3 ≤ x) (hxn : x ≤ n) : x ∈ apMid w ∨ x ∈ apTail w := by
  have hx : x ∈ w := (apMem hc.2.1 x).mpr ⟨by omega, hxn⟩
  rcases (apMem_split hc hn).mp hx with h | h | h | h
  · omega
  · exact Or.inl h
  · omega
  · exact Or.inr h

theorem apMid_notMem_tail {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {x : ℕ}
    (hx : x ∈ apMid w) : x ∉ apTail w := by
  have hnd := apSplit_nodup hc hn
  intro ht
  rw [List.nodup_cons] at hnd
  obtain ⟨_, hnd⟩ := hnd
  rw [List.nodup_append] at hnd
  obtain ⟨_, _, hdisj⟩ := hnd
  exact hdisj x hx x (by simp [ht]) rfl

theorem apTail_nodup {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) : (apTail w).Nodup := by
  have hnd := apSplit_nodup hc hn
  rw [List.nodup_cons] at hnd
  obtain ⟨_, hnd⟩ := hnd
  rw [List.nodup_append] at hnd
  exact (List.nodup_cons.mp hnd.2.1).2

theorem apMid_nodup {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) : (apMid w).Nodup := by
  have hnd := apSplit_nodup hc hn
  rw [List.nodup_cons] at hnd
  obtain ⟨_, hnd⟩ := hnd
  exact (List.nodup_append.mp hnd).1

theorem apTail_form {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) :
    apTail w = List.range' 3 (apTail w).length := by
  -- every tail entry is ≤ 2 + (apTail w).length
  have hub : ∀ x ∈ apTail w, x ≤ 2 + (apTail w).length := by
    intro x hx
    have hxtail0 := hx
    by_contra hcon
    push Not at hcon
    -- some y in [3, 2+(apTail w).length] is not in tail, hence in mid, but y ≤ 2+(apTail w).length < x and x in tail
    have hsub : (apTail w).toFinset ⊆ (Finset.Icc 3 n) := by
      intro y hy
      rw [List.mem_toFinset] at hy
      have := apTail_mem hc hn hy
      exact Finset.mem_Icc.mpr this
    have hcard : (apTail w).toFinset.card = (apTail w).length := by
      rw [List.toFinset_card_of_nodup (apTail_nodup hc hn)]
    have hnotsub : ¬ (apTail w).toFinset ⊆ Finset.Icc 3 (2 + (apTail w).length) := by
      intro hs
      have hx' : x ∈ (apTail w).toFinset := List.mem_toFinset.mpr hxtail0
      have := Finset.mem_Icc.mp (hs hx')
      omega
    -- find y in Icc 3 (2+(apTail w).length) not in tail
    have hex : ∃ y ∈ Finset.Icc 3 (2 + (apTail w).length), y ∉ (apTail w).toFinset := by
      by_contra hall
      push Not at hall
      apply hnotsub
      intro y hy
      -- y in tail, y ≤ n, but need y ≤ 2+(apTail w).length
      have hyb := Finset.mem_Icc.mp (hsub hy)
      by_contra hy2
      -- y ≥ 3+(apTail w).length
      have hyge : 3 + (apTail w).length ≤ y := by
        have : ¬ y ≤ 2 + (apTail w).length := fun h => hy2 (Finset.mem_Icc.mpr ⟨hyb.1, h⟩)
        omega
      -- count: tail ⊆ (Icc 3 n) \ {y}, and Icc 3 (2+(apTail w).length) ⊆ tail
      have hI : Finset.Icc 3 (2 + (apTail w).length) ⊆ (apTail w).toFinset := by
        intro z hz
        exact hall z hz
      have hIc : (Finset.Icc 3 (2 + (apTail w).length)).card = (apTail w).length := by rw [Nat.card_Icc]; omega
      have heq : Finset.Icc 3 (2 + (apTail w).length) = (apTail w).toFinset :=
        Finset.eq_of_subset_of_card_le hI (by omega)
      have : y ∈ Finset.Icc 3 (2 + (apTail w).length) := by rw [heq]; exact hy
      have := Finset.mem_Icc.mp this
      omega
    obtain ⟨y, hy, hyt⟩ := hex
    rw [List.mem_toFinset] at hyt
    have hyb := Finset.mem_Icc.mp hy
    have hxtail := hx
    have hxb := apTail_mem hc hn hx
    rcases apCover hc hn (x := y) hyb.1 (by omega) with hym | hytail
    · have := apMidTail_lt hc hn hr hym hxtail
      omega
    · exact hyt hytail
  have hmem : ∀ y, y ∈ apTail w ↔ y ∈ List.range' 3 (apTail w).length := by
    intro y
    constructor
    · intro hy
      have hb := apTail_mem hc hn hy
      have := hub y hy
      simp only [List.mem_range'_1]
      exact ⟨by omega, by omega⟩
    · intro hy
      simp only [List.mem_range'_1] at hy
      have hsl := apSplit_len hc hn
      rcases apCover hc hn (x := y) (by omega) (by omega) with hym | hyt
      · exfalso
        have hsub : (apTail w).toFinset ⊆ Finset.Icc 3 (1 + (apTail w).length) := by
          intro z hz
          rw [List.mem_toFinset] at hz
          have hzb := apTail_mem hc hn hz
          have hzy := apMidTail_lt hc hn hr hym hz
          have hzu := hub z hz
          have hyne : z ≠ y := by omega
          exact Finset.mem_Icc.mpr ⟨hzb.1, by omega⟩
        have hcard : (apTail w).toFinset.card = (apTail w).length :=
          List.toFinset_card_of_nodup (apTail_nodup hc hn)
        have := Finset.card_le_card hsub
        rw [hcard, Nat.card_Icc] at this
        omega
      · exact hyt
  have hperm : (apTail w).Perm (List.range' 3 (apTail w).length) :=
    (List.perm_ext_iff_of_nodup (apTail_nodup hc hn) List.nodup_range').mpr hmem
  have hs1 : (apTail w).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have := apTail_sorted hc hn hr hmid i j hij hj
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj] at this
    exact le_of_lt this
  exact hperm.eq_of_pairwise' hs1 List.pairwise_le_range'

/-! Part 10: positions of values and successors -/

theorem apPos_of_getD {w : List ℕ} (hnd : w.Nodup) {i x : ℕ} (hi : i < w.length)
    (h : w.getD i 0 = x) : w.idxOf x = i := by
  rw [← h]; exact apIdx_getD hnd hi

theorem apPos_one {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 1 ≤ n) : w.idxOf 1 = 0 :=
  apIdx_zero (apNodup hc.2.1) hc.2.2 (by have := hc.1; omega)

theorem apPos_mid {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {i : ℕ}
    (hi : i < (apMid w).length) : w.idxOf ((apMid w).getD i 0) = 1 + i :=
  apPos_of_getD (apNodup hc.2.1) (by have := apSplit_len hc hn; have := hc.1; omega)
    (apGetD_mid hc hn hi)

theorem apPos_tail {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {i : ℕ}
    (hi : i < (apTail w).length) :
    w.idxOf ((apTail w).getD i 0) = 2 + (apMid w).length + i :=
  apPos_of_getD (apNodup hc.2.1) (by have := apSplit_len hc hn; have := hc.1; omega)
    (apGetD_tail hc hn hi)

theorem apNxt_pos {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 1 ≤ n) {i : ℕ} (hi : i < n) :
    apNxt w (w.getD i 0) = w.getD ((i + 1) % n) 0 := by
  have h := apNxt_getD (apNodup hc.2.1) (by have := hc.1; omega) (i := i) (by have := hc.1; omega)
  rw [hc.1] at h
  exact h

/-- the shift: m = tail length + 1 -/
def apM (w : List ℕ) : ℕ := (apTail w).length + 1

/-- reduced cycle word -/
def apRed (w : List ℕ) : List ℕ := 1 :: (apMid w).map (fun x => x - apM w)

/-- expanded cycle word, with shift m -/
def apExp (m : ℕ) (v : List ℕ) : List ℕ :=
  1 :: (v.tail.map (fun x => x + m)) ++ 2 :: (List.range' 3 (m - 1))

theorem apRed_len (w : List ℕ) : (apRed w).length = (apMid w).length + 1 := by
  simp [apRed]

theorem apRed_getD_zero (w : List ℕ) : (apRed w).getD 0 0 = 1 := rfl

theorem apRed_getD_succ (w : List ℕ) (i : ℕ) :
    (apRed w).getD (i + 1) 0 = (apMid w).getD i 0 - apM w := by
  show ((apMid w).map (fun x => x - apM w)).getD i 0 = _
  by_cases hi : i < (apMid w).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    unfold apM; omega

theorem apTail_val {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {i : ℕ} (hi : i < (apTail w).length) :
    (apTail w).getD i 0 = 3 + i := by
  have h := apTail_form hc hn hr hmid
  have e : (apTail w).getD i 0 = (List.range' 3 (apTail w).length).getD i 0 := by rw [← h]
  rw [e, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [List.getElem_range']

theorem apMid_big {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {x : ℕ} (hx : x ∈ apMid w) : apM w + 2 ≤ x := by
  by_cases ht : (apTail w).length = 0
  · have hx3 := (apMid_mem hc hn hx).1
    unfold apM; omega
  · have hi : (apTail w).length - 1 < (apTail w).length := by omega
    have hval := apTail_val hc hn hr hmid hi
    have hmem : (apTail w).getD ((apTail w).length - 1) 0 ∈ apTail w := apGetD_mem hi
    have := apMidTail_lt hc hn hr hx hmem
    unfold apM
    omega

/-! Part 11: the reduced word is a cyclic word -/

theorem apMid_le {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hmid : apMid w ≠ []) :
    apM w + 1 + (apMid w).length = n := by
  have h := apSplit_len hc hn
  unfold apM
  omega

theorem apRed_entry_bounds {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {i : ℕ} (hi : i < (apMid w).length) :
    2 ≤ (apMid w).getD i 0 - apM w ∧ (apMid w).getD i 0 - apM w ≤ (apMid w).length + 1 := by
  have hmem : (apMid w).getD i 0 ∈ apMid w := apGetD_mem hi
  have h1 := apMid_big hc hn hr hmid hmem
  have h2 := (apMid_mem hc hn hmem).2
  have h3 := apMid_le hc hn hmid
  omega

theorem apRed_cyc {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) : apCyc ((apMid w).length + 1) (apRed w) := by
  have hlen := apRed_len w
  refine ⟨hlen, ?_, rfl⟩
  have hnd : (apRed w).Nodup := by
    rw [show apRed w = 1 :: (apMid w).map (fun x => x - apM w) from rfl, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
      have hb := apRed_entry_bounds hc hn hr hmid hi
      rw [List.getD_eq_getElem _ _ hi, hxi] at hb
      omega
    · apply List.Nodup.map_on _ (apMid_nodup hc hn)
      intro a ha b hb hab
      have ha' := apMid_big hc hn hr hmid ha
      have hb' := apMid_big hc hn hr hmid hb
      skip
      omega
  apply (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr
  intro x
  rw [List.mem_range'_1]
  constructor
  · intro hx
    rcases List.mem_cons.mp hx with h | h
    · omega
    · obtain ⟨y, hy, hye⟩ := List.mem_map.mp h
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hy
      have hb := apRed_entry_bounds hc hn hr hmid hi
      rw [List.getD_eq_getElem _ _ hi, hxi] at hb
      skip
      omega
  · rintro ⟨hx1, hx2⟩
    by_cases hx : x = 1
    · rw [hx]; exact List.mem_cons_self
    · -- x + m is in mid
      have hsl := apSplit_len hc hn
      have hml := apMid_le hc hn hmid
      have hy3 : 3 ≤ x + apM w := by unfold apM; omega
      have hyn : x + apM w ≤ n := by omega
      rcases apCover hc hn hy3 hyn with hym | hyt
      · apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        exact ⟨x + apM w, hym, by omega⟩
      · exfalso
        have hf := apTail_form hc hn hr hmid
        rw [hf, List.mem_range'_1] at hyt
        unfold apM at hyt
        omega

theorem apMid_ne_of_two {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n)
    (h : w.getD 1 0 ≠ 2) : apMid w ≠ [] := by
  intro hm
  have hs := apSplit hc hn
  rw [hm] at hs
  simp only [List.nil_append] at hs
  apply h
  rw [hs]
  rfl

/-! Part 12: rotation avoidance passes to the reduced word -/

/-- position, inside the rotation starting at r, of the entry at absolute position q -/
def apRP (n r q : ℕ) : ℕ := if r ≤ q then q - r else n - r + q

theorem apRP_lt {n r q : ℕ} (hr : r < n) (hq : q < n) : apRP n r q < n := by
  unfold apRP; split <;> omega

theorem apRP_lt_of_lt {n r q1 q2 k1 k2 : ℕ} (hr : r < n) (hq1 : q1 < n) (hq2 : q2 < n)
    (h1 : q1 = (k1 + r) % n) (h2 : q2 = (k2 + r) % n) (hk : k1 < k2) (hk2 : k2 < n) :
    apRP n r q1 < apRP n r q2 := by
  have e1 : apRP n r q1 = k1 := by
    unfold apRP; subst h1
    by_cases h : k1 + r < n
    · rw [Nat.mod_eq_of_lt h]; split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have e2 : apRP n r q2 = k2 := by
    unfold apRP; subst h2
    by_cases h : k2 + r < n
    · rw [Nat.mod_eq_of_lt h]; split <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; split <;> omega
  omega

theorem apRP_getD {w : List ℕ} {n r q : ℕ} (hl : w.length = n) (hr : r < n) (hq : q < n) :
    (w.rotate r).getD (apRP n r q) 0 = w.getD q 0 := by
  rw [apRot_getD _ _ (by rw [hl]; exact apRP_lt hr hq), hl]
  unfold apRP
  split
  · congr 1; rw [show q - r + r = q by omega]; exact Nat.mod_eq_of_lt hq
  · congr 1; rw [show n - r + q + r = n + q by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt hq

theorem apRed_getD_eq {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {q : ℕ} (hq : q ≤ (apMid w).length) :
    ((apRed w).getD q 0 = 1 ∧ w.getD q 0 = 1) ∨
    (2 ≤ (apRed w).getD q 0 ∧ w.getD q 0 = (apRed w).getD q 0 + apM w) := by
  by_cases h0 : q = 0
  · left
    subst h0
    exact ⟨rfl, hc.2.2⟩
  · right
    obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
    rw [apRed_getD_succ, show i + 1 = 1 + i by omega, apGetD_mid hc hn (i := i) (by omega)]
    have hb := apRed_entry_bounds hc hn hr hmid (i := i) (by omega)
    omega

theorem apRed_rotOK {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) : apRotOK (apRed w) := by
  intro r hbad
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := hbad
  simp only [apGet_getD] at h1 h2 h3
  set L := (apMid w).length with hL
  have hrl : ((apRed w).rotate r).length = L + 1 := by rw [apRot_len, apRed_len]
  have hdn : d.val < L + 1 := by rw [← hrl]; exact d.isLt
  have hL1 : L + 1 ≤ n := by have := apSplit_len hc hn; omega
  set r' := r % (L + 1) with hr'
  have hr'lt : r' < L + 1 := Nat.mod_lt _ (by omega)
  have hrot : (apRed w).rotate r = (apRed w).rotate r' := by
    rw [hr', ← apRed_len w]; exact (List.rotate_mod _ _).symm
  have hgv : ∀ k, ((apRed w).rotate r).getD k 0 = ((apRed w).rotate r').getD k 0 := by
    intro k; rw [hrot]
  simp only [hgv] at h1 h2 h3
  -- absolute positions
  have habs : ∀ k, k < L + 1 → ((apRed w).rotate r').getD k 0 = (apRed w).getD ((k + r') % (L + 1)) 0 := by
    intro k hk
    rw [apRot_getD _ _ (by rw [apRed_len]; exact hk), apRed_len]
  have hda : a.val < L + 1 := by have := a.isLt; omega
  have hdb : b.val < L + 1 := by have := b.isLt; omega
  have hdc : c.val < L + 1 := by have := c.isLt; omega
  have hdd : d.val < L + 1 := by have := d.isLt; omega
  have habs' : ∀ (k : Fin ((apRed w).rotate r).length), ((apRed w).rotate r').getD k.val 0 =
      (apRed w).getD ((k.val + r') % (L + 1)) 0 := by
    intro k
    apply habs
    have := k.isLt
    omega
  simp only [habs'] at h1 h2 h3
  set qa := (a.val + r') % (L + 1) with hqa
  set qb := (b.val + r') % (L + 1) with hqb
  set qc := (c.val + r') % (L + 1) with hqc
  set qd := (d.val + r') % (L + 1) with hqd
  have hqaL : qa ≤ L := by have := Nat.mod_lt (a.val + r') (show 0 < L + 1 by omega); omega
  have hqbL : qb ≤ L := by have := Nat.mod_lt (b.val + r') (show 0 < L + 1 by omega); omega
  have hqcL : qc ≤ L := by have := Nat.mod_lt (c.val + r') (show 0 < L + 1 by omega); omega
  have hqdL : qd ≤ L := by have := Nat.mod_lt (d.val + r') (show 0 < L + 1 by omega); omega
  -- positions in the rotation of w starting at r'
  have hord : ∀ k1 k2 q1 q2, k1 < k2 → k2 < L + 1 → q1 = (k1 + r') % (L + 1) →
      q2 = (k2 + r') % (L + 1) → apRP (L + 1) r' q1 < apRP (L + 1) r' q2 := by
    intro k1 k2 q1 q2 hk hk2 e1 e2
    have b1 : q1 < L + 1 := by rw [e1]; exact Nat.mod_lt _ (by omega)
    have b2 : q2 < L + 1 := by rw [e2]; exact Nat.mod_lt _ (by omega)
    exact apRP_lt_of_lt hr'lt b1 b2 e1 e2 hk hk2
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  have oab := hord a.val b.val qa qb hab' (by omega) hqa hqb
  have obc := hord b.val c.val qb qc hbc' (by omega) hqb hqc
  have ocd := hord c.val d.val qc qd hcd' hdn hqc hqd
  -- translate rotation positions to rotation by r' of w, modulus n
  have key : ∀ q, q ≤ L → ((w.rotate r').getD (apRP n r' q) 0 = 1 ∧ (apRed w).getD q 0 = 1) ∨
      (2 ≤ (apRed w).getD q 0 ∧ (w.rotate r').getD (apRP n r' q) 0 = (apRed w).getD q 0 + apM w) := by
    intro q hq
    rw [apRP_getD hc.1 (by omega) (by omega)]
    exact (apRed_getD_eq hc hn hr hmid hq).imp And.symm (fun h => h)
  -- order of apRP n vs apRP (L+1): for q ≤ L, r' ≤ L, they agree? not equal but order same
  have sameord : ∀ q1 q2, q1 ≤ L → q2 ≤ L →
      (apRP (L + 1) r' q1 < apRP (L + 1) r' q2 ↔ apRP n r' q1 < apRP n r' q2) := by
    intro q1 q2 h1' h2'
    unfold apRP
    by_cases c1 : r' ≤ q1 <;> by_cases c2 : r' ≤ q2 <;> simp [c1, c2] <;> omega
  have pab : apRP n r' qa < apRP n r' qb := (sameord qa qb hqaL hqbL).mp oab
  have pbc : apRP n r' qb < apRP n r' qc := (sameord qb qc hqbL hqcL).mp obc
  have pcd : apRP n r' qc < apRP n r' qd := (sameord qc qd hqcL hqdL).mp ocd
  have plt : apRP n r' qd < n := apRP_lt (by omega) (by omega)
  -- values comparison preserved
  have cmp : ∀ q1 q2, q1 ≤ L → q2 ≤ L → (apRed w).getD q1 0 < (apRed w).getD q2 0 →
      (w.rotate r').getD (apRP n r' q1) 0 < (w.rotate r').getD (apRP n r' q2) 0 := by
    intro q1 q2 hq1 hq2 hlt
    rcases key q1 hq1 with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases key q2 hq2 with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
      omega
  apply hr r'
  have hrotlen : (w.rotate r').length = n := by rw [apRot_len]; exact hc.1
  apply apC1324_of pab pbc pcd (by omega)
  · exact cmp _ _ hqaL hqcL h1
  · exact cmp _ _ hqcL hqbL h2
  · exact cmp _ _ hqbL hqdL h3

/-! Part 13: one-line form of the reduced word -/

theorem apGetD_map_sub (l : List ℕ) (m i : ℕ) :
    (l.map (fun x => x - m)).getD i 0 = l.getD i 0 - m := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    omega

/-- position in the cycle word of a middle-block value y -/
theorem apIdx_mid_val {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {y : ℕ}
    (hy : y ∈ apMid w) : ∃ i, i < (apMid w).length ∧ (apMid w).getD i 0 = y ∧ w.idxOf y = 1 + i := by
  obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hy
  refine ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, hiy], ?_⟩
  have := apPos_mid hc hn hi
  rwa [List.getD_eq_getElem _ _ hi, hiy] at this

theorem apMid_last_idx {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hmid : apMid w ≠ []) :
    w.idxOf ((apMid w).getD ((apMid w).length - 1) 0) = (apMid w).length := by
  have hL := List.length_pos_of_ne_nil hmid
  have := apPos_mid hc hn (i := (apMid w).length - 1) (by omega)
  omega

theorem apLast_mid_mem {w : List ℕ} (hmid : apMid w ≠ []) :
    (apMid w).getD ((apMid w).length - 1) 0 ∈ apMid w :=
  apGetD_mem (by have := List.length_pos_of_ne_nil hmid; omega)

/-- the successor of the last middle-block entry is 2 -/
theorem apNxt_last_mid {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hmid : apMid w ≠ []) :
    apNxt w ((apMid w).getD ((apMid w).length - 1) 0) = 2 := by
  have hL := List.length_pos_of_ne_nil hmid
  have hsl := apSplit_len hc hn
  have hstep := apNxt_pos hc (n := n) (by omega) (i := (apMid w).length) (by omega)
  have hval : w.getD ((apMid w).length) 0 = (apMid w).getD ((apMid w).length - 1) 0 := by
    have := apGetD_mid hc hn (i := (apMid w).length - 1) (by omega)
    rw [show 1 + ((apMid w).length - 1) = (apMid w).length by omega] at this
    exact this
  rw [hval] at hstep
  rw [hstep, Nat.mod_eq_of_lt (by omega)]
  have := apGetD_pos2 hc hn
  rw [show (apMid w).length + 1 = 1 + (apMid w).length by omega]
  exact this

/-- successor of 1 -/
theorem apNxt_one {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) :
    apNxt w 1 = w.getD 1 0 := by
  have := apNxt_pos hc (by omega) (i := 0) (by omega)
  rw [hc.2.2] at this
  rw [this]
  congr 1
  exact Nat.mod_eq_of_lt (by omega)


/-! Part 14: comparing one-line notations -/

theorem apRed_idx_one {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) : (apRed w).idxOf 1 = 0 := by
  have hcy := apRed_cyc hc hn hr hmid
  exact apIdx_zero (apNodup hcy.2.1) rfl (by have := hcy.1; have := List.length_pos_of_ne_nil hmid; omega)

theorem apMid_idx_of_getD {w : List ℕ} (hnd : (apMid w).Nodup) {i : ℕ} (hi : i < (apMid w).length) :
    (apMid w).idxOf ((apMid w).getD i 0) = i :=
  apIdx_getD hnd hi

/-- reduced index of a shifted middle value -/
theorem apRed_idx {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {i : ℕ} (hi : i < (apMid w).length) :
    (apRed w).idxOf ((apMid w).getD i 0 - apM w) = i + 1 := by
  have hcy := apRed_cyc hc hn hr hmid
  have hnd := apNodup hcy.2.1
  have hlen := apRed_len w
  have := apIdx_getD hnd (i := i + 1) (by omega)
  rw [show i + 1 = i + 1 from rfl, apRed_getD_succ] at this
  exact this

/-- successor of a non-last middle entry is the next middle entry -/
theorem apNxt_mid_next {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {i : ℕ}
    (hi : i + 1 < (apMid w).length) :
    apNxt w ((apMid w).getD i 0) = (apMid w).getD (i + 1) 0 := by
  have hsl := apSplit_len hc hn
  have hstep := apNxt_pos hc (n := n) (by omega) (i := 1 + i) (by omega)
  rw [apGetD_mid hc hn (by omega)] at hstep
  rw [hstep, Nat.mod_eq_of_lt (by omega)]
  have := apGetD_mid hc hn (i := i + 1) hi
  rw [show 1 + i + 1 = 1 + (i + 1) by omega]
  exact this

theorem apOne_getD_val {w : List ℕ} {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ w.length) :
    (apOne w).getD (x - 1) 0 = apNxt w x := apOne_getD h1 h2

/-- one-line entry of the reduced word at argument 1 -/
theorem apOne_red_one {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) :
    (apOne (apRed w)).getD 0 0 + apM w = (apOne w).getD 0 0 := by
  have hL := List.length_pos_of_ne_nil hmid
  have hcy := apRed_cyc hc hn hr hmid
  have e1 : (apOne (apRed w)).getD 0 0 = apNxt (apRed w) 1 := apOne_getD (x := 1) (by omega) (by rw [apRed_len]; omega)
  have e2 : (apOne w).getD 0 0 = apNxt w 1 := apOne_getD (x := 1) (by omega) (by have := hc.1; omega)
  rw [e1, e2, apNxt_one hc hn]
  have hs : apNxt (apRed w) 1 = (apRed w).getD 1 0 := by
    have h := apNxt_pos hcy (n := (apMid w).length + 1) (by omega) (i := 0) (by omega)
    simp only [show (apRed w).getD 0 0 = 1 from rfl, Nat.zero_add] at h
    rw [h, Nat.mod_eq_of_lt (by omega)]
  rw [hs, show (1:ℕ) = 0 + 1 from rfl, apRed_getD_succ]
  have hb := apRed_entry_bounds hc hn hr hmid (i := 0) hL
  have hh := apMid_ne_nil_head hmid
  rw [hh.1]
  omega

/-- one-line entry of the reduced word at a shifted middle argument that is not the last -/
theorem apOne_red_mid {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {i : ℕ} (hi : i + 1 < (apMid w).length) :
    (apOne (apRed w)).getD ((apMid w).getD i 0 - apM w - 1) 0 + apM w =
      (apOne w).getD ((apMid w).getD i 0 - 1) 0 := by
  have hcy := apRed_cyc hc hn hr hmid
  have hb := apRed_entry_bounds hc hn hr hmid (i := i) (by omega)
  have hmem : (apMid w).getD i 0 ∈ apMid w := apGetD_mem (by omega)
  have hy := apMid_mem hc hn hmem
  have e1 : (apOne (apRed w)).getD ((apMid w).getD i 0 - apM w - 1) 0 =
      apNxt (apRed w) ((apMid w).getD i 0 - apM w) :=
    apOne_getD (x := (apMid w).getD i 0 - apM w) (by omega) (by rw [apRed_len]; omega)
  have e2 : (apOne w).getD ((apMid w).getD i 0 - 1) 0 = apNxt w ((apMid w).getD i 0) :=
    apOne_getD (by omega) (by have := hc.1; omega)
  rw [e1, e2, apNxt_mid_next hc hn hi]
  -- successor in reduced
  have hidx := apRed_idx hc hn hr hmid (i := i) (by omega)
  have hnx : apNxt (apRed w) ((apMid w).getD i 0 - apM w) = (apRed w).getD (i + 2) 0 := by
    unfold apNxt
    rw [hidx, apRed_len]
    congr 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [hnx, show i + 2 = (i + 1) + 1 by omega, apRed_getD_succ]
  have hb2 := apRed_entry_bounds hc hn hr hmid (i := i + 1) hi
  omega

/-- one-line entry at the last middle argument -/
theorem apOne_red_last {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) :
    (apOne (apRed w)).getD ((apMid w).getD ((apMid w).length - 1) 0 - apM w - 1) 0 = 1 ∧
    (apOne w).getD ((apMid w).getD ((apMid w).length - 1) 0 - 1) 0 = 2 := by
  have hL := List.length_pos_of_ne_nil hmid
  have hcy := apRed_cyc hc hn hr hmid
  have hb := apRed_entry_bounds hc hn hr hmid (i := (apMid w).length - 1) (by omega)
  have hmem := apLast_mid_mem hmid
  have hy := apMid_mem hc hn hmem
  constructor
  · have e1 : (apOne (apRed w)).getD ((apMid w).getD ((apMid w).length - 1) 0 - apM w - 1) 0 =
        apNxt (apRed w) ((apMid w).getD ((apMid w).length - 1) 0 - apM w) :=
      apOne_getD (x := (apMid w).getD ((apMid w).length - 1) 0 - apM w) (by omega) (by rw [apRed_len]; omega)
    rw [e1]
    have hidx := apRed_idx hc hn hr hmid (i := (apMid w).length - 1) (by omega)
    unfold apNxt
    rw [hidx, apRed_len, show (apMid w).length - 1 + 1 + 1 = (apMid w).length + 1 by omega,
      Nat.mod_self]
    rfl
  · have e2 : (apOne w).getD ((apMid w).getD ((apMid w).length - 1) 0 - 1) 0 =
        apNxt w ((apMid w).getD ((apMid w).length - 1) 0) :=
      apOne_getD (by omega) (by have := hc.1; omega)
    rw [e2]
    exact apNxt_last_mid hc hn hmid

/-! Part 15: the retained positions of the one-line form -/

/-- original one-line index corresponding to reduced one-line index p -/
def apPhi (w : List ℕ) (p : ℕ) : ℕ := if p = 0 then 0 else p + apM w

theorem apPhi_lt {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hmid : apMid w ≠ [])
    {p : ℕ} (hp : p < (apMid w).length + 1) : apPhi w p < n ∧ (p ≠ 0 → apM w + 1 ≤ apPhi w p) := by
  have := apMid_le hc hn hmid
  unfold apPhi
  split <;> omega

theorem apPhi_mono {w : List ℕ} {p q : ℕ} (h : p < q) : apPhi w p < apPhi w q := by
  unfold apPhi
  split <;> split <;> omega

theorem apPhi_mid {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {i : ℕ} (hi : i < (apMid w).length) :
    apPhi w ((apMid w).getD i 0 - apM w - 1) = (apMid w).getD i 0 - 1 := by
  have hb := apRed_entry_bounds hc hn hr hmid hi
  unfold apPhi
  rw [if_neg (by omega)]
  omega

/-- value correspondence -/
theorem apOne_corr {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {p : ℕ} (hp : p < (apMid w).length + 1) :
    ((apOne (apRed w)).getD p 0 = 1 ∧ (apOne w).getD (apPhi w p) 0 = 2) ∨
    (2 ≤ (apOne (apRed w)).getD p 0 ∧
      (apOne w).getD (apPhi w p) 0 = (apOne (apRed w)).getD p 0 + apM w) := by
  by_cases hp0 : p = 0
  · right
    subst hp0
    have := apOne_red_one hc hn hr hmid
    have hphi : apPhi w 0 = 0 := rfl
    rw [hphi]
    have hL := List.length_pos_of_ne_nil hmid
    have hb := apRed_entry_bounds hc hn hr hmid (i := 0) hL
    have hh := apMid_ne_nil_head hmid
    have e : (apOne w).getD 0 0 = (apMid w).getD 0 0 := by
      rw [apOne_getD (x := 1) (by omega) (by have := hc.1; omega), apNxt_one hc hn, hh.1]
    have e2 : (apOne (apRed w)).getD 0 0 = (apMid w).getD 0 0 - apM w := by omega
    omega
  · -- p ≥ 1 corresponds to middle index
    have hpm : apM w + 1 ≤ apM w + p := by omega
    -- the reduced argument is p+1, which is some mid value minus m
    have hcy := apRed_cyc hc hn hr hmid
    have hpb : 2 ≤ p + 1 ∧ p + 1 ≤ (apMid w).length + 1 := by omega
    -- p+1 is in reduced word, hence equals some mid entry minus m
    have hmem : p + 1 ∈ apRed w := (apMem hcy.2.1 (p + 1)).mpr ⟨by omega, by omega⟩
    have hmem' : p + 1 ∈ (apMid w).map (fun x => x - apM w) := by
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · exact h
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp hmem'
    obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hy
    have hyi : (apMid w).getD i 0 = y := by rw [List.getD_eq_getElem _ _ hi, hiy]
    have hb := apRed_entry_bounds hc hn hr hmid hi
    have hp_eq : p = (apMid w).getD i 0 - apM w - 1 := by
      rw [hyi]; omega
    have hphi := apPhi_mid hc hn hr hmid hi
    rw [← hp_eq] at hphi
    by_cases hlast : i + 1 < (apMid w).length
    · right
      have := apOne_red_mid hc hn hr hmid hlast
      rw [← hp_eq] at this
      rw [hphi]
      have hb2 := apRed_entry_bounds hc hn hr hmid (i := i + 1) hlast
      -- reduced value is next mid minus m ≥ 2
      have hnx : (apOne (apRed w)).getD p 0 = (apMid w).getD (i + 1) 0 - apM w := by
        have e1 : (apOne (apRed w)).getD p 0 = apNxt (apRed w) (p + 1) :=
          apOne_getD (x := p + 1) (by omega) (by rw [apRed_len]; omega)
        rw [e1]
        have hidx := apRed_idx hc hn hr hmid hi
        have hpy : p + 1 = (apMid w).getD i 0 - apM w := by rw [hyi]; omega
        unfold apNxt
        rw [hpy, hidx, apRed_len, Nat.mod_eq_of_lt (by omega),
          show i + 1 + 1 = (i + 1) + 1 by omega, apRed_getD_succ]
      omega
    · left
      have hilast : i = (apMid w).length - 1 := by omega
      subst hilast
      have := apOne_red_last hc hn hr hmid
      rw [← hp_eq] at this
      rw [hphi]
      exact ⟨this.1, this.2⟩

theorem apOne_corr_lt {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {p q : ℕ} (hp : p < (apMid w).length + 1) (hq : q < (apMid w).length + 1) :
    (apOne (apRed w)).getD p 0 < (apOne (apRed w)).getD q 0 ↔
      (apOne w).getD (apPhi w p) 0 < (apOne w).getD (apPhi w q) 0 := by
  have hcy := apRed_cyc hc hn hr hmid
  have hnd : (apOne (apRed w)).Nodup := apNodup (apOne_mem hcy)
  have hne : p ≠ q → (apOne (apRed w)).getD p 0 ≠ (apOne (apRed w)).getD q 0 := by
    intro hpq he
    have := apGetD_inj hnd (i := p) (j := q) (by rw [apOne_len, apRed_len]; omega)
      (by rw [apOne_len, apRed_len]; omega) he
    exact hpq this
  rcases apOne_corr hc hn hr hmid hp with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
    rcases apOne_corr hc hn hr hmid hq with ⟨e2, f2⟩ | ⟨e2, f2⟩
  · have hpq : p = q := by
      by_contra h
      exact hne h (by omega)
    subst hpq
    simp
  · have hm1 : 1 ≤ apM w := by unfold apM; omega
    omega
  · have hm1 : 1 ≤ apM w := by unfold apM; omega
    omega
  · have hm1 : 1 ≤ apM w := by unfold apM; omega
    omega

/-! Part 16: 2431 in the reduced one-line form lifts -/

theorem ap2431_lift {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) (h : archerPellContains2431 (apOne (apRed w))) :
    archerPellContains2431 (apOne w) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := h
  simp only [apGet_getD] at h1 h2 h3
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  have hlen : (apOne (apRed w)).length = (apMid w).length + 1 := by rw [apOne_len, apRed_len]
  have ha := a.isLt; have hb := b.isLt; have hcc := c.isLt; have hd := d.isLt
  have ha : a.val < (apMid w).length + 1 := by have := a.isLt; omega
  have hb : b.val < (apMid w).length + 1 := by have := b.isLt; omega
  have hcc : c.val < (apMid w).length + 1 := by have := c.isLt; omega
  have hd : d.val < (apMid w).length + 1 := by have := d.isLt; omega
  have hwl : (apOne w).length = n := by rw [apOne_len]; exact hc.1
  have fa := (apPhi_lt hc hn hmid ha).1
  have fb := (apPhi_lt hc hn hmid hb).1
  have fc := (apPhi_lt hc hn hmid hcc).1
  have fd := (apPhi_lt hc hn hmid hd).1
  apply apC2431_of (a := apPhi w a.val) (b := apPhi w b.val) (c := apPhi w c.val) (d := apPhi w d.val)
    (apPhi_mono hab') (apPhi_mono hbc') (apPhi_mono hcd') (by omega)
  · exact (apOne_corr_lt hc hn hr hmid hd ha).mp h1
  · exact (apOne_corr_lt hc hn hr hmid ha hcc).mp h2
  · exact (apOne_corr_lt hc hn hr hmid hcc hb).mp h3

/-! Part 17: one-line entries at deleted arguments -/

theorem apTail_mem_idx {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {x : ℕ} (h3 : 3 ≤ x) (hx : x ≤ apM w + 1) :
    x ∈ apTail w ∧ (apTail w).getD (x - 3) 0 = x := by
  have hf := apTail_form hc hn hr hmid
  have hmem : x ∈ apTail w := by
    rw [hf, List.mem_range'_1]; unfold apM at hx; omega
  refine ⟨hmem, ?_⟩
  have e : (apTail w).getD (x - 3) 0 = (List.range' 3 (apTail w).length).getD (x - 3) 0 := by rw [← hf]
  rw [e, List.getD_eq_getElem _ _ (by simp; unfold apM at hx; omega)]
  simp [List.getElem_range']
  omega

/-- successor of 2 -/
theorem apNxt_two {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) :
    apNxt w 2 = w.getD ((2 + (apMid w).length) % n) 0 := by
  have h := apNxt_pos hc (n := n) (by omega) (i := 1 + (apMid w).length) (by
    have := apSplit_len hc hn; omega)
  rw [apGetD_pos2 hc hn] at h
  rw [h]
  congr 2
  omega

theorem apOne_deleted_two {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) (htail : apTail w ≠ []) : (apOne w).getD 1 0 = 3 := by
  rw [apOne_getD (x := 2) (by omega) (by have := hc.1; omega), apNxt_two hc hn]
  have hsl := apSplit_len hc hn
  have ht : 0 < (apTail w).length := List.length_pos_of_ne_nil htail
  rw [Nat.mod_eq_of_lt (by omega)]
  have htt := apGetD_tail hc hn (i := 0) (by omega)
  rw [show 2 + (apMid w).length + 0 = 2 + (apMid w).length by omega] at htt
  rw [htt]
  exact apTail_val hc hn hr hmid (by omega)

/-- successor of a tail entry 3 ≤ x ≤ m -/
theorem apNxt_tail_small {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {x : ℕ} (h3 : 3 ≤ x) (hx : x ≤ apM w) :
    apNxt w x = x + 1 := by
  have htail : apTail w ≠ [] := by
    intro h; have h0 : (apTail w).length = 0 := by rw [h]; rfl
    unfold apM at hx; omega
  obtain ⟨hmem, hval⟩ := apTail_mem_idx hc hn hr hmid h3 (by omega)
  have hi : x - 3 < (apTail w).length := by unfold apM at hx; omega
  have hpos := apPos_tail hc hn hi
  rw [hval] at hpos
  have hsl := apSplit_len hc hn
  have hstep := apNxt_pos hc (n := n) (by omega) (i := 2 + (apMid w).length + (x - 3)) (by omega)
  rw [apGetD_tail hc hn hi, hval] at hstep
  rw [hstep]
  by_cases hnext : x - 3 + 1 < (apTail w).length
  · rw [Nat.mod_eq_of_lt (by omega)]
    have := apGetD_tail hc hn (i := x - 3 + 1) hnext
    rw [show 2 + (apMid w).length + (x - 3) + 1 = 2 + (apMid w).length + (x - 3 + 1) by omega, this]
    have := apTail_val hc hn hr hmid hnext
    omega
  · -- x = m+1? x ≤ m so x-3+1 ≤ m-2 < tail length = m-1. contradiction
    exfalso
    unfold apM at hx
    omega

theorem apNxt_tail_last {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) (htail : apTail w ≠ []) : apNxt w (apM w + 1) = 1 := by
  have ht : 0 < (apTail w).length := List.length_pos_of_ne_nil htail
  obtain ⟨hmem, hval⟩ := apTail_mem_idx hc hn hr hmid (x := apM w + 1) (by unfold apM; omega) (le_refl _)
  have hi : apM w + 1 - 3 < (apTail w).length := by unfold apM; omega
  have hstep := apNxt_pos hc (n := n) (by omega) (i := 2 + (apMid w).length + (apM w + 1 - 3))
    (by have := apSplit_len hc hn; unfold apM at hi ⊢; omega)
  rw [apGetD_tail hc hn hi, hval] at hstep
  rw [hstep]
  have hsl := apSplit_len hc hn
  have : 2 + (apMid w).length + (apM w + 1 - 3) + 1 = n := by unfold apM; omega
  rw [this, Nat.mod_self]
  exact hc.2.2

/-- deleted positions: index t with 1 ≤ t ≤ m, value is t+2 if t < m and 1 if t = m -/
theorem apOne_deleted {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) (htail : apTail w ≠ []) {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ apM w) :
    (apOne w).getD t 0 = if t < apM w then t + 2 else 1 := by
  by_cases hlt : t < apM w
  · rw [if_pos hlt]
    by_cases h1 : t = 1
    · subst h1
      rw [apOne_deleted_two hc hn hr hmid htail]
    · have hone := apOne_getD (w := w) (x := t + 1) (by omega)
        (by have := apMid_le hc hn hmid; have := hc.1; unfold apM at htm; omega)
      rw [show t + 1 - 1 = t by omega] at hone
      rw [hone]
      have := apNxt_tail_small hc hn hr hmid (x := t + 1) (by omega) (by omega)
      omega
  · rw [if_neg hlt]
    have htm' : t = apM w := by omega
    subst htm'
    have hone := apOne_getD (w := w) (x := apM w + 1) (by omega) (by have := apMid_le hc hn hmid; have := hc.1; omega)
    rw [show apM w + 1 - 1 = apM w by omega] at hone
    rw [hone]
    exact apNxt_tail_last hc hn hr hmid htail

/-! Part 18: bounds on retained one-line entries -/

theorem apRetained_bounds {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {s : ℕ} (hs : s = 0 ∨ (apM w + 1 ≤ s ∧ s < n)) :
    (apOne w).getD s 0 = 2 ∨ apM w + 2 ≤ (apOne w).getD s 0 := by
  have hml := apMid_le hc hn hmid
  -- find reduced index
  have hpm : 1 ≤ apM w := by unfold apM; omega
  let p := if s = 0 then 0 else s - apM w
  have hp : p < (apMid w).length + 1 := by
    show (if s = 0 then 0 else s - apM w) < _
    split <;> omega
  have hphi : apPhi w p = s := by
    show apPhi w (if s = 0 then 0 else s - apM w) = s
    unfold apPhi
    by_cases h0 : s = 0
    · simp [h0]
    · rw [if_neg h0, if_neg (by omega)]
      rcases hs with h | h
      · exact absurd h h0
      · omega
  rcases apOne_corr hc hn hr hmid hp with ⟨_, f⟩ | ⟨_, f⟩
  · left; rw [← hphi]; exact f
  · right; rw [← hphi, f]; omega

theorem apIsLast {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) {y : ℕ} (hy : y ∈ apMid w) :
    apNxt w y = 2 ↔ y = (apMid w).getD ((apMid w).length - 1) 0 := by
  obtain ⟨i, hi, hiy, hidx⟩ := apIdx_mid_val hc hn hy
  constructor
  · intro h
    by_cases hlast : i + 1 < (apMid w).length
    · exfalso
      rw [← hiy, apNxt_mid_next hc hn hlast] at h
      have hm : (apMid w).getD (i + 1) 0 ∈ apMid w := apGetD_mem hlast
      have := (apMid_mem hc hn hm).1
      omega
    · rw [← hiy]
      congr 1
      omega
  · intro h
    rw [h]
    exact apNxt_last_mid hc hn (by
      intro he; rw [he] at hy; simp at hy)

/-- if a retained one-line index has entry 2, it is the predecessor of 2 and lies after the deleted block -/
theorem apRetained_two {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {s : ℕ} (hs : s = 0 ∨ (apM w + 1 ≤ s ∧ s < n))
    (h2 : (apOne w).getD s 0 = 2) : apM w + 1 ≤ s ∧ s < n := by
  have hml := apMid_le hc hn hmid
  have hwl := hc.1
  rcases hs with h0 | h
  · exfalso
    subst h0
    have hh := apMid_ne_nil_head hmid
    have e : (apOne w).getD 0 0 = (apMid w).getD 0 0 := by
      rw [apOne_getD (x := 1) (by omega) (by omega), apNxt_one hc hn, hh.1]
    have hm : (apMid w).getD 0 0 ∈ apMid w := apGetD_mem hh.2
    have := apMid_big hc hn hr hmid hm
    have hm1 : 1 ≤ apM w := by unfold apM; omega
    omega
  · exact h

/-! Part 19: inverse correspondence on retained indices -/

def apPsi (w : List ℕ) (s : ℕ) : ℕ := if s = 0 then 0 else s - apM w

theorem apPsi_phi {w : List ℕ} {p : ℕ} : apPsi w (apPhi w p) = p := by
  unfold apPsi apPhi
  by_cases h : p = 0
  · simp [h]
  · rw [if_neg h, if_neg (by omega)]
    omega

theorem apPhi_psi {w : List ℕ} {s : ℕ} (hs : s = 0 ∨ apM w + 1 ≤ s) : apPhi w (apPsi w s) = s := by
  unfold apPsi apPhi
  by_cases h : s = 0
  · simp [h]
  · rw [if_neg h, if_neg (by rcases hs with h1 | h1 <;> omega)]
    rcases hs with h1 | h1
    · omega
    · omega

theorem apPsi_lt {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hmid : apMid w ≠ [])
    {s : ℕ} (hs : s = 0 ∨ (apM w + 1 ≤ s ∧ s < n)) : apPsi w s < (apMid w).length + 1 := by
  have := apMid_le hc hn hmid
  unfold apPsi
  split <;> omega

theorem apPsi_mono {w : List ℕ} {s t : ℕ} (hst : s < t) (hs : s = 0 ∨ apM w + 1 ≤ s)
    (ht : t = 0 ∨ apM w + 1 ≤ t) : apPsi w s < apPsi w t := by
  unfold apPsi
  by_cases h0 : s = 0
  · rw [if_pos h0, if_neg (by omega)]
    rcases ht with h | h
    · omega
    · omega
  · rw [if_neg h0, if_neg (by omega)]
    rcases hs with h | h
    · omega
    · omega

/-- a 2431 occurrence whose four positions are all retained yields one in the reduced word -/
theorem ap2431_desc {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hdn : d < n)
    (h1 : (apOne w).getD d 0 < (apOne w).getD a 0) (h2 : (apOne w).getD a 0 < (apOne w).getD c 0)
    (h3 : (apOne w).getD c 0 < (apOne w).getD b 0)
    (ra : a = 0 ∨ apM w + 1 ≤ a) (rb : b = 0 ∨ apM w + 1 ≤ b)
    (rc_ : c = 0 ∨ apM w + 1 ≤ c) (rd : d = 0 ∨ apM w + 1 ≤ d) :
    archerPellContains2431 (apOne (apRed w)) := by
  have hlen : (apOne (apRed w)).length = (apMid w).length + 1 := by rw [apOne_len, apRed_len]
  have pa := apPsi_lt hc hn hmid (s := a) (by rcases ra with h | h <;> omega)
  have pb := apPsi_lt hc hn hmid (s := b) (by rcases rb with h | h <;> omega)
  have pc := apPsi_lt hc hn hmid (s := c) (by rcases rc_ with h | h <;> omega)
  have pd := apPsi_lt hc hn hmid (s := d) (by rcases rd with h | h <;> omega)
  have ea := apPhi_psi (w := w) ra
  have eb := apPhi_psi (w := w) rb
  have ec := apPhi_psi (w := w) rc_
  have ed := apPhi_psi (w := w) rd
  apply apC2431_of (a := apPsi w a) (b := apPsi w b) (c := apPsi w c) (d := apPsi w d)
    (apPsi_mono hab ra rb) (apPsi_mono hbc rb rc_) (apPsi_mono hcd rc_ rd) (by omega)
  · apply (apOne_corr_lt hc hn hr hmid pd pa).mpr; rw [ea, ed]; exact h1
  · apply (apOne_corr_lt hc hn hr hmid pa pc).mpr; rw [ea, ec]; exact h2
  · apply (apOne_corr_lt hc hn hr hmid pc pb).mpr; rw [ec, eb]; exact h3

theorem apOne_pos {n : ℕ} {w : List ℕ} (hc : apCyc n w) {i : ℕ} (hi : i < n) :
    1 ≤ (apOne w).getD i 0 := by
  have hm : (apOne w).getD i 0 ∈ apOne w := apGetD_mem (by rw [apOne_len, hc.1]; exact hi)
  have := (apMem (apOne_mem hc) _).mp hm
  omega

/-! Part 20: deleted positions can only play the first role of a 2431 -/

theorem apDel_val_le {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) (htail : apTail w ≠ []) {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ apM w) :
    (apOne w).getD t 0 ≤ apM w + 1 := by
  rw [apOne_deleted hc hn hr hmid htail ht1 htm]
  split <;> omega

theorem apDel_lt_val {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) (htail : apTail w ≠ []) {s t : ℕ} (hs1 : 1 ≤ s) (hst : s < t)
    (htm : t < apM w) : (apOne w).getD s 0 < (apOne w).getD t 0 := by
  rw [apOne_deleted hc hn hr hmid htail hs1 (by omega), apOne_deleted hc hn hr hmid htail (by omega) (by omega)]
  rw [if_pos (by omega), if_pos htm]
  omega

/-- if the one-line entry at a retained index s is below m+2 then it is 2 and s is large -/
theorem apRet_small {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {s : ℕ} (hs : s = 0 ∨ apM w + 1 ≤ s) (hsn : s < n)
    (hv : (apOne w).getD s 0 < apM w + 2) : (apOne w).getD s 0 = 2 ∧ s ≠ 0 := by
  rcases apRetained_bounds hc hn hr hmid (s := s) (by omega) with h | h
  · refine ⟨h, ?_⟩
    intro h0
    have := apRetained_two hc hn hr hmid (s := s) (by omega) h
    omega
  · omega

theorem ap2431_roles {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) (htail : apTail w ≠ []) {a b c d : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdn : d < n)
    (h1 : (apOne w).getD d 0 < (apOne w).getD a 0) (h2 : (apOne w).getD a 0 < (apOne w).getD c 0)
    (h3 : (apOne w).getD c 0 < (apOne w).getD b 0) :
    ¬ (1 ≤ b ∧ b ≤ apM w) ∧ ¬ (1 ≤ c ∧ c ≤ apM w) ∧ ¬ (1 ≤ d ∧ d ≤ apM w) := by
  have hm2 : 2 ≤ apM w := by
    have := List.length_pos_of_ne_nil htail; unfold apM; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hb1, hbm⟩
    -- b deleted, c > b
    by_cases hcm : c ≤ apM w
    · by_cases hcM : c < apM w
      · have := apDel_lt_val hc hn hr hmid htail hb1 hbc hcM
        omega
      · -- c = m, value 1
        have hcv : (apOne w).getD c 0 = 1 := by
          rw [apOne_deleted hc hn hr hmid htail (by omega) hcm, if_neg (by omega)]
        omega
    · -- c retained
      have hcr : c = 0 ∨ apM w + 1 ≤ c := by omega
      -- o[c] < o[b] ≤ m+1, so o[c] = 2
      have hbv := apDel_val_le hc hn hr hmid htail hb1 hbm
      have hs := apRet_small hc hn hr hmid hcr (by omega) (by omega)
      have hp := apOne_pos hc (i := d) hdn
      have hs1 := hs.1
      omega
  · rintro ⟨hc1, hcm⟩
    by_cases hbm : b ≤ apM w
    · -- b ≥ 1 since b > a ≥ 0 and b ≤ m
      by_cases hcM : c < apM w
      · have := apDel_lt_val hc hn hr hmid htail (s := b) (by omega) hbc hcM
        omega
      · have hcv : (apOne w).getD c 0 = 1 := by
          rw [apOne_deleted hc hn hr hmid htail hc1 hcm, if_neg (by omega)]
        omega
    · have hbr : b = 0 ∨ apM w + 1 ≤ b := by omega
      have hcv := apDel_val_le hc hn hr hmid htail hc1 hcm
      have hs := apRet_small hc hn hr hmid hbr (by omega) (by omega)
      omega
  · rintro ⟨hd1, hdm⟩
    -- d deleted: o[d] ≤ m+1 and o[d] < o[a]
    by_cases hcm : c ≤ apM w
    · by_cases hdM : d < apM w
      · have := apDel_lt_val hc hn hr hmid htail (s := c) (by omega) (by omega) hdM
        -- c < d so o[c] < o[d] < o[a] < o[c]
        omega
      · -- d = m, value 1, and c < d = m so c < m, c deleted? c could be 0
        have hdv : (apOne w).getD d 0 = 1 := by
          rw [apOne_deleted hc hn hr hmid htail hd1 hdm, if_neg (by omega)]
        by_cases hc0 : c = 0
        · -- then b < c = 0 impossible
          omega
        · have := apDel_lt_val hc hn hr hmid htail (s := b) (by omega) (t := c) hbc (by omega)
          omega
    · -- c retained, b < c so b retained or 0
      have hcr : c = 0 ∨ apM w + 1 ≤ c := by omega
      have hbr : b = 0 ∨ apM w + 1 ≤ b := by omega
      by_cases hdM : d < apM w
      · -- o[d] = d+2 ≥ 3, and o[d] < o[a]
        have hdv : (apOne w).getD d 0 = d + 2 := by
          rw [apOne_deleted hc hn hr hmid htail hd1 hdm, if_pos hdM]
        -- b and c retained increasing? not necessarily
        -- o[b] > o[c] > o[a] > o[d] ≥ 3, so o[b], o[c] ≥ ...
        by_cases hb0 : b = 0
        · -- a < b = 0 impossible
          omega
        · have hb1 : 1 ≤ b := by omega
          by_cases hbm : b ≤ apM w
          · -- b deleted, b < c ≤? c retained so b < c and c > m, b < m? b ≤ m
            have hbv := apDel_val_le hc hn hr hmid htail hb1 hbm
            -- o[c] < o[b] ≤ m+1, c retained ⇒ o[c]=2
            have hs := apRet_small hc hn hr hmid hcr (by omega) (by omega)
            -- o[c] = 2, o[a] < 2 so o[a] ≤ 1, o[d] < o[a] ≤ 1 impossible since o[d]≥3
            have := hs.1
            omega
          · -- b retained
            have hbb : b = 0 ∨ apM w + 1 ≤ b := by omega
            by_cases hcM2 : (apOne w).getD c 0 < apM w + 2
            · have hs := apRet_small hc hn hr hmid hcr (by omega) hcM2
              omega
            · -- o[c] ≥ m+2, o[b] > o[c], o[a] < o[c]
              -- a < b, a could be deleted or 0
              by_cases ham : a ≤ apM w ∧ 1 ≤ a
              · have hav := apDel_val_le hc hn hr hmid htail ham.2 ham.1
                omega
              · have har : a = 0 ∨ apM w + 1 ≤ a := by omega
                by_cases haM : (apOne w).getD a 0 < apM w + 2
                · have hs := apRet_small hc hn hr hmid har (by omega) haM
                  omega
                · omega
      · -- d = m, o[d] = 1
        have hdv : (apOne w).getD d 0 = 1 := by
          rw [apOne_deleted hc hn hr hmid htail hd1 hdm, if_neg (by omega)]
        -- c < d = m, c retained impossible because c ≥ m+1 > m = d > c
        omega

/-! Part 21: full 2431 descent to the reduced word -/

theorem apMid_of_ge {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) {x : ℕ} (hx1 : apM w + 2 ≤ x) (hx2 : x ≤ n) : x ∈ apMid w := by
  have hm1 : 1 ≤ apM w := by unfold apM; omega
  rcases apCover hc hn (x := x) (by omega) hx2 with h | h
  · exact h
  · exfalso
    have hf := apTail_form hc hn hr hmid
    rw [hf, List.mem_range'_1] at h
    unfold apM at hx1
    omega

/-- when the first entry of a 2431 is deleted, replacing it by index 0 works -/
theorem ap2431_full_desc {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) (h : archerPellContains2431 (apOne w)) :
    archerPellContains2431 (apOne (apRed w)) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := h
  simp only [apGet_getD] at h1 h2 h3
  have hwl : (apOne w).length = n := by rw [apOne_len]; exact hc.1
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  have hdn : d.val < n := by have := d.isLt; omega
  by_cases htail : apTail w = []
  · -- m = 1, only deleted index is 1, whose value is 1
    have hm1 : apM w = 1 := by unfold apM; rw [htail]; rfl
    have hv1 : (apOne w).getD 1 0 = 1 := by
      have hsl := apSplit_len hc hn
      have ht0 : (apTail w).length = 0 := by rw [htail]; rfl
      have hpos := apNxt_two hc hn
      rw [apOne_getD (x := 2) (by omega) (by rw [hc.1]; omega), hpos]
      rw [show 2 + (apMid w).length = n by omega, Nat.mod_self]
      exact hc.2.2
    have hpos_d : 1 ≤ (apOne w).getD d.val 0 := apOne_pos hc hdn
    have hne1 : a.val ≠ 1 := by intro ha1; rw [ha1, hv1] at h1; omega
    have hnb1 : b.val ≠ 1 := by intro hb1; rw [hb1, hv1] at h3; omega
    have hnc1 : c.val ≠ 1 := by intro hc1; rw [hc1, hv1] at h2; omega
    have hnd1 : d.val ≠ 1 := by omega
    exact ap2431_desc hc hn hr hmid hab' hbc' hcd' hdn h1 h2 h3
      (by omega) (by omega) (by omega) (by omega)
  · -- tail nonempty: b, c, d are retained
    have hroles := ap2431_roles hc hn hr hmid htail hab' hbc' hcd' hdn h1 h2 h3
    have hbr : b.val = 0 ∨ apM w + 1 ≤ b.val := by omega
    have hcr : c.val = 0 ∨ apM w + 1 ≤ c.val := by omega
    have hdr : d.val = 0 ∨ apM w + 1 ≤ d.val := by omega
    by_cases ha_ret : a.val = 0 ∨ apM w + 1 ≤ a.val
    · exact ap2431_desc hc hn hr hmid hab' hbc' hcd' hdn h1 h2 h3 ha_ret hbr hcr hdr
    · -- 1 ≤ a ≤ m
      have ha1 : 1 ≤ a.val := by omega
      have ham : a.val ≤ apM w := by omega
      have hav : (apOne w).getD a.val 0 ≤ apM w + 1 := apDel_val_le hc hn hr hmid htail ha1 ham
      have hdv : (apOne w).getD d.val 0 = 2 :=
        (apRet_small hc hn hr hmid hdr hdn (by omega)).1
      have hbm : apM w + 1 ≤ b.val := by omega
      have hcm : apM w + 1 ≤ c.val := by omega
      have hdm : apM w + 1 ≤ d.val := by omega
      -- try replacing a by 0
      by_cases hc2lt : (apOne w).getD 0 0 < (apOne w).getD c.val 0
      · have h0b : 0 < b.val := by omega
        have hh := apMid_ne_nil_head hmid
        have h0val : (apOne w).getD 0 0 = (apMid w).getD 0 0 := by
          rw [apOne_getD (x := 1) (by omega) (by rw [hc.1]; omega), apNxt_one hc hn, hh.1]
        have hm0 : (apMid w).getD 0 0 ∈ apMid w := apGetD_mem hh.2
        have hc2big := apMid_big hc hn hr hmid hm0
        have hm_pos : 1 ≤ apM w := by unfold apM; omega
        exact ap2431_desc hc hn hr hmid h0b hbc' hcd' hdn (by omega) hc2lt h3
          (Or.inl rfl) hbr hcr hdr
      · -- contradiction from apRotOK w
        exfalso
        push Not at hc2lt
        set β := b.val + 1
        set γ := c.val + 1
        set δ := d.val + 1
        set B := (apOne w).getD b.val 0
        set C := (apOne w).getD c.val 0
        set c2 := (apOne w).getD 0 0
        have hL := List.length_pos_of_ne_nil hmid
        have hsl := apSplit_len hc hn
        have hnd : w.Nodup := apNodup hc.2.1
        have hne_Cc2 : C ≠ c2 := by
          intro he
          have := apGetD_inj (apNodup (apOne_mem hc)) (by omega) (by omega) he
          omega
        have hCltc2 : C < c2 := by omega
        have hβm : β ∈ apMid w := apMid_of_ge hc hn hr hmid (by omega) (by omega)
        have hγm : γ ∈ apMid w := apMid_of_ge hc hn hr hmid (by omega) (by omega)
        have hδm : δ ∈ apMid w := apMid_of_ge hc hn hr hmid (by omega) (by omega)
        have hB_nxt : apNxt w β = B := by
          have := apOne_getD (w := w) (x := β) (by omega) (by rw [hc.1]; omega)
          rw [show β - 1 = b.val by omega] at this; exact this.symm
        have hC_nxt : apNxt w γ = C := by
          have := apOne_getD (w := w) (x := γ) (by omega) (by rw [hc.1]; omega)
          rw [show γ - 1 = c.val by omega] at this; exact this.symm
        have hδ_nxt : apNxt w δ = 2 := by
          have := apOne_getD (w := w) (x := δ) (by omega) (by rw [hc.1]; omega)
          rw [show δ - 1 = d.val by omega] at this; rw [← this, hdv]
        have hδ_last : δ = (apMid w).getD ((apMid w).length - 1) 0 :=
          (apIsLast hc hn hδm).mp hδ_nxt
        have hδ_pos : w.getD (apMid w).length 0 = δ := by
          have h1 := apGetD_mid hc hn (i := (apMid w).length - 1) (by omega)
          rw [show 1 + ((apMid w).length - 1) = (apMid w).length by omega] at h1
          rw [hδ_last]; exact h1
        have hc2_pos : w.getD 1 0 = c2 := by
          have := apOne_getD (w := w) (x := 1) (by omega) (by rw [hc.1]; omega)
          rw [show (1:ℕ) - 1 = 0 by omega, apNxt_one hc hn] at this; exact this.symm
        obtain ⟨ib, hib, hβi, hβidx⟩ := apIdx_mid_val hc hn hβm
        obtain ⟨ig, hig, hγi, hγidx⟩ := apIdx_mid_val hc hn hγm
        have hβ_notlast : ib + 1 < (apMid w).length := by
          by_contra hcon
          have : ib = (apMid w).length - 1 := by omega
          subst this
          have := apNxt_last_mid hc hn hmid
          rw [hβi, hB_nxt] at this; omega
        have hγ_notlast : ig + 1 < (apMid w).length := by
          by_contra hcon
          have : ig = (apMid w).length - 1 := by omega
          subst this
          have := apNxt_last_mid hc hn hmid
          rw [hγi, hC_nxt] at this; omega
        have hβ_getD : w.getD (1 + ib) 0 = β := by rw [apGetD_mid hc hn hib, hβi]
        have hγ_getD : w.getD (1 + ig) 0 = γ := by rw [apGetD_mid hc hn hig, hγi]
        have hB_getD : w.getD (1 + (ib + 1)) 0 = B := by
          rw [apGetD_mid hc hn hβ_notlast, ← apNxt_mid_next hc hn hβ_notlast, hβi, hB_nxt]
        have hC_getD : w.getD (1 + (ig + 1)) 0 = C := by
          rw [apGetD_mid hc hn hγ_notlast, ← apNxt_mid_next hc hn hγ_notlast, hγi, hC_nxt]
        have hC_ne_γ : C ≠ γ := by
          intro h
          have e : w.getD (1 + (ig + 1)) 0 = w.getD (1 + ig) 0 := by rw [hC_getD, hγ_getD, h]
          have := apGetD_inj hnd (by rw [hc.1]; omega) (by rw [hc.1]; omega) e
          omega
        -- Case 1: C < γ
        by_cases hCγ : C < γ
        · have hC_ne_δ : C ≠ δ := by omega
          have hig2 : 1 + (ig + 1) < (apMid w).length := by
            by_contra hcon
            have : 1 + (ig + 1) = (apMid w).length := by omega
            rw [this] at hC_getD
            rw [hδ_pos] at hC_getD
            exact hC_ne_δ hC_getD.symm
          apply apRot0_1324 hr
          apply apC1324_of (a := 0) (b := 1 + ig) (c := 1 + (ig + 1)) (d := (apMid w).length)
            (by omega) (by omega) hig2 (by rw [hc.1]; omega)
          · rw [hc.2.2, hC_getD]; omega
          · rw [hC_getD, hγ_getD]; omega
          · rw [hγ_getD, hδ_pos]; omega
        · -- Case 2: γ < C
          have hγltC : γ < C := by omega
          by_cases hord : ig < ib
          · -- Subcase 2a: pos(γ) < pos(β), so (1, γ, β, B) is 1324 in w
            apply apRot0_1324 hr
            apply apC1324_of (a := 0) (b := 1 + ig) (c := 1 + ib) (d := 1 + (ib + 1))
              (by omega) (by omega) (by omega) (by rw [hc.1]; omega)
            · rw [hc.2.2, hβ_getD]; omega
            · rw [hβ_getD, hγ_getD]; omega
            · rw [hγ_getD, hB_getD]; omega
          · -- Subcase 2b: pos(β) < pos(γ)
            have hibne : ib ≠ ig := by
              intro h; subst h; rw [hβi] at hγi; omega
            have hiblt : ib < ig := by omega
            have hibpos : 0 < ib := by
              by_contra h0
              have : ib = 0 := by omega
              subst this
              rw [show 1 + 0 = 1 by omega, hc2_pos] at hβ_getD
              omega
            by_cases hc2B : c2 < B
            · -- (1, c2, β, B) is 1324 in w
              apply apRot0_1324 hr
              apply apC1324_of (a := 0) (b := 1) (c := 1 + ib) (d := 1 + (ib + 1))
                (by omega) (by omega) (by omega) (by rw [hc.1]; omega)
              · rw [hc.2.2, hβ_getD]; omega
              · rw [hβ_getD, hc2_pos]; omega
              · rw [hc2_pos, hB_getD]; omega
            · -- B < c2: (β, B, γ, c2) is 1324 in w.rotate (1 + ib)
              have hBnec2 : B ≠ c2 := by
                intro he
                have := apGetD_inj (apNodup (apOne_mem hc)) (by omega) (by omega) he
                omega
              have hBltc2 : B < c2 := by omega
              have hBneγ : B ≠ γ := by omega
              have hib1lt : ib + 1 < ig := by
                by_contra hcon
                have : ib + 1 = ig := by omega
                rw [this] at hB_getD
                rw [hγ_getD] at hB_getD
                exact hBneγ hB_getD.symm
              set r := 1 + ib
              apply hr r
              have hrl : (w.rotate r).length = n := by rw [apRot_len, hc.1]
              have r0 : (w.rotate r).getD 0 0 = β := by
                rw [apRot_getD _ _ (by rw [hc.1]; omega), hc.1, Nat.zero_add,
                  Nat.mod_eq_of_lt (by omega), hβ_getD]
              have r1 : (w.rotate r).getD 1 0 = B := by
                rw [apRot_getD _ _ (by rw [hc.1]; omega), hc.1,
                  Nat.mod_eq_of_lt (by omega), show 1 + r = 1 + (ib + 1) by omega, hB_getD]
              have r2 : (w.rotate r).getD (ig - ib) 0 = γ := by
                rw [apRot_getD _ _ (by rw [hc.1]; omega), hc.1,
                  show ig - ib + r = 1 + ig by omega, Nat.mod_eq_of_lt (by omega), hγ_getD]
              have r3 : (w.rotate r).getD (n - r + 1) 0 = c2 := by
                rw [apRot_getD _ _ (by rw [hc.1]; omega), hc.1,
                  show n - r + 1 + r = n + 1 by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega), hc2_pos]
              apply apC1324_of (a := 0) (b := 1) (c := ig - ib) (d := n - r + 1)
                (by omega) (by omega) (by omega) (by omega)
              · rw [r0, r2]; omega
              · rw [r2, r1]; omega
              · rw [r1, r3]; omega

/-! Part 22: expansion map and Lemma 2.2 -/

theorem apTail_perm {k : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 1 ≤ k) :
    v.tail.Perm (List.range' 2 (k - 1)) := by
  have hne := apNe_nil hc hk
  have hv : v = 1 :: v.tail := by
    cases v with
    | nil => exact absurd rfl hne
    | cons a t =>
      have h1 : a = 1 := apHead hc hne
      rw [h1]; rfl
  have hperm := hc.2.1
  rw [hv, show k = (k - 1) + 1 by omega, List.range'_succ] at hperm
  exact hperm.cons_inv

theorem apMap_add_range' (s l m : ℕ) :
    (List.range' s l).map (fun x => x + m) = List.range' (s + m) l := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih =>
    simp only [List.range'_succ, List.map_cons]
    rw [ih (s + 1), show s + 1 + m = s + m + 1 by omega]

theorem apExp_len {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (apExp m v).length = k + m := by
  unfold apExp
  simp only [List.length_cons, List.length_append, List.length_map, List.length_tail,
    List.length_range', hc.1]
  omega

theorem apExp_cyc {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    apCyc (k + m) (apExp m v) := by
  refine ⟨apExp_len hc hk hm, ?_, rfl⟩
  have htp := apTail_perm hc hk
  have hmap : (v.tail.map (fun x => x + m)).Perm (List.range' (m + 2) (k - 1)) := by
    have h1 := htp.map (fun x => x + m)
    rw [apMap_add_range', show 2 + m = m + 2 by omega] at h1
    exact h1
  unfold apExp
  have hcat : (1 :: ((v.tail.map (fun x => x + m)) ++ 2 :: List.range' 3 (m - 1))).Perm
      (1 :: (List.range' (m + 2) (k - 1) ++ 2 :: List.range' 3 (m - 1))) :=
    (hmap.append_right _).cons 1
  apply hcat.trans
  have hsw : (1 :: (List.range' (m + 2) (k - 1) ++ 2 :: List.range' 3 (m - 1))).Perm
      (1 :: (2 :: List.range' 3 (m - 1) ++ List.range' (m + 2) (k - 1))) :=
    List.perm_append_comm.cons 1
  apply hsw.trans
  have hr : 1 :: (2 :: List.range' 3 (m - 1) ++ List.range' (m + 2) (k - 1)) =
      List.range' 1 (k + m) := by
    have e1 : 2 :: List.range' 3 (m - 1) = List.range' 2 m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, List.range'_succ]
    have e2 : 1 :: List.range' 2 m = List.range' 1 (m + 1) := by
      rw [List.range'_succ]
    rw [e1, ← List.cons_append, e2]
    have e3 := (List.range'_append (s := 1) (m := m + 1) (n := k - 1) (step := 1)).symm
    rw [show 1 + 1 * (m + 1) = m + 2 by omega, show m + 1 + (k - 1) = k + m by omega] at e3
    exact e3.symm
  rw [hr]

theorem apExp_mid {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    apMid (apExp m v) = v.tail.map (fun x => x + m) := by
  have hnot2 : 2 ∉ v.tail.map (fun x => x + m) := by
    intro h
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
    have htp := apTail_perm hc hk
    have hxm : x ∈ List.range' 2 (k - 1) := htp.subset hx
    rw [List.mem_range'_1] at hxm
    omega
  have hd : (apExp m v).drop 1 = (v.tail.map (fun x => x + m)) ++ 2 :: List.range' 3 (m - 1) := rfl
  unfold apMid
  rw [hd, List.idxOf_append_of_notMem hnot2, List.idxOf_cons_self, Nat.add_zero]
  exact List.take_left

theorem apExp_tail {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    apTail (apExp m v) = List.range' 3 (m - 1) := by
  have hnot2 : 2 ∉ v.tail.map (fun x => x + m) := by
    intro h
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
    have htp := apTail_perm hc hk
    have hxm : x ∈ List.range' 2 (k - 1) := htp.subset hx
    rw [List.mem_range'_1] at hxm
    omega
  have hd : (apExp m v).drop 1 = (v.tail.map (fun x => x + m)) ++ 2 :: List.range' 3 (m - 1) := rfl
  unfold apTail
  rw [hd, List.idxOf_append_of_notMem hnot2, List.idxOf_cons_self, Nat.add_zero]
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  have e : (v.tail.map (fun x => x + m)).length + 1 - (v.tail.map (fun x => x + m)).length = 1 := by omega
  rw [e]
  rfl

theorem apExp_M {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    apM (apExp m v) = m := by
  unfold apM
  rw [apExp_tail hc hk hm, List.length_range']
  omega

theorem apExp_red {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    apRed (apExp m v) = v := by
  unfold apRed
  rw [apExp_mid hc hk hm, apExp_M hc hk hm, List.map_map]
  have hcomp : ((fun x => x - m) ∘ (fun x => x + m)) = id := by
    funext x; simp
  rw [hcomp, List.map_id]
  have hne := apNe_nil hc hk
  cases v with
  | nil => exact absurd rfl hne
  | cons a t =>
    have h1 : a = 1 := apHead hc hne
    rw [h1]; rfl

theorem apRed_exp {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (hr : apRotOK w)
    (hmid : apMid w ≠ []) : apExp (apM w) (apRed w) = w := by
  unfold apExp apRed
  simp only [List.tail_cons, List.map_map]
  have hmap : (apMid w).map ((fun x => x + apM w) ∘ (fun x => x - apM w)) = apMid w := by
    conv_rhs => rw [← List.map_id (apMid w)]
    apply List.map_congr_left
    intro x hx
    have := apMid_big hc hn hr hmid hx
    simp only [Function.comp_apply, id_eq]
    omega
  rw [hmap]
  have hm : apM w - 1 = (apTail w).length := by unfold apM; omega
  rw [hm, ← apTail_form hc hn hr hmid]
  exact (apSplit hc hn).symm

/-- getD values in apExp m v -/
theorem apExp_getD_mid {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 2 ≤ k) (hm : 1 ≤ m)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < k) : (apExp m v).getD q 0 = v.getD q 0 + m := by
  have hce := apExp_cyc hc (by omega) hm
  have hmid := apExp_mid hc (by omega) hm
  have hml : (apMid (apExp m v)).length = k - 1 := by
    rw [hmid, List.length_map, List.length_tail, hc.1]
  have h1 := apGetD_mid hce (by omega) (i := q - 1) (by omega)
  rw [show 1 + (q - 1) = q by omega, hmid] at h1
  rw [h1]
  have hi : q - 1 < v.tail.length := by rw [List.length_tail, hc.1]; omega
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have hne := apNe_nil hc (by omega)
  have hv : v = 1 :: v.tail := by
    cases v with
    | nil => exact absurd rfl hne
    | cons a t =>
      have h1 : a = 1 := apHead hc hne
      rw [h1]; rfl
  have e : v.getD q 0 = v.tail.getD (q - 1) 0 := by
    conv_lhs => rw [hv]
    rw [show q = (q - 1) + 1 by omega]; rfl
  rw [e, List.getD_eq_getElem _ _ hi]

theorem apExp_getD_S {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 2 ≤ k) (hm : 1 ≤ m)
    {q : ℕ} (hq1 : k ≤ q) (hq2 : q < k + m) : (apExp m v).getD q 0 = q - k + 2 := by
  have hce := apExp_cyc hc (by omega) hm
  have hmid := apExp_mid hc (by omega) hm
  have htl := apExp_tail hc (by omega) hm
  have hml : (apMid (apExp m v)).length = k - 1 := by
    rw [hmid, List.length_map, List.length_tail, hc.1]
  by_cases hqk : q = k
  · rw [hqk]
    have h2 := apGetD_pos2 hce (by omega)
    rw [show 1 + (apMid (apExp m v)).length = k by omega] at h2
    rw [h2]; omega
  · have hi : q - k - 1 < (apTail (apExp m v)).length := by rw [htl, List.length_range']; omega
    have h3 := apGetD_tail hce (by omega) (i := q - k - 1) hi
    rw [show 2 + (apMid (apExp m v)).length + (q - k - 1) = q by omega] at h3
    rw [h3]
    have e : (apTail (apExp m v)).getD (q - k - 1) 0 =
        (List.range' 3 (m - 1)).getD (q - k - 1) 0 := by rw [htl]
    rw [e, List.getD_eq_getElem _ _ (by rw [List.length_range']; omega), List.getElem_range']
    omega

theorem apExp_val_mid_ge {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 2 ≤ k) (hm : 1 ≤ m)
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < k) : m + 2 ≤ (apExp m v).getD q 0 := by
  rw [apExp_getD_mid hc hk hm hq1 hq2]
  have hmem : v.getD q 0 ∈ v := apGetD_mem (by rw [hc.1]; omega)
  have hne1 : v.getD q 0 ≠ 1 := by
    intro h
    have e : v.getD q 0 = v.getD 0 0 := by rw [h, hc.2.2]
    have := apGetD_inj (apNodup hc.2.1) (by rw [hc.1]; omega) (by rw [hc.1]; omega) e
    omega
  have hb := (apMem hc.2.1 _).mp hmem
  omega

/-- helper: projection of a 1324 in w.rotate r whose 4 absolute positions all lie in [0, k-1] -/
theorem apExp_proj_M {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hrv : apRotOK v) {r qa qb qc qd : ℕ} (hrlt : r < k + m)
    (hqa : qa < k) (hqb : qb < k) (hqc : qc < k) (hqd : qd < k)
    (oab : apRP (k + m) r qa < apRP (k + m) r qb)
    (obc : apRP (k + m) r qb < apRP (k + m) r qc)
    (ocd : apRP (k + m) r qc < apRP (k + m) r qd)
    (h1 : (apExp m v).getD qa 0 < (apExp m v).getD qc 0)
    (h2 : (apExp m v).getD qc 0 < (apExp m v).getD qb 0)
    (h3 : (apExp m v).getD qb 0 < (apExp m v).getD qd 0) : False := by
  let r' := if r < k then r else 0
  have hr' : r' < k := by show (if r < k then r else 0) < k; split <;> omega
  have ord : ∀ q1 q2, q1 < k → q2 < k →
      apRP (k + m) r q1 < apRP (k + m) r q2 → apRP k r' q1 < apRP k r' q2 := by
    intro q1 q2 hq1 hq2 hlt
    show apRP k (if r < k then r else 0) q1 < apRP k (if r < k then r else 0) q2
    by_cases hrk : r < k
    · simp only [hrk, ite_true]
      unfold apRP at hlt ⊢
      by_cases c1 : r ≤ q1 <;> by_cases c2 : r ≤ q2 <;> simp only [c1, c2, ite_true, ite_false] at hlt ⊢ <;> omega
    · simp only [hrk, ite_false]
      unfold apRP at hlt ⊢
      have n1 : ¬ r ≤ q1 := by omega
      have n2 : ¬ r ≤ q2 := by omega
      simp only [n1, n2, Nat.zero_le, ite_true, ite_false, Nat.sub_zero] at hlt ⊢
      omega
  have val_lt : ∀ q1 q2, q1 < k → q2 < k →
      (apExp m v).getD q1 0 < (apExp m v).getD q2 0 → v.getD q1 0 < v.getD q2 0 := by
    intro q1 q2 hq1 hq2 hlt
    have hv1 : ∀ q, q < k → (q = 0 ∧ (apExp m v).getD q 0 = 1 ∧ v.getD q 0 = 1) ∨
        (1 ≤ q ∧ (apExp m v).getD q 0 = v.getD q 0 + m ∧ 2 ≤ v.getD q 0) := by
      intro q hq
      by_cases h0 : q = 0
      · left; subst h0; exact ⟨rfl, rfl, hc.2.2⟩
      · right
        have hg := apExp_getD_mid hc hk hm (by omega) hq
        have hb := apExp_val_mid_ge hc hk hm (by omega) hq
        exact ⟨by omega, hg, by omega⟩
    rcases hv1 q1 hq1 with ⟨_, e1, f1⟩ | ⟨_, e1, f1⟩ <;>
      rcases hv1 q2 hq2 with ⟨_, e2, f2⟩ | ⟨_, e2, f2⟩ <;> omega
  apply hrv r'
  have hrl : (v.rotate r').length = k := by rw [apRot_len, hc.1]
  apply apC1324_of (a := apRP k r' qa) (b := apRP k r' qb) (c := apRP k r' qc) (d := apRP k r' qd)
    (ord qa qb hqa hqb oab) (ord qb qc hqb hqc obc) (ord qc qd hqc hqd ocd)
    (by rw [hrl]; exact apRP_lt hr' hqd)
  · rw [apRP_getD hc.1 hr' hqa, apRP_getD hc.1 hr' hqc]; exact val_lt qa qc hqa hqc h1
  · rw [apRP_getD hc.1 hr' hqc, apRP_getD hc.1 hr' hqb]; exact val_lt qc qb hqc hqb h2
  · rw [apRP_getD hc.1 hr' hqb, apRP_getD hc.1 hr' hqd]; exact val_lt qb qd hqb hqd h3

theorem apExp_rotOK {k m : ℕ} {v : List ℕ} (hc : apCyc k v) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hrv : apRotOK v) : apRotOK (apExp m v) := by
  intro r hbad
  set w := apExp m v
  set n := k + m
  have hwl : w.length = n := apExp_len hc (by omega) hm
  set r' := r % n
  have hr' : r' < n := Nat.mod_lt _ (by omega)
  have hrot : w.rotate r = w.rotate r' := by
    rw [show r' = r % w.length by rw [hwl]]; exact (List.rotate_mod _ _).symm
  rw [hrot] at hbad
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := hbad
  simp only [apGet_getD] at h1 h2 h3
  have hrl : (w.rotate r').length = n := by rw [apRot_len, hwl]
  have ha : a.val < n := by have := a.isLt; omega
  have hb : b.val < n := by have := b.isLt; omega
  have hcc : c.val < n := by have := c.isLt; omega
  have hd : d.val < n := by have := d.isLt; omega
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  set qa := (a.val + r') % n
  set qb := (b.val + r') % n
  set qc := (c.val + r') % n
  set qd := (d.val + r') % n
  have hqa : qa < n := Nat.mod_lt _ (by omega)
  have hqb : qb < n := Nat.mod_lt _ (by omega)
  have hqc : qc < n := Nat.mod_lt _ (by omega)
  have hqd : qd < n := Nat.mod_lt _ (by omega)
  have habs : ∀ t : Fin (w.rotate r').length, (w.rotate r').getD t.val 0 = w.getD ((t.val + r') % n) 0 := by
    intro t
    have ht : t.val < w.length := by have := t.isLt; omega
    rw [apRot_getD _ _ ht, hwl]
  rw [habs a, habs c] at h1
  rw [habs c, habs b] at h2
  rw [habs b, habs d] at h3
  change w.getD qa 0 < w.getD qc 0 at h1
  change w.getD qc 0 < w.getD qb 0 at h2
  change w.getD qb 0 < w.getD qd 0 at h3
  have oab : apRP n r' qa < apRP n r' qb := apRP_lt_of_lt hr' hqa hqb rfl rfl hab' hb
  have obc : apRP n r' qb < apRP n r' qc := apRP_lt_of_lt hr' hqb hqc rfl rfl hbc' hcc
  have ocd : apRP n r' qc < apRP n r' qd := apRP_lt_of_lt hr' hqc hqd rfl rfl hcd' hd
  have h0val : w.getD 0 0 = 1 := rfl
  -- Case A: qd ≥ k (vd ∈ S)
  by_cases hqdS : k ≤ qd
  · have hvd : w.getD qd 0 ≤ m + 1 := by rw [apExp_getD_S hc hk hm hqdS hqd]; omega
    have hqa0S : qa = 0 ∨ k ≤ qa := by
      by_contra hcon; push Not at hcon
      have hv := apExp_val_mid_ge hc hk hm (q := qa) (by omega) (by omega)
      change m + 2 ≤ w.getD qa 0 at hv; omega
    have hqb0S : qb = 0 ∨ k ≤ qb := by
      by_contra hcon; push Not at hcon
      have hv := apExp_val_mid_ge hc hk hm (q := qb) (by omega) (by omega)
      change m + 2 ≤ w.getD qb 0 at hv; omega
    have hqc0S : qc = 0 ∨ k ≤ qc := by
      by_contra hcon; push Not at hcon
      have hv := apExp_val_mid_ge hc hk hm (q := qc) (by omega) (by omega)
      change m + 2 ≤ w.getD qc 0 at hv; omega
    have hvalS : ∀ q, q < n → (q = 0 ∨ k ≤ q) →
        w.getD q 0 = if q = 0 then 1 else q - k + 2 := by
      intro q hqn hq
      rcases hq with hq0 | hqk
      · rw [hq0, if_pos rfl]; exact h0val
      · rw [if_neg (by omega)]; exact apExp_getD_S hc hk hm hqk hqn
    rw [hvalS qa hqa hqa0S, hvalS qc hqc hqc0S] at h1
    rw [hvalS qc hqc hqc0S, hvalS qb hqb hqb0S] at h2
    rw [hvalS qb hqb hqb0S, hvalS qd hqd (Or.inr hqdS)] at h3
    unfold apRP at oab obc ocd
    split_ifs at oab obc ocd h1 h2 h3 <;> omega
  · -- Case B: qd < k
    push Not at hqdS
    by_cases hall : qa < k ∧ qb < k ∧ qc < k
    · exact apExp_proj_M hc hk hm hrv hr' hall.1 hall.2.1 hall.2.2 hqdS oab obc ocd h1 h2 h3
    · by_cases hqbS : k ≤ qb
      · have hvb : w.getD qb 0 = qb - k + 2 := apExp_getD_S hc hk hm hqbS hqb
        have hqc0S : qc = 0 ∨ k ≤ qc := by
          by_contra hcon; push Not at hcon
          have hv := apExp_val_mid_ge hc hk hm (q := qc) (by omega) (by omega)
          change m + 2 ≤ w.getD qc 0 at hv; omega
        rcases hqc0S with hqc0 | hqcS
        · have hce := apExp_cyc hc (by omega) hm
          have hpos : 1 ≤ w.getD qa 0 := ((apMem hce.2.1 _).mp (apGetD_mem (by rw [hwl]; exact hqa))).1
          rw [hqc0, h0val] at h1; omega
        · have hvc : w.getD qc 0 = qc - k + 2 := apExp_getD_S hc hk hm hqcS hqc
          unfold apRP at obc ocd
          by_cases c2 : r' ≤ qb <;> by_cases c3 : r' ≤ qc <;> by_cases c4 : r' ≤ qd <;>
            simp only [c2, c3, c4, ite_true, ite_false] at obc ocd <;> omega
      · push Not at hqbS
        by_cases hqcS : k ≤ qc
        · have hvc : w.getD qc 0 = qc - k + 2 := apExp_getD_S hc hk hm hqcS hqc
          have hqb0 : qb ≠ 0 := by
            intro h0; rw [h0, h0val] at h2; omega
          have hqd0 : qd ≠ 0 := by
            intro h0; rw [h0, h0val] at h3; omega
          have hr1 : 1 ≤ r' ∧ r' ≤ qb := by
            unfold apRP at obc ocd
            by_cases c2 : r' ≤ qb <;> by_cases c3 : r' ≤ qc <;> by_cases c4 : r' ≤ qd <;>
              simp only [c2, c3, c4, ite_true, ite_false] at obc ocd <;> omega
          have hqaM : r' ≤ qa ∧ qa < qb := by
            unfold apRP at oab
            by_cases c1 : r' ≤ qa <;> by_cases c2 : r' ≤ qb <;>
              simp only [c1, c2, ite_true, ite_false] at oab <;> omega
          have hv := apExp_val_mid_ge hc hk hm (q := qa) (by omega) (by omega)
          change m + 2 ≤ w.getD qa 0 at hv; omega
        · push Not at hqcS
          have hqaS : k ≤ qa := by omega
          have hrpos : 1 ≤ r' := by
            unfold apRP at oab
            by_cases c1 : r' ≤ qa <;> by_cases c2 : r' ≤ qb <;>
              simp only [c1, c2, ite_true, ite_false] at oab <;> omega
          have o0b : apRP n r' 0 < apRP n r' qb := by
            have hqb0 : qb ≠ 0 := by
              intro h0; rw [h0, h0val] at h2; omega
            unfold apRP at oab ⊢
            by_cases c1 : r' ≤ qa <;> by_cases c2 : r' ≤ qb <;>
              simp only [c1, c2, show ¬ r' ≤ 0 by omega, ite_true, ite_false] at oab ⊢ <;> omega
          have h1' : w.getD 0 0 < w.getD qc 0 := by
            have hqc0 : qc ≠ 0 := by
              intro h0
              have hce := apExp_cyc hc (by omega) hm
              have hpos : 1 ≤ w.getD qa 0 := ((apMem hce.2.1 _).mp (apGetD_mem (by rw [hwl]; exact hqa))).1
              rw [h0, h0val] at h1; omega
            have hv := apExp_val_mid_ge hc hk hm (q := qc) (by omega) hqcS
            change m + 2 ≤ w.getD qc 0 at hv
            rw [h0val]; omega
          exact apExp_proj_M hc hk hm hrv hr' (by omega) hqbS hqcS hqdS o0b obc ocd h1' h2 h3

theorem apExp_good {k m : ℕ} {v : List ℕ} (hv : v ∈ apGood k) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    apExp m v ∈ apGood (k + m) := by
  obtain ⟨hc, h2431, hrot⟩ := hv
  have hce := apExp_cyc hc (by omega) hm
  have hrote := apExp_rotOK hc hk hm hrot
  have hmid : apMid (apExp m v) ≠ [] := by
    rw [apExp_mid hc (by omega) hm]
    intro h
    have hl := congrArg List.length h
    simp only [List.length_map, List.length_tail, hc.1, List.length_nil] at hl
    omega
  refine ⟨hce, ?_, hrote⟩
  intro hbad
  have := ap2431_full_desc hce (by omega) hrote hmid hbad
  rw [apExp_red hc (by omega) hm] at this
  exact h2431 this

theorem apRed_good {n : ℕ} {w : List ℕ} (hw : w ∈ apGood n) (hn : 2 ≤ n) (hmid : apMid w ≠ []) :
    apRed w ∈ apGood ((apMid w).length + 1) := by
  obtain ⟨hc, h2431, hrot⟩ := hw
  refine ⟨apRed_cyc hc hn hrot hmid, ?_, apRed_rotOK hc hn hrot hmid⟩
  intro hbad
  exact h2431 (ap2431_lift hc hn hrot hmid hbad)

/-- Lemma 2.2: for 2 ≤ k < n, the avoiders with 2 at 0-based index k have cardinality apCnt k -/
theorem apLemma22 {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    ({w ∈ apGood n | w.idxOf 2 = k}).ncard = apCnt k := by
  unfold apCnt
  apply Set.ncard_congr (fun w _ => apRed w)
  · intro w hw
    obtain ⟨hwg, hidx⟩ := hw
    have hsi := apSplit_idx hwg.1 (by omega)
    have hml : (apMid w).length = k - 1 := by omega
    have hmid : apMid w ≠ [] := by
      intro h; rw [h] at hml; simp at hml; omega
    have hr := apRed_good hwg (by omega) hmid
    rwa [show (apMid w).length + 1 = k by omega] at hr
  · intro a b ha hb hab
    have ha2 : a.idxOf 2 = k := ha.2
    have hb2 : b.idxOf 2 = k := hb.2
    have ha_si := apSplit_idx ha.1.1 (by omega)
    have hb_si := apSplit_idx hb.1.1 (by omega)
    have ha_mid : apMid a ≠ [] := by intro h; rw [h] at ha_si; simp at ha_si; omega
    have hb_mid : apMid b ≠ [] := by intro h; rw [h] at hb_si; simp at hb_si; omega
    have ha_sl := apSplit_len ha.1.1 (by omega)
    have hb_sl := apSplit_len hb.1.1 (by omega)
    have hm_eq : apM a = apM b := by unfold apM; omega
    have ea := apRed_exp ha.1.1 (by omega) ha.1.2.2 ha_mid
    have eb := apRed_exp hb.1.1 (by omega) hb.1.2.2 hb_mid
    rw [← ea, ← eb, hm_eq, hab]
  · intro v hv
    have hm : 1 ≤ n - k := by omega
    have hce := apExp_cyc hv.1 (by omega) hm
    have hg := apExp_good hv hk2 hm
    rw [show k + (n - k) = n by omega] at hg hce
    refine ⟨apExp (n - k) v, ⟨hg, ?_⟩, apExp_red hv.1 (by omega) hm⟩
    rw [apSplit_idx hce (by omega), apExp_mid hv.1 (by omega) hm,
      List.length_map, List.length_tail, hv.1.1]
    omega

/-! Part 23: the 2-second cases (Lemmas 2.3, 2.4, 2.5) -/

theorem apGetD_idxOf {n : ℕ} {w : List ℕ} (hc : apCyc n w) {x i : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hi : w.idxOf x = i) : w.getD i 0 = x := by
  have hmem : x ∈ w := (apMem hc.2.1 x).mpr ⟨hx1, hxn⟩
  have hlt : w.idxOf x < w.length := List.idxOf_lt_length_of_mem hmem
  rw [← hi, List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

theorem apNxt_of_idxOf {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 1 ≤ n) {x i : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hi : w.idxOf x = i) :
    apNxt w x = w.getD ((i + 1) % n) 0 := by
  have hmem : x ∈ w := (apMem hc.2.1 x).mpr ⟨hx1, hxn⟩
  have hilt : i < n := by rw [← hi, ← hc.1]; exact List.idxOf_lt_length_of_mem hmem
  have hg := apGetD_idxOf hc hx1 hxn hi
  conv_lhs => rw [← hg]
  exact apNxt_pos hc hn hilt

def apIns2 (v : List ℕ) : List ℕ :=
  1 :: 2 :: v.tail.map (fun x => x + 1)

def apDel2 (w : List ℕ) : List ℕ :=
  1 :: (w.drop 2).map (fun x => x - 1)

theorem apIns2_len {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 1 ≤ m) :
    (apIns2 v).length = m + 1 := by
  unfold apIns2
  simp only [List.length_cons, List.length_map, List.length_tail, hc.1]
  omega

theorem apIns2_cyc {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 1 ≤ m) :
    apCyc (m + 1) (apIns2 v) := by
  refine ⟨apIns2_len hc hm, ?_, rfl⟩
  have htp := apTail_perm hc hm
  have hmap : (v.tail.map (fun x => x + 1)).Perm (List.range' 3 (m - 1)) := by
    have h1 := htp.map (fun x => x + 1)
    rw [apMap_add_range'] at h1
    exact h1
  unfold apIns2
  have h2 := (hmap.cons 2).cons 1
  have hr : 1 :: 2 :: List.range' 3 (m - 1) = List.range' 1 (m + 1) := by
    have e1 : 2 :: List.range' 3 (m - 1) = List.range' 2 m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, List.range'_succ]
    rw [e1, List.range'_succ]
  rwa [hr] at h2

theorem apIns2_del2 {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 1 ≤ m) :
    apDel2 (apIns2 v) = v := by
  unfold apDel2 apIns2
  have hd : (1 :: 2 :: v.tail.map (fun x => x + 1)).drop 2 = v.tail.map (fun x => x + 1) := rfl
  rw [hd, List.map_map]
  have hcomp : ((fun x => x - 1) ∘ (fun x => x + 1)) = id := by funext x; simp
  rw [hcomp, List.map_id]
  have hne := apNe_nil hc hm
  cases v with
  | nil => exact absurd rfl hne
  | cons a t =>
    have h1 : a = 1 := apHead hc hne
    rw [h1]; rfl

theorem apDel2_ins2 {n : ℕ} {w : List ℕ} (hc : apCyc n w) (hn : 2 ≤ n) (h2 : w.idxOf 2 = 1) :
    apIns2 (apDel2 w) = w := by
  have h1 : w.getD 0 0 = 1 := hc.2.2
  have hw2 : w.getD 1 0 = 2 := apGetD_idxOf hc (by omega) (by omega) h2
  cases w with
  | nil => have hl := hc.1; simp at hl; omega
  | cons a l1 =>
    cases l1 with
    | nil => have hl := hc.1; simp at hl; omega
    | cons b t =>
      have ha : a = 1 := h1
      have hb : b = 2 := hw2
      subst ha; subst hb
      unfold apIns2 apDel2
      simp only [List.drop_succ_cons, List.drop_zero, List.tail_cons, List.map_map]
      congr 2
      conv_rhs => rw [← List.map_id t]
      apply List.map_congr_left
      intro x hx
      have hxm : x ∈ 1 :: 2 :: t := List.mem_cons_of_mem 1 (List.mem_cons_of_mem 2 hx)
      have hbnd := (apMem hc.2.1 x).mp hxm
      simp only [Function.comp_apply, id_eq]
      omega

theorem apIns2_getD_ge2 {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 2 ≤ m)
    {q : ℕ} (hq1 : 2 ≤ q) (hq2 : q < m + 1) :
    (apIns2 v).getD q 0 = v.getD (q - 1) 0 + 1 := by
  unfold apIns2
  have hne := apNe_nil hc (by omega)
  have hv : v = 1 :: v.tail := by
    cases v with
    | nil => exact absurd rfl hne
    | cons a t => have h1 : a = 1 := apHead hc hne; rw [h1]; rfl
  have hi : q - 2 < v.tail.length := by rw [List.length_tail, hc.1]; omega
  have e1 : (1 :: 2 :: v.tail.map (fun x => x + 1)).getD q 0 =
      (v.tail.map (fun x => x + 1)).getD (q - 2) 0 := by
    rw [show q = (q - 2) + 2 by omega]; rfl
  have e2 : v.getD (q - 1) 0 = v.tail.getD (q - 2) 0 := by
    conv_lhs => rw [hv]
    rw [show q - 1 = (q - 2) + 1 by omega]; rfl
  rw [e1, e2, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

theorem apIns2_val_ge3 {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 2 ≤ m)
    {q : ℕ} (hq1 : 2 ≤ q) (hq2 : q < m + 1) : 3 ≤ (apIns2 v).getD q 0 := by
  rw [apIns2_getD_ge2 hc hm hq1 hq2]
  have hmem : v.getD (q - 1) 0 ∈ v := apGetD_mem (by rw [hc.1]; omega)
  have hne1 : v.getD (q - 1) 0 ≠ 1 := by
    intro h
    have e : v.getD (q - 1) 0 = v.getD 0 0 := by rw [h, hc.2.2]
    have := apGetD_inj (apNodup hc.2.1) (by rw [hc.1]; omega) (by rw [hc.1]; omega) e
    omega
  have hb := (apMem hc.2.1 _).mp hmem
  omega

theorem apIns2_rotOK_mp {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 2 ≤ m)
    (hrw : apRotOK (apIns2 v)) : apRotOK v := by
  intro r hbad
  set w := apIns2 v
  have hwl : w.length = m + 1 := apIns2_len hc (by omega)
  set r0 := r % m
  have hr0 : r0 < m := Nat.mod_lt _ (by omega)
  have hrot : v.rotate r = v.rotate r0 := by
    rw [show r0 = r % v.length by rw [hc.1]]; exact (List.rotate_mod _ _).symm
  rw [hrot] at hbad
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := hbad
  simp only [apGet_getD] at h1 h2 h3
  have hrl : (v.rotate r0).length = m := by rw [apRot_len, hc.1]
  have ha : a.val < m := by have := a.isLt; omega
  have hb : b.val < m := by have := b.isLt; omega
  have hcc : c.val < m := by have := c.isLt; omega
  have hd : d.val < m := by have := d.isLt; omega
  set qa := (a.val + r0) % m
  set qb := (b.val + r0) % m
  set qc := (c.val + r0) % m
  set qd := (d.val + r0) % m
  have hqa : qa < m := Nat.mod_lt _ (by omega)
  have hqb : qb < m := Nat.mod_lt _ (by omega)
  have hqc : qc < m := Nat.mod_lt _ (by omega)
  have hqd : qd < m := Nat.mod_lt _ (by omega)
  have habs : ∀ t : Fin (v.rotate r0).length, (v.rotate r0).getD t.val 0 = v.getD ((t.val + r0) % m) 0 := by
    intro t
    have ht : t.val < v.length := by have := t.isLt; have := hc.1; omega
    rw [apRot_getD _ _ ht, hc.1]
  rw [habs a, habs c] at h1; rw [habs c, habs b] at h2; rw [habs b, habs d] at h3
  change v.getD qa 0 < v.getD qc 0 at h1
  change v.getD qc 0 < v.getD qb 0 at h2
  change v.getD qb 0 < v.getD qd 0 at h3
  have oab : apRP m r0 qa < apRP m r0 qb := apRP_lt_of_lt hr0 hqa hqb rfl rfl hab hb
  have obc : apRP m r0 qb < apRP m r0 qc := apRP_lt_of_lt hr0 hqb hqc rfl rfl hbc hcc
  have ocd : apRP m r0 qc < apRP m r0 qd := apRP_lt_of_lt hr0 hqc hqd rfl rfl hcd hd
  let f : ℕ → ℕ := fun q => if q = 0 then 0 else q + 1
  let r' : ℕ := if r0 = 0 then 0 else r0 + 1
  have hr' : r' < m + 1 := by show (if r0 = 0 then 0 else r0 + 1) < m + 1; split <;> omega
  have hf_lt : ∀ q, q < m → f q < m + 1 := by
    intro q hq; show (if q = 0 then 0 else q + 1) < m + 1; split <;> omega
  have hf_ord : ∀ q1 q2, q1 < m → q2 < m →
      apRP m r0 q1 < apRP m r0 q2 → apRP (m + 1) r' (f q1) < apRP (m + 1) r' (f q2) := by
    intro q1 q2 hq1 hq2 hlt
    show apRP (m + 1) (if r0 = 0 then 0 else r0 + 1) (if q1 = 0 then 0 else q1 + 1) <
      apRP (m + 1) (if r0 = 0 then 0 else r0 + 1) (if q2 = 0 then 0 else q2 + 1)
    unfold apRP at hlt ⊢
    split_ifs at hlt ⊢ <;> omega
  have hf_val : ∀ q1 q2, q1 < m → q2 < m →
      v.getD q1 0 < v.getD q2 0 → w.getD (f q1) 0 < w.getD (f q2) 0 := by
    intro q1 q2 hq1 hq2 hlt
    have hv : ∀ q, q < m → (q = 0 ∧ w.getD (f q) 0 = 1 ∧ v.getD q 0 = 1) ∨
        (1 ≤ q ∧ w.getD (f q) 0 = v.getD q 0 + 1 ∧ 2 ≤ v.getD q 0) := by
      intro q hq
      by_cases h0 : q = 0
      · left; subst h0; exact ⟨rfl, rfl, hc.2.2⟩
      · right
        have e : f q = q + 1 := if_neg h0
        have hg : w.getD (q + 1) 0 = v.getD q 0 + 1 := by
          have := apIns2_getD_ge2 hc hm (q := q + 1) (by omega) (by omega)
          rwa [Nat.add_sub_cancel] at this
        have hb : 3 ≤ w.getD (q + 1) 0 := apIns2_val_ge3 hc hm (q := q + 1) (by omega) (by omega)
        rw [e]; exact ⟨by omega, hg, by omega⟩
    rcases hv q1 hq1 with ⟨_, e1, f1⟩ | ⟨_, e1, f1⟩ <;>
      rcases hv q2 hq2 with ⟨_, e2, f2⟩ | ⟨_, e2, f2⟩ <;> omega
  apply hrw r'
  have hrl' : (w.rotate r').length = m + 1 := by rw [apRot_len, hwl]
  apply apC1324_of (a := apRP (m + 1) r' (f qa)) (b := apRP (m + 1) r' (f qb))
    (c := apRP (m + 1) r' (f qc)) (d := apRP (m + 1) r' (f qd))
    (hf_ord qa qb hqa hqb oab) (hf_ord qb qc hqb hqc obc) (hf_ord qc qd hqc hqd ocd)
    (by rw [hrl']; exact apRP_lt hr' (hf_lt qd hqd))
  · rw [apRP_getD hwl hr' (hf_lt qa hqa), apRP_getD hwl hr' (hf_lt qc hqc)]; exact hf_val qa qc hqa hqc h1
  · rw [apRP_getD hwl hr' (hf_lt qc hqc), apRP_getD hwl hr' (hf_lt qb hqb)]; exact hf_val qc qb hqc hqb h2
  · rw [apRP_getD hwl hr' (hf_lt qb hqb), apRP_getD hwl hr' (hf_lt qd hqd)]; exact hf_val qb qd hqb hqd h3

theorem apIns2_rotOK_mpr {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 2 ≤ m)
    (hrv : apRotOK v) : apRotOK (apIns2 v) := by
  intro r hbad
  set w := apIns2 v
  have hwl : w.length = m + 1 := apIns2_len hc (by omega)
  have hcw : apCyc (m + 1) w := apIns2_cyc hc (by omega)
  set r0 := r % (m + 1)
  have hr0 : r0 < m + 1 := Nat.mod_lt _ (by omega)
  have hrot : w.rotate r = w.rotate r0 := by
    rw [show r0 = r % w.length by rw [hwl]]; exact (List.rotate_mod _ _).symm
  rw [hrot] at hbad
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := hbad
  simp only [apGet_getD] at h1 h2 h3
  have hrl : (w.rotate r0).length = m + 1 := by rw [apRot_len, hwl]
  have ha : a.val < m + 1 := by have := a.isLt; omega
  have hb : b.val < m + 1 := by have := b.isLt; omega
  have hcc : c.val < m + 1 := by have := c.isLt; omega
  have hd : d.val < m + 1 := by have := d.isLt; omega
  set qa := (a.val + r0) % (m + 1)
  set qb := (b.val + r0) % (m + 1)
  set qc := (c.val + r0) % (m + 1)
  set qd := (d.val + r0) % (m + 1)
  have hqa : qa < m + 1 := Nat.mod_lt _ (by omega)
  have hqb : qb < m + 1 := Nat.mod_lt _ (by omega)
  have hqc : qc < m + 1 := Nat.mod_lt _ (by omega)
  have hqd : qd < m + 1 := Nat.mod_lt _ (by omega)
  have habs : ∀ t : Fin (w.rotate r0).length, (w.rotate r0).getD t.val 0 = w.getD ((t.val + r0) % (m + 1)) 0 := by
    intro t
    have ht : t.val < w.length := by have := t.isLt; omega
    rw [apRot_getD _ _ ht, hwl]
  rw [habs a, habs c] at h1; rw [habs c, habs b] at h2; rw [habs b, habs d] at h3
  change w.getD qa 0 < w.getD qc 0 at h1
  change w.getD qc 0 < w.getD qb 0 at h2
  change w.getD qb 0 < w.getD qd 0 at h3
  have oab : apRP (m + 1) r0 qa < apRP (m + 1) r0 qb := apRP_lt_of_lt hr0 hqa hqb rfl rfl hab hb
  have obc : apRP (m + 1) r0 qb < apRP (m + 1) r0 qc := apRP_lt_of_lt hr0 hqb hqc rfl rfl hbc hcc
  have ocd : apRP (m + 1) r0 qc < apRP (m + 1) r0 qd := apRP_lt_of_lt hr0 hqc hqd rfl rfl hcd hd
  have h0val : w.getD 0 0 = 1 := rfl
  have h1val : w.getD 1 0 = 2 := rfl
  have hpos : ∀ q, q < m + 1 → 1 ≤ w.getD q 0 := fun q hq =>
    ((apMem hcw.2.1 _).mp (apGetD_mem (by rw [hwl]; exact hq))).1
  have hpos_a := hpos qa hqa
  have hqd1 : qd ≠ 1 := by intro h; rw [h, h1val] at h3; omega
  have hqb1 : qb ≠ 1 := by intro h; rw [h, h1val] at h2; omega
  have hqc1 : qc ≠ 1 := by
    intro h
    rw [h, h1val] at h1
    have hva1 : w.getD qa 0 = 1 := by omega
    have hqa0 : qa = 0 := apGetD_inj (apNodup hcw.2.1) (by rw [hwl]; exact hqa) (by rw [hwl]; omega) (by rw [hva1, h0val])
    rw [hqa0] at oab
    rw [h] at obc
    unfold apRP at oab obc
    split_ifs at oab obc <;> omega
  let g : ℕ → ℕ := fun q => if q = 0 then 0 else q - 1
  let r' : ℕ := if r0 = 0 then 0 else if r0 = 1 then 1 else r0 - 1
  have hr' : r' < m := by show (if r0 = 0 then 0 else if r0 = 1 then 1 else r0 - 1) < m; split_ifs <;> omega
  have hg_lt : ∀ q, q < m + 1 → g q < m := by
    intro q hq; show (if q = 0 then 0 else q - 1) < m; split <;> omega
  have hg_ord : ∀ q1 q2, q1 < m + 1 → q2 < m + 1 → q1 ≠ 1 → q2 ≠ 1 →
      apRP (m + 1) r0 q1 < apRP (m + 1) r0 q2 → apRP m r' (g q1) < apRP m r' (g q2) := by
    intro q1 q2 hq1 hq2 n1 n2 hlt
    show apRP m (if r0 = 0 then 0 else if r0 = 1 then 1 else r0 - 1) (if q1 = 0 then 0 else q1 - 1) <
      apRP m (if r0 = 0 then 0 else if r0 = 1 then 1 else r0 - 1) (if q2 = 0 then 0 else q2 - 1)
    by_cases hr00 : r0 = 0
    · simp only [hr00, ite_true, apRP, Nat.zero_le, Nat.sub_zero] at hlt ⊢; split_ifs <;> omega
    · by_cases hr01 : r0 = 1
      · simp only [hr01, show (1:ℕ) ≠ 0 by omega, ite_false, ite_true, apRP] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
      · simp only [hr00, hr01, ite_false, apRP] at hlt ⊢
        by_cases h10 : q1 = 0 <;> by_cases h20 : q2 = 0 <;>
          simp only [h10, h20, ite_true, ite_false] at hlt ⊢ <;> split_ifs at hlt ⊢ <;> omega
  have hg_val : ∀ q1 q2, q1 < m + 1 → q2 < m + 1 → q1 ≠ 1 → q2 ≠ 1 →
      w.getD q1 0 < w.getD q2 0 → v.getD (g q1) 0 < v.getD (g q2) 0 := by
    intro q1 q2 hq1 hq2 n1 n2 hlt
    have hv : ∀ q, q < m + 1 → q ≠ 1 → (q = 0 ∧ w.getD q 0 = 1 ∧ v.getD (g q) 0 = 1) ∨
        (2 ≤ q ∧ w.getD q 0 = v.getD (g q) 0 + 1 ∧ 2 ≤ v.getD (g q) 0) := by
      intro q hq hnq1
      by_cases h0 : q = 0
      · left; subst h0; exact ⟨rfl, rfl, hc.2.2⟩
      · right
        have eg : g q = q - 1 := if_neg h0
        have hge : w.getD q 0 = v.getD (q - 1) 0 + 1 := apIns2_getD_ge2 hc hm (q := q) (by omega) hq
        have hb : 3 ≤ w.getD q 0 := apIns2_val_ge3 hc hm (q := q) (by omega) hq
        rw [eg]; exact ⟨by omega, hge, by omega⟩
    rcases hv q1 hq1 n1 with ⟨_, e1, f1⟩ | ⟨_, e1, f1⟩ <;>
      rcases hv q2 hq2 n2 with ⟨_, e2, f2⟩ | ⟨_, e2, f2⟩ <;> omega
  by_cases hqa1 : qa = 1
  · have hqb2 : 2 ≤ qb := by
      by_contra hcon; have : qb = 0 := by omega
      rw [this, h0val] at h2; omega
    have hqc2 : 2 ≤ qc := by
      by_contra hcon; have : qc = 0 := by omega
      rw [this, h0val] at h1; omega
    have hqd2 : 2 ≤ qd := by
      by_contra hcon; have : qd = 0 := by omega
      rw [this, h0val] at h3; omega
    let r'' : ℕ := if r0 ≤ 1 then 0 else r0 - 1
    have hr'' : r'' < m := by show (if r0 ≤ 1 then 0 else r0 - 1) < m; split <;> omega
    have hg_ord2 : ∀ q1 q2, 2 ≤ q1 → q1 < m + 1 → 2 ≤ q2 → q2 < m + 1 →
        apRP (m + 1) r0 q1 < apRP (m + 1) r0 q2 → apRP m r'' (g q1) < apRP m r'' (g q2) := by
      intro q1 q2 h1a h1b h2a h2b hlt
      show apRP m (if r0 ≤ 1 then 0 else r0 - 1) (if q1 = 0 then 0 else q1 - 1) <
        apRP m (if r0 ≤ 1 then 0 else r0 - 1) (if q2 = 0 then 0 else q2 - 1)
      simp only [show q1 ≠ 0 by omega, show q2 ≠ 0 by omega, ite_false]
      by_cases hle : r0 ≤ 1
      · simp only [hle, ite_true, apRP, Nat.zero_le, Nat.sub_zero] at hlt ⊢; split_ifs at hlt <;> omega
      · simp only [hle, ite_false, apRP] at hlt ⊢; split_ifs at hlt ⊢ <;> omega
    have o0b : apRP m r'' 0 < apRP m r'' (g qb) := by
      rw [hqa1] at oab
      show apRP m (if r0 ≤ 1 then 0 else r0 - 1) 0 <
        apRP m (if r0 ≤ 1 then 0 else r0 - 1) (if qb = 0 then 0 else qb - 1)
      simp only [show qb ≠ 0 by omega, ite_false]
      by_cases hle : r0 ≤ 1
      · simp only [hle, ite_true, apRP, Nat.zero_le, Nat.sub_zero] at oab ⊢; split_ifs at oab <;> omega
      · simp only [hle, ite_false, apRP] at oab ⊢; split_ifs at oab ⊢ <;> omega
    have h1' : v.getD 0 0 < v.getD (g qc) 0 := by
      have eg : g qc = qc - 1 := if_neg (by omega)
      have hge : w.getD qc 0 = v.getD (qc - 1) 0 + 1 := apIns2_getD_ge2 hc hm (q := qc) hqc2 hqc
      have hb : 3 ≤ w.getD qc 0 := apIns2_val_ge3 hc hm (q := qc) hqc2 hqc
      rw [hc.2.2, eg]; omega
    apply hrv r''
    have hrl'' : (v.rotate r'').length = m := by rw [apRot_len, hc.1]
    apply apC1324_of (a := apRP m r'' 0) (b := apRP m r'' (g qb))
      (c := apRP m r'' (g qc)) (d := apRP m r'' (g qd))
      o0b (hg_ord2 qb qc hqb2 hqb hqc2 hqc obc) (hg_ord2 qc qd hqc2 hqc hqd2 hqd ocd)
      (by rw [hrl'']; exact apRP_lt hr'' (hg_lt qd hqd))
    · rw [apRP_getD hc.1 hr'' (by omega), apRP_getD hc.1 hr'' (hg_lt qc hqc)]; exact h1'
    · rw [apRP_getD hc.1 hr'' (hg_lt qc hqc), apRP_getD hc.1 hr'' (hg_lt qb hqb)]
      exact hg_val qc qb hqc hqb hqc1 hqb1 h2
    · rw [apRP_getD hc.1 hr'' (hg_lt qb hqb), apRP_getD hc.1 hr'' (hg_lt qd hqd)]
      exact hg_val qb qd hqb hqd hqb1 hqd1 h3
  · apply hrv r'
    have hrl' : (v.rotate r').length = m := by rw [apRot_len, hc.1]
    apply apC1324_of (a := apRP m r' (g qa)) (b := apRP m r' (g qb))
      (c := apRP m r' (g qc)) (d := apRP m r' (g qd))
      (hg_ord qa qb hqa hqb hqa1 hqb1 oab) (hg_ord qb qc hqb hqc hqb1 hqc1 obc)
      (hg_ord qc qd hqc hqd hqc1 hqd1 ocd)
      (by rw [hrl']; exact apRP_lt hr' (hg_lt qd hqd))
    · rw [apRP_getD hc.1 hr' (hg_lt qa hqa), apRP_getD hc.1 hr' (hg_lt qc hqc)]
      exact hg_val qa qc hqa hqc hqa1 hqc1 h1
    · rw [apRP_getD hc.1 hr' (hg_lt qc hqc), apRP_getD hc.1 hr' (hg_lt qb hqb)]
      exact hg_val qc qb hqc hqb hqc1 hqb1 h2
    · rw [apRP_getD hc.1 hr' (hg_lt qb hqb), apRP_getD hc.1 hr' (hg_lt qd hqd)]
      exact hg_val qb qd hqb hqd hqb1 hqd1 h3

/-- one-line form of apIns2 v -/
theorem apIns2_one_zero {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 2 ≤ m) :
    (apOne (apIns2 v)).getD 0 0 = 2 := by
  have hcw := apIns2_cyc hc (by omega)
  rw [apOne_getD (x := 1) (by omega) (by rw [hcw.1]; omega), apNxt_one hcw (by omega)]
  rfl

theorem apIns2_one_succ {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 2 ≤ m)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < m + 1) :
    (apOne (apIns2 v)).getD i 0 =
      if (apOne v).getD (i - 1) 0 = 1 then 1 else (apOne v).getD (i - 1) 0 + 1 := by
  have hcw := apIns2_cyc hc (by omega)
  have hwl : (apIns2 v).length = m + 1 := hcw.1
  have hw_eq : (apOne (apIns2 v)).getD i 0 = apNxt (apIns2 v) (i + 1) := by
    have h := apOne_getD (w := apIns2 v) (x := i + 1) (by omega) (by rw [hwl]; omega)
    simpa only [Nat.add_sub_cancel] using h
  have hv_eq : (apOne v).getD (i - 1) 0 = apNxt v i :=
    apOne_getD (w := v) (x := i) hi1 (by rw [hc.1]; omega)
  rw [hw_eq, hv_eq]
  by_cases hi : i = 1
  · subst hi
    have hv1 : apNxt v 1 ≠ 1 := by
      rw [apNxt_one hc (by omega)]
      intro h
      have e : v.getD 1 0 = v.getD 0 0 := by rw [h, hc.2.2]
      have := apGetD_inj (apNodup hc.2.1) (by rw [hc.1]; omega) (by rw [hc.1]; omega) e
      omega
    rw [if_neg hv1, apNxt_one hc (by omega)]
    have hidx2 : (apIns2 v).idxOf 2 = 1 :=
      apPos_of_getD (apNodup hcw.2.1) (by rw [hwl]; omega) rfl
    rw [apNxt_of_idxOf hcw (by omega) (by omega) (by omega) hidx2, Nat.mod_eq_of_lt (by omega)]
    exact apIns2_getD_ge2 hc hm (q := 2) (by omega) (by omega)
  · have hmem : i ∈ v := (apMem hc.2.1 i).mpr ⟨by omega, by omega⟩
    set j := v.idxOf i
    have hjlt : j < m := by rw [← hc.1]; exact List.idxOf_lt_length_of_mem hmem
    have hjv : v.getD j 0 = i := apGetD_idxOf hc (by omega) (by omega) rfl
    have hjpos : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      rw [this, hc.2.2] at hjv; omega
    have hj1 : (apIns2 v).getD (j + 1) 0 = i + 1 := by
      rw [apIns2_getD_ge2 hc hm (q := j + 1) (by omega) (by omega), Nat.add_sub_cancel, hjv]
    have hidxw : (apIns2 v).idxOf (i + 1) = j + 1 :=
      apPos_of_getD (apNodup hcw.2.1) (by rw [hwl]; omega) hj1
    rw [apNxt_of_idxOf hcw (by omega) (by omega) (by omega) hidxw,
      apNxt_of_idxOf hc (by omega) (by omega) (by omega) rfl]
    by_cases hlast : j + 1 = m
    · rw [hlast, Nat.mod_self, Nat.mod_self, hc.2.2, if_pos rfl]; rfl
    · have hj1lt : j + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hj1lt, Nat.mod_eq_of_lt (by omega)]
      have hne1 : v.getD (j + 1) 0 ≠ 1 := by
        intro h
        have e : v.getD (j + 1) 0 = v.getD 0 0 := by rw [h, hc.2.2]
        have := apGetD_inj (apNodup hc.2.1) (by rw [hc.1]; omega) (by rw [hc.1]; omega) e
        omega
      rw [if_neg hne1]
      exact apIns2_getD_ge2 hc hm (q := j + 2) (by omega) (by omega)

theorem apIns2_2431_of {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 2 ≤ m)
    (h : archerPellContains2431 (apOne v)) : archerPellContains2431 (apOne (apIns2 v)) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := h
  simp only [apGet_getD] at h1 h2 h3
  have hcw := apIns2_cyc hc (by omega)
  have hvl : (apOne v).length = m := by rw [apOne_len, hc.1]
  have hwl : (apOne (apIns2 v)).length = m + 1 := by rw [apOne_len, hcw.1]
  have hdn : d.val < m := by have := d.isLt; omega
  have hmono : ∀ i j, i < m → j < m → (apOne v).getD i 0 < (apOne v).getD j 0 →
      (apOne (apIns2 v)).getD (i + 1) 0 < (apOne (apIns2 v)).getD (j + 1) 0 := by
    intro i j hi hj hlt
    rw [apIns2_one_succ hc hm (by omega) (by omega), apIns2_one_succ hc hm (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    have hpi := apOne_pos hc hi
    split_ifs <;> omega
  apply apC2431_of (a := a.val + 1) (b := b.val + 1) (c := c.val + 1) (d := d.val + 1)
    (by omega) (by omega) (by omega) (by rw [hwl]; omega)
  · exact hmono d.val a.val hdn (by omega) h1
  · exact hmono a.val c.val (by omega) (by omega) h2
  · exact hmono c.val b.val (by omega) (by omega) h3

theorem apIns2_2431_ge1 {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 2 ≤ m)
    {a b c d : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hdn : d < m + 1)
    (h1 : (apOne (apIns2 v)).getD d 0 < (apOne (apIns2 v)).getD a 0)
    (h2 : (apOne (apIns2 v)).getD a 0 < (apOne (apIns2 v)).getD c 0)
    (h3 : (apOne (apIns2 v)).getD c 0 < (apOne (apIns2 v)).getD b 0) :
    archerPellContains2431 (apOne v) := by
  have hvl : (apOne v).length = m := by rw [apOne_len, hc.1]
  have hinv : ∀ i j, 1 ≤ i → i < m + 1 → 1 ≤ j → j < m + 1 →
      (apOne (apIns2 v)).getD i 0 < (apOne (apIns2 v)).getD j 0 →
      (apOne v).getD (i - 1) 0 < (apOne v).getD (j - 1) 0 := by
    intro i j hi1 hi2 hj1 hj2 hlt
    rw [apIns2_one_succ hc hm hi1 hi2, apIns2_one_succ hc hm hj1 hj2] at hlt
    have hpj := apOne_pos hc (i := j - 1) (by omega)
    split_ifs at hlt <;> omega
  apply apC2431_of (a := a - 1) (b := b - 1) (c := c - 1) (d := d - 1)
    (by omega) (by omega) (by omega) (by rw [hvl]; omega)
  · exact hinv d a (by omega) hdn ha1 (by omega) h1
  · exact hinv a c ha1 (by omega) (by omega) (by omega) h2
  · exact hinv c b (by omega) (by omega) (by omega) (by omega) h3

/-- Lemma 2.3: when v ends in 2 (m ≥ 3), apIns2 v avoids 2431 iff v does -/
theorem apIns2_2431_end2 {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 3 ≤ m)
    (hend : v.idxOf 2 = m - 1) (h : archerPellContains2431 (apOne (apIns2 v))) :
    archerPellContains2431 (apOne v) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := h
  simp only [apGet_getD] at h1 h2 h3
  have hcw := apIns2_cyc hc (by omega)
  have hwl : (apOne (apIns2 v)).length = m + 1 := by rw [apOne_len, hcw.1]
  have hdn : d.val < m + 1 := by have := d.isLt; omega
  by_cases ha0 : a.val = 0
  · exfalso
    rw [ha0, apIns2_one_zero hc (by omega)] at h1
    have hpd := apOne_pos hcw hdn
    have hdv1 : (apOne (apIns2 v)).getD d.val 0 = 1 := by omega
    have hv1 : (apOne v).getD 1 0 = 1 := by
      rw [apOne_getD (x := 2) (by omega) (by rw [hc.1]; omega),
        apNxt_of_idxOf hc (by omega) (by omega) (by omega) hend,
        show m - 1 + 1 = m by omega, Nat.mod_self, hc.2.2]
    have hw2 : (apOne (apIns2 v)).getD 2 0 = 1 := by
      rw [apIns2_one_succ hc (by omega) (by omega) (by omega), show 2 - 1 = 1 by omega, hv1, if_pos rfl]
    have hd2 : d.val = 2 :=
      apGetD_inj (apNodup (apOne_mem hcw)) (by omega) (by omega) (by rw [hdv1, hw2])
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have hcd' : c.val < d.val := hcd
    omega
  · exact apIns2_2431_ge1 hc (by omega) (by omega) hab hbc hcd hdn h1 h2 h3

/-- Lemma 2.5: when v has 2 at index 1 (m ≥ 3), apIns2 v avoids 2431 iff v does -/
theorem apIns2_2431_start12 {m : ℕ} {v : List ℕ} (hc : apCyc m v) (hm : 3 ≤ m)
    (h12 : v.idxOf 2 = 1) (h : archerPellContains2431 (apOne (apIns2 v))) :
    archerPellContains2431 (apOne v) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩ := h
  simp only [apGet_getD] at h1 h2 h3
  have hcw := apIns2_cyc hc (by omega)
  have hwl : (apOne (apIns2 v)).length = m + 1 := by rw [apOne_len, hcw.1]
  have hdn : d.val < m + 1 := by have := d.isLt; omega
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  by_cases ha0 : a.val = 0
  · rw [ha0, apIns2_one_zero hc (by omega)] at h1 h2
    have hv0 : (apOne v).getD 0 0 = 2 := by
      rw [apOne_getD (x := 1) (by omega) (by rw [hc.1]; omega), apNxt_one hc (by omega)]
      exact apGetD_idxOf hc (by omega) (by omega) h12
    have hw1 : (apOne (apIns2 v)).getD 1 0 = 3 := by
      rw [apIns2_one_succ hc (by omega) (by omega) (by omega), show 1 - 1 = 0 by omega, hv0]
      rfl
    have hne_b1 : b.val ≠ 1 := by
      intro hb1; rw [hb1, hw1] at h3; omega
    have hb2 : 2 ≤ b.val := by omega
    have hne_c1 : (apOne (apIns2 v)).getD c.val 0 ≠ 3 := by
      intro hc3
      have hcl : c.val < (apOne (apIns2 v)).length := c.isLt
      have := apGetD_inj (apNodup (apOne_mem hcw)) hcl (by omega) (hc3.trans hw1.symm)
      omega
    exact apIns2_2431_ge1 hc (by omega) (a := 1) (b := b.val) (c := c.val) (d := d.val)
      (by omega) (by omega) hbc' hcd' hdn (by rw [hw1]; omega) (by rw [hw1]; omega) h3
  · exact apIns2_2431_ge1 hc (by omega) (by omega) hab' hbc' hcd' hdn h1 h2 h3

/-- Lemma 2.4: for n ≥ 4, if w ∈ apGood n has 2 at index 1, then 3 is at index 2 or n - 1 -/
theorem apLemma24 {n : ℕ} {w : List ℕ} (hw : w ∈ apGood n) (hn : 4 ≤ n) (h2 : w.idxOf 2 = 1) :
    w.idxOf 3 = 2 ∨ w.idxOf 3 = n - 1 := by
  obtain ⟨hc, h2431, hrot⟩ := hw
  have hnd := apNodup hc.2.1
  have hmem3 : 3 ∈ w := (apMem hc.2.1 3).mpr ⟨by omega, by omega⟩
  set p := w.idxOf 3
  have hplt : p < n := by rw [← hc.1]; exact List.idxOf_lt_length_of_mem hmem3
  have hwp : w.getD p 0 = 3 := apGetD_idxOf hc (by omega) (by omega) rfl
  have hw0 : w.getD 0 0 = 1 := hc.2.2
  have hw1 : w.getD 1 0 = 2 := apGetD_idxOf hc (by omega) (by omega) h2
  have hp2 : 2 ≤ p := by
    by_contra hcon
    rcases (show p = 0 ∨ p = 1 by omega) with h0 | h1
    · rw [h0, hw0] at hwp; omega
    · rw [h1, hw1] at hwp; omega
  by_contra hcon
  push Not at hcon
  have hp3 : 3 ≤ p := by omega
  have hpn2 : p ≤ n - 2 := by omega
  have hge4 : ∀ q, q < n → q ≠ 0 → q ≠ 1 → q ≠ p → 4 ≤ w.getD q 0 := by
    intro q hqn q0 q1 qp
    have hpos := ((apMem hc.2.1 _).mp (apGetD_mem (by rw [hc.1]; exact hqn))).1
    have n1 : w.getD q 0 ≠ 1 := fun e => q0 (apGetD_inj hnd (by rw [hc.1]; exact hqn) (by rw [hc.1]; omega) (by rw [e, hw0]))
    have n2 : w.getD q 0 ≠ 2 := fun e => q1 (apGetD_inj hnd (by rw [hc.1]; exact hqn) (by rw [hc.1]; omega) (by rw [e, hw1]))
    have n3 : w.getD q 0 ≠ 3 := fun e => qp (apGetD_inj hnd (by rw [hc.1]; exact hqn) (by rw [hc.1]; exact hplt) (by rw [e, hwp]))
    omega
  have hgt : ∀ i j, 2 ≤ i → i < p → p < j → j < n → w.getD j 0 < w.getD i 0 := by
    intro i j hi1 hi2 hj1 hj2
    by_contra hle; push Not at hle
    have hne : w.getD i 0 ≠ w.getD j 0 := fun e => by
      have := apGetD_inj hnd (by rw [hc.1]; omega) (by rw [hc.1]; omega) e; omega
    have hi4 := hge4 i (by omega) (by omega) (by omega) (by omega)
    apply apRot0_1324 hrot
    apply apC1324_of (a := 0) (b := i) (c := p) (d := j)
      (by omega) hi2 hj1 (by rw [hc.1]; exact hj2)
    · rw [hw0, hwp]; omega
    · rw [hwp]; omega
    · omega
  have hinc : ∀ i j, p < i → i < j → j < n → w.getD i 0 < w.getD j 0 := by
    intro i j hi1 hij hj2
    by_contra hle; push Not at hle
    have hne : w.getD i 0 ≠ w.getD j 0 := fun e => by
      have := apGetD_inj hnd (by rw [hc.1]; omega) (by rw [hc.1]; omega) e; omega
    have hj4 := hge4 j hj2 (by omega) (by omega) (by omega)
    have hpm1 := hgt (p - 1) i (by omega) (by omega) hi1 (by omega)
    apply hrot p
    have hrl : (w.rotate p).length = n := by rw [apRot_len, hc.1]
    have r0 : (w.rotate p).getD 0 0 = 3 := by
      rw [apRot_getD _ _ (by rw [hc.1]; omega), hc.1, Nat.zero_add, Nat.mod_eq_of_lt hplt, hwp]
    have r1 : (w.rotate p).getD (i - p) 0 = w.getD i 0 := by
      rw [apRot_getD _ _ (by rw [hc.1]; omega), hc.1, show i - p + p = i by omega, Nat.mod_eq_of_lt (by omega)]
    have r2 : (w.rotate p).getD (j - p) 0 = w.getD j 0 := by
      rw [apRot_getD _ _ (by rw [hc.1]; omega), hc.1, show j - p + p = j by omega, Nat.mod_eq_of_lt hj2]
    have r3 : (w.rotate p).getD (n - 1) 0 = w.getD (p - 1) 0 := by
      rw [apRot_getD _ _ (by rw [hc.1]; omega), hc.1, show n - 1 + p = n + (p - 1) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    apply apC1324_of (a := 0) (b := i - p) (c := j - p) (d := n - 1)
      (by omega) (by omega) (by omega) (by omega)
    · rw [r0, r2]; omega
    · rw [r2, r1]; omega
    · rw [r1, r3]; omega
  have hwp1 : w.getD (p + 1) 0 = 4 := by
    have hmem4 : 4 ∈ w := (apMem hc.2.1 4).mpr ⟨by omega, by omega⟩
    set q := w.idxOf 4
    have hqlt : q < n := by rw [← hc.1]; exact List.idxOf_lt_length_of_mem hmem4
    have hwq : w.getD q 0 = 4 := apGetD_idxOf hc (by omega) (by omega) rfl
    have hq0 : q ≠ 0 := by intro h; rw [h, hw0] at hwq; omega
    have hq1 : q ≠ 1 := by intro h; rw [h, hw1] at hwq; omega
    have hqp : q ≠ p := by intro h; rw [h, hwp] at hwq; omega
    have hqgt : p < q := by
      by_contra hle; push Not at hle
      have h1 := hgt q (p + 1) (by omega) (by omega) (by omega) (by omega)
      have h4 := hge4 (p + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    have hqeq : q = p + 1 := by
      by_contra hne
      have h1 := hinc (p + 1) q (by omega) (by omega) hqlt
      have h4 := hge4 (p + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    rw [← hqeq]; exact hwq
  set M := w.getD (n - 1) 0
  have hM4 : 4 ≤ M := hge4 (n - 1) (by omega) (by omega) (by omega) (by omega)
  have hMn : M ≤ n := ((apMem hc.2.1 M).mp (apGetD_mem (by rw [hc.1]; omega))).2
  have hidxM : w.idxOf M = n - 1 := apPos_of_getD hnd (by rw [hc.1]; omega) rfl
  have ho0 : (apOne w).getD 0 0 = 2 := by
    rw [apOne_getD (x := 1) (by omega) (by rw [hc.1]; omega), apNxt_one hc (by omega), hw1]
  have ho1 : (apOne w).getD 1 0 = w.getD 2 0 := by
    rw [apOne_getD (x := 2) (by omega) (by rw [hc.1]; omega),
      apNxt_of_idxOf hc (by omega) (by omega) (by omega) h2, Nat.mod_eq_of_lt (by omega)]
  have ho2 : (apOne w).getD 2 0 = 4 := by
    rw [apOne_getD (x := 3) (by omega) (by rw [hc.1]; omega),
      apNxt_of_idxOf hc (by omega) (by omega) (by omega) rfl, Nat.mod_eq_of_lt (by omega), hwp1]
  have hoM : (apOne w).getD (M - 1) 0 = 1 := by
    rw [apOne_getD (x := M) (by omega) (by rw [hc.1]; omega),
      apNxt_of_idxOf hc (by omega) (by omega) (by omega) hidxM,
      show n - 1 + 1 = n by omega, Nat.mod_self, hw0]
  have hw2gt4 : 4 < w.getD 2 0 := by
    have := hgt 2 (p + 1) (by omega) (by omega) (by omega) (by omega)
    omega
  apply h2431
  apply apC2431_of (a := 0) (b := 1) (c := 2) (d := M - 1)
    (by omega) (by omega) (by omega) (by rw [apOne_len, hc.1]; omega)
  · rw [hoM, ho0]; omega
  · rw [ho0, ho2]; omega
  · rw [ho2, ho1]; omega

/-! Part 24: Pell recurrence, base cases, and final theorem -/

theorem apGood_finite (n : ℕ) : (apGood n).Finite := by
  have hsub : apGood n ⊆ {w | w ∈ (List.range' 1 n).permutations} := by
    intro w hw
    exact List.mem_permutations.mpr hw.1.2.1
  exact (List.finite_toSet _).subset hsub

noncomputable def apB (n : ℕ) : ℕ := ({w ∈ apGood n | w.idxOf 2 = 1}).ncard

/-- Lemma 2.5 cardinality: avoiders with 2 at index 1 and 3 at index 2 have count apB (n - 1) -/
theorem apLemma25_ncard {n : ℕ} (hn : 4 ≤ n) :
    ({w ∈ apGood n | w.idxOf 2 = 1 ∧ w.idxOf 3 = 2}).ncard = apB (n - 1) := by
  unfold apB
  symm
  apply Set.ncard_congr (fun v _ => apIns2 v)
  · intro v hv
    obtain ⟨⟨hc, h2431, hrot⟩, hv2⟩ := hv
    have hcw : apCyc n (apIns2 v) := by
      have := apIns2_cyc hc (by omega); rwa [show n - 1 + 1 = n by omega] at this
    have hrot' : apRotOK (apIns2 v) := apIns2_rotOK_mpr hc (by omega) hrot
    have h2431' : ¬ archerPellContains2431 (apOne (apIns2 v)) := fun hbad =>
      h2431 (apIns2_2431_start12 hc (by omega) hv2 hbad)
    have hidx2 : (apIns2 v).idxOf 2 = 1 :=
      apPos_of_getD (apNodup hcw.2.1) (by rw [hcw.1]; omega) rfl
    have hidx3 : (apIns2 v).idxOf 3 = 2 := by
      apply apPos_of_getD (apNodup hcw.2.1) (by rw [hcw.1]; omega)
      have hv1 : v.getD 1 0 = 2 := apGetD_idxOf hc (by omega) (by omega) hv2
      have h2 := apIns2_getD_ge2 hc (by omega) (q := 2) (by omega) (by omega)
      rw [show 2 - 1 = 1 by omega, hv1] at h2; exact h2
    exact ⟨⟨hcw, h2431', hrot'⟩, hidx2, hidx3⟩
  · intro a b ha hb hab
    have ea := apIns2_del2 ha.1.1 (by omega)
    have eb := apIns2_del2 hb.1.1 (by omega)
    rw [← ea, ← eb, hab]
  · intro w hw
    obtain ⟨⟨hc, h2431, hrot⟩, h2, h3⟩ := hw
    set v := apDel2 w
    have hwi : apIns2 v = w := apDel2_ins2 hc (by omega) h2
    have hvc : apCyc (n - 1) v := by
      have hlen : v.length = n - 1 := by
        unfold v apDel2; simp [hc.1]; omega
      have hperm : v.Perm (List.range' 1 (n - 1)) := by
        have hw0 : w.getD 0 0 = 1 := hc.2.2
        have hw1 : w.getD 1 0 = 2 := apGetD_idxOf hc (by omega) (by omega) h2
        cases hw_eq : w with
        | nil => have hl := hc.1; rw [hw_eq] at hl; simp at hl; omega
        | cons a l1 =>
          cases l1 with
          | nil => have hl := hc.1; rw [hw_eq] at hl; simp at hl; omega
          | cons b t =>
            have ha : a = 1 := by rw [hw_eq] at hw0; exact hw0
            have hb : b = 2 := by rw [hw_eq] at hw1; exact hw1
            subst ha; subst hb
            have hp := hc.2.1
            rw [hw_eq] at hp
            have hr : List.range' 1 n = 1 :: 2 :: List.range' 3 (n - 2) := by
              have e1 : 2 :: List.range' 3 (n - 2) = List.range' 2 (n - 1) := by
                conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, List.range'_succ]
              have e2 : 1 :: List.range' 2 (n - 1) = List.range' 1 n := by
                conv_rhs => rw [show n = (n - 1) + 1 by omega, List.range'_succ]
              rw [e1, e2]
            rw [hr] at hp
            have ht : t.Perm (List.range' 3 (n - 2)) := hp.cons_inv.cons_inv
            have hmap : (t.map (fun x => x - 1)).Perm ((List.range' 3 (n - 2)).map (fun x => x - 1)) :=
              ht.map _
            have hrm : (List.range' 3 (n - 2)).map (fun x => x - 1) = List.range' 2 (n - 2) := by
              have hadd := apMap_add_range' 2 (n - 2) 1
              rw [← hadd, List.map_map]
              have hc' : ((fun x => x - 1) ∘ (fun x => x + 1)) = id := by funext x; simp
              rw [hc', List.map_id]
            rw [hrm] at hmap
            have hv_eq : v = 1 :: t.map (fun x => x - 1) := by unfold v apDel2; rw [hw_eq]; rfl
            rw [hv_eq]
            have hr' : 1 :: List.range' 2 (n - 2) = List.range' 1 (n - 1) := by
              conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, List.range'_succ]
            rw [← hr']; exact hmap.cons 1
      refine ⟨hlen, hperm, rfl⟩
    have hvrot : apRotOK v := apIns2_rotOK_mp hvc (by omega) (by rw [hwi]; exact hrot)
    have hv2431 : ¬ archerPellContains2431 (apOne v) := fun hbad => by
      have := apIns2_2431_of hvc (by omega) hbad
      rw [hwi] at this; exact h2431 this
    have hv2 : v.idxOf 2 = 1 := by
      apply apPos_of_getD (apNodup hvc.2.1) (by rw [hvc.1]; omega)
      have hw2 : w.getD 2 0 = 3 := apGetD_idxOf hc (by omega) (by omega) h3
      have hg := apIns2_getD_ge2 hvc (by omega) (q := 2) (by omega) (by omega)
      rw [hwi, hw2, show 2 - 1 = 1 by omega] at hg
      omega
    exact ⟨v, ⟨⟨hvc, hv2431, hvrot⟩, hv2⟩, hwi⟩

/-- Lemma 2.3 cardinality: avoiders with 2 at index 1 and 3 at index n - 1 have count apCnt (n - 2) -/
theorem apLemma23_ncard {n : ℕ} (hn : 4 ≤ n) :
    ({w ∈ apGood n | w.idxOf 2 = 1 ∧ w.idxOf 3 = n - 1}).ncard = apCnt (n - 2) := by
  have h22 := apLemma22 (n := n - 1) (k := n - 2) (by omega) (by omega)
  rw [← h22]
  symm
  apply Set.ncard_congr (fun v _ => apIns2 v)
  · intro v hv
    obtain ⟨⟨hc, h2431, hrot⟩, hvend⟩ := hv
    have hcw : apCyc n (apIns2 v) := by
      have := apIns2_cyc hc (by omega); rwa [show n - 1 + 1 = n by omega] at this
    have hrot' : apRotOK (apIns2 v) := apIns2_rotOK_mpr hc (by omega) hrot
    have h2431' : ¬ archerPellContains2431 (apOne (apIns2 v)) := fun hbad =>
      h2431 (apIns2_2431_end2 hc (by omega) (by rw [show n - 1 - 1 = n - 2 by omega]; exact hvend) hbad)
    have hidx2 : (apIns2 v).idxOf 2 = 1 :=
      apPos_of_getD (apNodup hcw.2.1) (by rw [hcw.1]; omega) rfl
    have hidx3 : (apIns2 v).idxOf 3 = n - 1 := by
      apply apPos_of_getD (apNodup hcw.2.1) (by rw [hcw.1]; omega)
      have hv_end : v.getD (n - 2) 0 = 2 := apGetD_idxOf hc (by omega) (by omega) hvend
      have hg := apIns2_getD_ge2 hc (by omega) (q := n - 1) (by omega) (by omega)
      rw [show n - 1 - 1 = n - 2 by omega, hv_end] at hg; exact hg
    exact ⟨⟨hcw, h2431', hrot'⟩, hidx2, hidx3⟩
  · intro a b ha hb hab
    have ea := apIns2_del2 ha.1.1 (by omega)
    have eb := apIns2_del2 hb.1.1 (by omega)
    rw [← ea, ← eb, hab]
  · intro w hw
    obtain ⟨⟨hc, h2431, hrot⟩, h2, h3⟩ := hw
    set v := apDel2 w
    have hwi : apIns2 v = w := apDel2_ins2 hc (by omega) h2
    have hvc : apCyc (n - 1) v := by
      have hlen : v.length = n - 1 := by unfold v apDel2; simp [hc.1]; omega
      have hperm : v.Perm (List.range' 1 (n - 1)) := by
        have hw0 : w.getD 0 0 = 1 := hc.2.2
        have hw1 : w.getD 1 0 = 2 := apGetD_idxOf hc (by omega) (by omega) h2
        cases hw_eq : w with
        | nil => have hl := hc.1; rw [hw_eq] at hl; simp at hl; omega
        | cons a l1 =>
          cases l1 with
          | nil => have hl := hc.1; rw [hw_eq] at hl; simp at hl; omega
          | cons b t =>
            have ha : a = 1 := by rw [hw_eq] at hw0; exact hw0
            have hb : b = 2 := by rw [hw_eq] at hw1; exact hw1
            subst ha; subst hb
            have hp := hc.2.1; rw [hw_eq] at hp
            have hr : List.range' 1 n = 1 :: 2 :: List.range' 3 (n - 2) := by
              have e1 : 2 :: List.range' 3 (n - 2) = List.range' 2 (n - 1) := by
                conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, List.range'_succ]
              have e2 : 1 :: List.range' 2 (n - 1) = List.range' 1 n := by
                conv_rhs => rw [show n = (n - 1) + 1 by omega, List.range'_succ]
              rw [e1, e2]
            rw [hr] at hp
            have ht : t.Perm (List.range' 3 (n - 2)) := hp.cons_inv.cons_inv
            have hmap := ht.map (fun x => x - 1)
            have hrm : (List.range' 3 (n - 2)).map (fun x => x - 1) = List.range' 2 (n - 2) := by
              have hadd := apMap_add_range' 2 (n - 2) 1
              rw [← hadd, List.map_map]
              have hc' : ((fun x => x - 1) ∘ (fun x => x + 1)) = id := by funext x; simp
              rw [hc', List.map_id]
            rw [hrm] at hmap
            have hv_eq : v = 1 :: t.map (fun x => x - 1) := by unfold v apDel2; rw [hw_eq]; rfl
            rw [hv_eq]
            have hr' : 1 :: List.range' 2 (n - 2) = List.range' 1 (n - 1) := by
              conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, List.range'_succ]
            rw [← hr']; exact hmap.cons 1
      refine ⟨hlen, hperm, rfl⟩
    have hvrot : apRotOK v := apIns2_rotOK_mp hvc (by omega) (by rw [hwi]; exact hrot)
    have hv2431 : ¬ archerPellContains2431 (apOne v) := fun hbad => by
      have := apIns2_2431_of hvc (by omega) hbad
      rw [hwi] at this; exact h2431 this
    have hvend : v.idxOf 2 = n - 2 := by
      apply apPos_of_getD (apNodup hvc.2.1) (by rw [hvc.1]; omega)
      have hw3 : w.getD (n - 1) 0 = 3 := apGetD_idxOf hc (by omega) (by omega) h3
      have hg := apIns2_getD_ge2 hvc (by omega) (q := n - 1) (by omega) (by omega)
      rw [hwi, hw3, show n - 1 - 1 = n - 2 by omega] at hg
      omega
    exact ⟨v, ⟨⟨hvc, hv2431, hvrot⟩, hvend⟩, hwi⟩

theorem apB_rec {n : ℕ} (hn : 4 ≤ n) : apB n = apB (n - 1) + apCnt (n - 2) := by
  have hpart : {w ∈ apGood n | w.idxOf 2 = 1} =
      {w ∈ apGood n | w.idxOf 2 = 1 ∧ w.idxOf 3 = 2} ∪
      {w ∈ apGood n | w.idxOf 2 = 1 ∧ w.idxOf 3 = n - 1} := by
    ext w
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hw, h2⟩
      rcases apLemma24 hw hn h2 with h3 | h3
      · exact Or.inl ⟨hw, h2, h3⟩
      · exact Or.inr ⟨hw, h2, h3⟩
    · rintro (⟨hw, h2, _⟩ | ⟨hw, h2, _⟩) <;> exact ⟨hw, h2⟩
  have hdisj : Disjoint {w ∈ apGood n | w.idxOf 2 = 1 ∧ w.idxOf 3 = 2}
      {w ∈ apGood n | w.idxOf 2 = 1 ∧ w.idxOf 3 = n - 1} := by
    rw [Set.disjoint_left]
    intro w h1 h2
    have e1 := h1.2.2; have e2 := h2.2.2; omega
  have hf1 : ({w ∈ apGood n | w.idxOf 2 = 1 ∧ w.idxOf 3 = 2}).Finite :=
    (apGood_finite n).subset (fun _ h => h.1)
  have hf2 : ({w ∈ apGood n | w.idxOf 2 = 1 ∧ w.idxOf 3 = n - 1}).Finite :=
    (apGood_finite n).subset (fun _ h => h.1)
  conv_lhs => unfold apB; rw [hpart, Set.ncard_union_eq hdisj hf1 hf2]
  rw [apLemma25_ncard hn, apLemma23_ncard hn]

/-- sum of ncards over a finite partition -/
theorem apCnt_decomp {n : ℕ} (hn : 2 ≤ n) :
    apCnt n = apB n + ∑ k ∈ Finset.Ico 2 n, apCnt k := by
  have hfin := apGood_finite n
  have hpart : apGood n =
      {w ∈ apGood n | w.idxOf 2 = 1} ∪
      ⋃ k ∈ (Finset.Ico 2 n : Set ℕ), {w ∈ apGood n | w.idxOf 2 = k} := by
    ext w
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico]
    constructor
    · intro hw
      have hmem2 : 2 ∈ w := (apMem hw.1.2.1 2).mpr ⟨by omega, hn⟩
      have hlt : w.idxOf 2 < n := by rw [← hw.1.1]; exact List.idxOf_lt_length_of_mem hmem2
      have hne0 : w.idxOf 2 ≠ 0 := by
        intro h0
        have := apGetD_idxOf hw.1 (by omega) hn h0
        rw [hw.1.2.2] at this; omega
      by_cases h1 : w.idxOf 2 = 1
      · exact Or.inl ⟨hw, h1⟩
      · exact Or.inr ⟨w.idxOf 2, ⟨by omega, hlt⟩, hw, rfl⟩
    · rintro (⟨hw, _⟩ | ⟨_, _, hw, _⟩) <;> exact hw
  have hdisj0 : Disjoint {w ∈ apGood n | w.idxOf 2 = 1}
      (⋃ k ∈ (Finset.Ico 2 n : Set ℕ), {w ∈ apGood n | w.idxOf 2 = k}) := by
    rw [Set.disjoint_left]
    intro w h1 h2
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico] at h2
    obtain ⟨k, ⟨hk2, _⟩, _, hk⟩ := h2
    have := h1.2; omega
  have hfin1 : ({w ∈ apGood n | w.idxOf 2 = 1}).Finite := hfin.subset (fun _ h => h.1)
  have hfin2 : (⋃ k ∈ (Finset.Ico 2 n : Set ℕ), {w ∈ apGood n | w.idxOf 2 = k}).Finite :=
    hfin.subset (fun w hw => by simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hw; obtain ⟨_, _, h, _⟩ := hw; exact h)
  have hbi : (⋃ k ∈ (Finset.Ico 2 n : Set ℕ), {w ∈ apGood n | w.idxOf 2 = k}).ncard =
      ∑ k ∈ Finset.Ico 2 n, ({w ∈ apGood n | w.idxOf 2 = k}).ncard := by
    have hsum : ∀ s : Finset ℕ,
        (⋃ k ∈ (s : Set ℕ), {w ∈ apGood n | w.idxOf 2 = k}).ncard =
        ∑ k ∈ s, ({w ∈ apGood n | w.idxOf 2 = k}).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha, ← ih]
        apply Set.ncard_union_eq
        · rw [Set.disjoint_left]
          intro w hw1 hw2
          simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe] at hw2
          obtain ⟨k, hks, _, hwk⟩ := hw2
          have e : a = k := hw1.2.symm.trans hwk
          subst e; exact ha hks
        · exact hfin.subset (fun _ h => h.1)
        · exact hfin.subset (fun w hw => by simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hw; obtain ⟨_, _, h, _⟩ := hw; exact h)
    exact hsum (Finset.Ico 2 n)
  conv_lhs => unfold apCnt; rw [hpart, Set.ncard_union_eq hdisj0 hfin1 hfin2, hbi]
  unfold apB
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Ico] at hk
  exact apLemma22 hk.1 hk.2

/-- Pell recurrence for apCnt: for n ≥ 4, apCnt (n + 1) = 2 * apCnt n + apCnt (n - 1) -/
theorem apCnt_rec {n : ℕ} (hn : 4 ≤ n) :
    apCnt (n + 1) = 2 * apCnt n + apCnt (n - 1) := by
  have h1 := apCnt_decomp (n := n + 1) (by omega)
  have h2 := apCnt_decomp (n := n) (by omega)
  have hB := apB_rec (n := n + 1) (by omega)
  rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega] at hB
  have hsum : ∑ k ∈ Finset.Ico 2 (n + 1), apCnt k =
      (∑ k ∈ Finset.Ico 2 n, apCnt k) + apCnt n := by
    rw [Finset.sum_Ico_succ_top (by omega)]
  omega

/-- Base case n = 2: apCnt 2 = 1 -/
theorem apCnt_2 : apCnt 2 = 1 := by
  have hset : apGood 2 = {[1, 2]} := by
    ext w
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hw
      have hlen := hw.1.1
      have h0 := hw.1.2.2
      have hmem2 : 2 ∈ w := (apMem hw.1.2.1 2).mpr ⟨by omega, by omega⟩
      cases w with
      | nil => simp at hlen
      | cons a l1 =>
        cases l1 with
        | nil => simp at hlen
        | cons b l2 =>
          cases l2 with
          | nil =>
            have ha : a = 1 := h0
            subst ha
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2
            rcases hmem2 with h | h
            · omega
            · subst h; rfl
          | cons _ _ => simp at hlen
    · rintro rfl
      refine ⟨⟨rfl, List.Perm.refl _, rfl⟩, ?_, ?_⟩
      · rintro ⟨a, b, c, d, hab, hbc, hcd, _⟩
        have := d.isLt; simp [apOne] at this; omega
      · intro r ⟨a, b, c, d, hab, hbc, hcd, _⟩
        have hrl : ([1, 2].rotate r).length = 2 := by rw [apRot_len]; rfl
        have := d.isLt; omega
  unfold apCnt; rw [hset, Set.ncard_singleton]

/-- Base case n = 3: apCnt 3 = 2 -/
theorem apCnt_3 : apCnt 3 = 2 := by
  have hset : apGood 3 = {[1, 2, 3], [1, 3, 2]} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hlen := hw.1.1
      have h0 := hw.1.2.2
      have hmem2 : 2 ∈ w := (apMem hw.1.2.1 2).mpr ⟨by omega, by omega⟩
      have hmem3 : 3 ∈ w := (apMem hw.1.2.1 3).mpr ⟨by omega, by omega⟩
      cases w with
      | nil => simp at hlen
      | cons a l1 =>
        cases l1 with
        | nil => simp at hlen
        | cons b l2 =>
          cases l2 with
          | nil => simp at hlen
          | cons c l3 =>
            cases l3 with
            | nil =>
              have ha : a = 1 := h0; subst ha
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem2 hmem3
              rcases hmem2 with h | rfl | rfl
              · omega
              · rcases hmem3 with h | h | rfl <;> [omega; omega; exact Or.inl rfl]
              · rcases hmem3 with h | rfl | h <;> [omega; exact Or.inr rfl; omega]
            | cons _ _ => simp at hlen
    · rintro (rfl | rfl)
      · refine ⟨⟨rfl, List.Perm.refl _, rfl⟩, ?_, ?_⟩
        · rintro ⟨a, b, c, d, hab, hbc, hcd, _⟩
          have := d.isLt; simp [apOne] at this; omega
        · intro r ⟨a, b, c, d, hab, hbc, hcd, _⟩
          have hrl : ([1, 2, 3].rotate r).length = 3 := by rw [apRot_len]; rfl
          have := d.isLt; omega
      · refine ⟨⟨rfl, ?_, rfl⟩, ?_, ?_⟩
        · exact (List.Perm.swap 2 3 []).cons 1
        · rintro ⟨a, b, c, d, hab, hbc, hcd, _⟩
          have := d.isLt; simp [apOne] at this; omega
        · intro r ⟨a, b, c, d, hab, hbc, hcd, _⟩
          have hrl : ([1, 3, 2].rotate r).length = 3 := by rw [apRot_len]; rfl
          have := d.isLt; omega
  unfold apCnt; rw [hset, Set.ncard_pair (by decide)]

/-- Helper: concrete 4-element list avoids 2431 / 1324 -/
theorem apNo2431_len4 {w : List ℕ} (hl : w.length = 4)
    (h : ¬ (w.getD 3 0 < w.getD 0 0 ∧ w.getD 0 0 < w.getD 2 0 ∧ w.getD 2 0 < w.getD 1 0)) :
    ¬ archerPellContains2431 w := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
  simp only [apGet_getD] at h1 h2 h3
  have ha : a.val = 0 := by have := d.isLt; omega
  have hb : b.val = 1 := by have := d.isLt; omega
  have hc : c.val = 2 := by have := d.isLt; omega
  have hd : d.val = 3 := by have := d.isLt; omega
  simp only [ha, hb, hc, hd] at h1 h2 h3
  exact h ⟨h1, h2, h3⟩

theorem apNo1324_len4 {w : List ℕ} (hl : w.length = 4)
    (h : ¬ (w.getD 0 0 < w.getD 2 0 ∧ w.getD 2 0 < w.getD 1 0 ∧ w.getD 1 0 < w.getD 3 0)) :
    ¬ archerPellContains1324 w := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
  simp only [apGet_getD] at h1 h2 h3
  have ha : a.val = 0 := by have := d.isLt; omega
  have hb : b.val = 1 := by have := d.isLt; omega
  have hc : c.val = 2 := by have := d.isLt; omega
  have hd : d.val = 3 := by have := d.isLt; omega
  simp only [ha, hb, hc, hd] at h1 h2 h3
  exact h ⟨h1, h2, h3⟩

theorem apRotOK_len4 {w : List ℕ} (hl : w.length = 4)
    (h0 : ¬ archerPellContains1324 (w.rotate 0))
    (h1 : ¬ archerPellContains1324 (w.rotate 1))
    (h2 : ¬ archerPellContains1324 (w.rotate 2))
    (h3 : ¬ archerPellContains1324 (w.rotate 3)) : apRotOK w := by
  intro r
  have e : w.rotate r = w.rotate (r % 4) := by rw [← hl]; exact (List.rotate_mod _ _).symm
  rw [e]
  have hlt : r % 4 < 4 := Nat.mod_lt _ (by omega)
  interval_cases (r % 4)
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Base case n = 4: apB 4 = 2 and apCnt 4 = 5 -/
theorem apB_4 : apB 4 = 2 := by
  have hset : {w ∈ apGood 4 | w.idxOf 2 = 1} = {[1, 2, 3, 4], [1, 2, 4, 3]} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw, h2⟩
      have hlen := hw.1.1
      have h0 := hw.1.2.2
      have h1 := apGetD_idxOf hw.1 (by omega) (by omega) h2
      have hmem3 : 3 ∈ w := (apMem hw.1.2.1 3).mpr ⟨by omega, by omega⟩
      have hmem4 : 4 ∈ w := (apMem hw.1.2.1 4).mpr ⟨by omega, by omega⟩
      cases w with
      | nil => simp at hlen
      | cons a l1 =>
        cases l1 with
        | nil => simp at hlen
        | cons b l2 =>
          cases l2 with
          | nil => simp at hlen
          | cons c l3 =>
            cases l3 with
            | nil => simp at hlen
            | cons d l4 =>
              cases l4 with
              | nil =>
                have ha : a = 1 := h0; have hb : b = 2 := h1; subst ha; subst hb
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem3 hmem4
                rcases hmem3 with h | h | rfl | rfl
                · omega
                · omega
                · rcases hmem4 with h | h | h | rfl <;> [omega; omega; omega; exact Or.inl rfl]
                · rcases hmem4 with h | h | rfl | h <;> [omega; omega; exact Or.inr rfl; omega]
              | cons _ _ => simp at hlen
    · rintro (rfl | rfl)
      · refine ⟨⟨⟨rfl, List.Perm.refl _, rfl⟩, ?_, ?_⟩, rfl⟩
        · exact apNo2431_len4 rfl (by decide)
        · exact apRotOK_len4 rfl
            (apNo1324_len4 rfl (by decide)) (apNo1324_len4 rfl (by decide))
            (apNo1324_len4 rfl (by decide)) (apNo1324_len4 rfl (by decide))
      · refine ⟨⟨⟨rfl, ?_, rfl⟩, ?_, ?_⟩, rfl⟩
        · exact ((List.Perm.swap 3 4 []).cons 2).cons 1
        · exact apNo2431_len4 rfl (by decide)
        · exact apRotOK_len4 rfl
            (apNo1324_len4 rfl (by decide)) (apNo1324_len4 rfl (by decide))
            (apNo1324_len4 rfl (by decide)) (apNo1324_len4 rfl (by decide))
  unfold apB; rw [hset, Set.ncard_pair (by decide)]

theorem apCnt_4 : apCnt 4 = 5 := by
  have h := apCnt_decomp (n := 4) (by omega)
  have hs : ∑ k ∈ Finset.Ico 2 4, apCnt k = apCnt 2 + apCnt 3 := by
    rw [show Finset.Ico 2 4 = {2, 3} by decide, Finset.sum_pair (by decide)]
  rw [hs, apB_4, apCnt_2, apCnt_3] at h
  exact h

/-- Main induction: apCnt n = archerPellNumber (n - 1) for all n ≥ 2 -/
theorem apCnt_eq_pell : ∀ n : ℕ, 2 ≤ n → apCnt n = archerPellNumber (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => exact apCnt_2
    | 3 => exact apCnt_3
    | 4 => exact apCnt_4
    | m + 5 =>
      have hrec := apCnt_rec (n := m + 4) (by omega)
      have ih1 := ih (m + 4) (by omega) (by omega)
      have ih2 := ih (m + 3) (by omega) (by omega)
      rw [show m + 4 + 1 = m + 5 by omega, show m + 4 - 1 = m + 3 by omega] at hrec
      rw [hrec, ih1, ih2]
      rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [apTarget_ncard n (by omega)]
  exact apCnt_eq_pell n hn
