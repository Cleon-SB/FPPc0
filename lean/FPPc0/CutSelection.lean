import FPPc0.CoordinateExtension

/-! # Selection of quantiles in ordered iterated ultrafilters -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

abbrev CutsSeq := ℕ → ℕ
abbrev CutIndex := ℕ × CutsSeq

/-- The restriction of f to the first q positions lists q different
positions of an n-tuple in increasing order. -/
def Positions (q n : ℕ) (f : CutsSeq) : Prop :=
  (∀ i < q, f i < n) ∧ ∀ i j, i < j → j < q → f i < f j

/-- Ignore all the unused coordinates, including the trailing padding. -/
def selectCuts (q : ℕ) (f s : CutsSeq) : CutsSeq :=
  fun j => if j < q then s (f j) else 0

/-- Deleting any unused positions preserves the ordered ultrafilter law. -/
theorem cuts_select (U : Ultrafilter ℕ) {q n : ℕ} {f : CutsSeq}
    (hf : Positions q n f) (P : CutsSeq → Prop)
    (hP : ∀ᶠ s in (cuts U q : Filter _), P s) :
    ∀ᶠ s in (cuts U n : Filter _), P (selectCuts q f s) := by
  have sel0 (g t : CutsSeq) : selectCuts 0 g t = fun _ => 0 := by
    funext j
    simp [selectCuts]
  induction n generalizing q f P with
  | zero =>
    have h : q = 0 := by
      by_contra! h
      exact Nat.not_lt_zero _ (hf.1 0 (by omega))
    subst q
    simpa [cuts, sel0] using hP
  | succ n ih =>
    rw [cuts_succ_iff]
    by_cases hz : q = 0
    · subst q
      simpa [cuts, sel0] using hP
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    by_cases h0 : f 0 = 0
    · let g := fun j => f (j+1) - 1
      have hpos (j : ℕ) (hj : j < r) : 0 < f (j+1) :=
        h0 ▸ hf.2 0 (j+1) (by omega) (by omega)
      have hg : Positions r n g := by
        constructor
        · intro j hj
          have := hf.1 (j+1) (by omega)
          have := hpos j hj
          unfold g
          omega
        · intro i j hij hj
          have := hf.2 (i+1) (j+1) (by omega) (by omega)
          have := hpos i (by omega)
          unfold g
          omega
      rw [cuts_succ_iff] at hP
      filter_upwards [hP] with i hi
      filter_upwards [ih hg (fun t => P (prependCut i t)) hi] with s hs
      have he : selectCuts (r+1) f (prependCut i s) = prependCut i (selectCuts r g s) := by
        funext j
        cases j with
        | zero => simp [selectCuts, h0, prependCut]
        | succ j =>
          by_cases hj : j < r
          · have heq : f (j+1) = g j + 1 := (Nat.sub_add_cancel (hpos j hj)).symm
            simp [selectCuts, prependCut, hj, heq]
          · simp [selectCuts, prependCut, hj]
      rw [he]
      exact hs
    · let g := fun j => f j - 1
      have hpos (j : ℕ) (hj : j < r+1) : 0 < f j := by
        by_cases h : j = 0
        · subst j
          omega
        have := hf.2 0 j (by omega) hj
        omega
      have hg : Positions (r+1) n g := by
        constructor
        · intro j hj
          have := hf.1 j hj
          have := hpos j hj
          unfold g
          omega
        · intro i j hij hj
          have := hf.2 i j hij hj
          have := hpos i (by omega)
          unfold g
          omega
      apply Eventually.of_forall
      intro i
      filter_upwards [ih hg P hP] with s hs
      have he : selectCuts (r+1) f (prependCut i s) = selectCuts (r+1) g s := by
        funext j
        by_cases hj : j < r+1
        · have heq : f j = g j + 1 := (Nat.sub_add_cancel (hpos j hj)).symm
          simp [selectCuts, hj, heq, prependCut]
        · simp [selectCuts, hj]
      rw [he]
      exact hs

def joinCuts (p : ℕ) (s t : CutsSeq) : CutsSeq :=
  fun j => if j < p then s j else t (j-p)

/-- Factor a cut law at a fixed boundary. -/
theorem cuts_join (U : Ultrafilter ℕ) (p r : ℕ) (P : CutsSeq → Prop)
    (h : ∀ᶠ s in (cuts U (p + r) : Filter _), P s) :
    ∀ᶠ s in (cuts U p : Filter _), ∀ᶠ t in (cuts U r : Filter _), P (joinCuts p s t) := by
  induction p generalizing P with
  | zero =>
    have hz (s t : CutsSeq) : joinCuts 0 s t = t := by
      funext j
      simp [joinCuts]
    simpa [hz] using h
  | succ p ih =>
    rw [Nat.succ_add, cuts_succ_iff] at h
    rw [cuts_succ_iff]
    filter_upwards [h] with i hi
    filter_upwards [ih (fun s => P (prependCut i s)) hi] with s hs
    filter_upwards [hs] with t ht
    have he : joinCuts (p+1) (prependCut i s) t = prependCut i (joinCuts p s t) := by
      funext j
      cases j <;> simp [joinCuts, prependCut]
    rw [he]
    exact ht

end FPPc0
end

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

/-- Outer tuple first, inner tuple second. -/
def doubleCuts (U : Ultrafilter ℕ) : Ultrafilter (CutIndex × CutIndex) :=
  (tuples U).bind fun a => (tuples U).map (Prod.mk a)

theorem doubleCuts_iff (U : Ultrafilter ℕ) (P : CutIndex × CutIndex → Prop) :
    (∀ᶠ z in (doubleCuts U : Filter _), P z) ↔
    ∀ᶠ a in (tuples U : Filter _), ∀ᶠ b in (tuples U : Filter _), P (a,b) :=
  Iff.rfl

/-- Positions can depend on their own length. The boundary p is fixed. -/
theorem selection_law {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {p r : ℕ} {f g : ℕ → CutsSeq}
    (hf : ∀ᶠ n in atTop, Positions p n (f n))
    (hg : ∀ᶠ n in atTop, Positions r n (g n)) :
    Tendsto (fun z : CutIndex × CutIndex =>
      joinCuts p (selectCuts p (f z.1.1) z.1.2) (selectCuts r (g z.2.1) z.2.2))
      (doubleCuts U : Filter _) (cuts U (p + r) : Filter _) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  have h := cuts_join U p r (fun s => s ∈ S) hS
  rw [doubleCuts_iff, tuples_iff]
  filter_upwards [hf.filter_mono hU] with n hn
  filter_upwards [cuts_select U hn _ h] with s hs
  rw [tuples_iff]
  filter_upwards [hg.filter_mono hU] with m hm
  exact cuts_select U hm _ hs

def mark (q j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / q
def boundary (q : ℕ) (w : ℝ) : ℕ := ⌊w * q + 1 / 2⌋₊
def slot (n : ℕ) (w t : ℝ) : ℕ := ⌈t / w * n⌉₊ - 1

theorem mark_mem {q j : ℕ} (hj : j < q) : 0 < mark q j ∧ mark q j < 1 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  have he : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
  unfold mark
  exact ⟨by positivity, (div_lt_iff₀ hq).2 (by linarith)⟩

theorem mark_boundary {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 ≤ w) (j : ℕ) :
    j < boundary q w ↔ mark q j ≤ w := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  change j + 1 ≤ ⌊w * q + 1 / 2⌋₊ ↔ _
  rw [Nat.le_floor_iff (by positivity), Nat.cast_add, Nat.cast_one, mark, div_le_iff₀ hq']
  constructor <;> intro h <;> linarith

theorem boundary_le {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    boundary q w ≤ q := by
  by_contra! h
  have he := (mark_boundary hq hw q).1 h
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have := (div_le_iff₀ hq').1 (le_trans he hw')
  linarith

theorem slot_lt {n d : ℕ} (hn : 0 < n) {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    slot n w t < d ↔ t ≤ w * ((d : ℝ) / n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : 0 < ⌈t / w * n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  unfold slot
  rw [Nat.sub_lt_iff_lt_add h, Nat.lt_succ_iff, Nat.ceil_le, ← le_div_iff₀ hn',
    div_le_iff₀ hw, mul_comm _ w]

theorem slots_increasing {q n r : ℕ} (hq : 0 < q) (hn : q < n)
    {t : ℕ → ℝ} {w : ℝ} (hw : w ≤ 1)
    (ht : ∀ i < r, 0 < t i ∧ t i ≤ w)
    (hgap : ∀ i j, i < j → j < r → t i + 1 / q ≤ t j) :
    Positions r n (fun j => slot n w (t j)) := by
  have hn0 := hq.trans hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  constructor
  · intro i hi
    obtain ⟨h, h'⟩ := ht i hi
    rw [slot_lt hn0 (h.trans_le h') h, div_self hn'.ne', mul_one]
    exact h'
  intro i j hij hj
  obtain ⟨hi, hi'⟩ := ht i (hij.trans hj)
  have hw' := hi.trans_le hi'
  have h1 : (t i / w * n) + 1 ≤ t j / w * n := by
    have h2 : 1 ≤ (1 / (q : ℝ)) * n := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hq', one_mul]
      exact_mod_cast hn.le
    have h3 := mul_le_mul_of_nonneg_right (hgap i j hij hj) hn'.le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← le_sub_iff_add_le', ← sub_div,
        le_div_iff₀ hw']
    linarith
  have h2 : (⌈t i / w * n⌉₊ : ℝ) < t j / w * n :=
    (Nat.ceil_lt_add_one (by positivity)).trans_le h1
  have h3 := Nat.lt_ceil.mpr h2
  have h4 : 0 < ⌈t i / w * n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  simp only [slot]
  omega

theorem mark_gap {q : ℕ} (hq : 0 < q) {i j : ℕ} (h : i < j) :
    mark q i + 1 / q ≤ mark q j := by
  have he : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  unfold mark
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def marked (q : ℕ) (w : ℝ) (z : CutIndex × CutIndex) : CutsSeq :=
  let p := boundary q w
  joinCuts p (selectCuts p (fun i => slot z.1.1 w (mark q i)) z.1.2)
    (selectCuts (q - p) (fun i => slot z.2.1 (1-w) (mark q (p+i) - w)) z.2.2)

/-- Formula (4.7) as convergence of the selected tuple to the cut filter.
No continuity or boundedness of a test function is required. -/
theorem marked_law {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Tendsto (marked q w) (doubleCuts U : Filter _) (cuts U q : Filter _) := by
  let p := boundary q w
  have hp : p ≤ q := boundary_le hq hw hw'
  have h₁ : ∀ᶠ n in atTop, Positions p n (fun i => slot n w (mark q i)) := by
    filter_upwards [eventually_gt_atTop q] with n hn
    apply slots_increasing hq hn hw'
    · exact fun i hi => ⟨(mark_mem (hi.trans_le hp)).1, (mark_boundary hq hw i).1 hi⟩
    exact fun _ _ hij _ => mark_gap hq hij
  have h₂ : ∀ᶠ n in atTop, Positions (q-p) n
      (fun i => slot n (1-w) (mark q (p+i) - w)) := by
    filter_upwards [eventually_gt_atTop q] with n hn
    apply slots_increasing hq hn (by linarith)
    · intro i hi
      have h : w < mark q (p+i) := lt_of_not_ge fun he =>
        (Nat.not_lt_of_ge (Nat.le_add_right p i)) ((mark_boundary hq hw _).2 he)
      exact ⟨sub_pos.mpr h, sub_le_sub (mark_mem (show p+i < q by omega)).2.le le_rfl⟩
    intro i j hij hj
    have := mark_gap hq (Nat.add_lt_add_left hij p)
    linarith
  have h := selection_law hU h₁ h₂
  rw [Nat.add_sub_of_le hp] at h
  exact h

end FPPc0
end
