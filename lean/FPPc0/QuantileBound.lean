import FPPc0.CutSelection

/-! # Uniform error in the replacement of weighted cuts by equally weighted marks -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

/-- Number d of cuts that have already removed coordinate k. -/
def Dropped (s : CutsSeq) (n k d : ℕ) : Prop :=
  d ≤ n ∧ ∀ j < n, s j ≤ k ↔ j < d

theorem dropped_exists {s : CutsSeq} {n : ℕ}
    (hs : ∀ i j, i < j → j < n → s i < s j) (k : ℕ) :
    ∃ d, Dropped s n k d := by
  have he : ∃ j, n ≤ j ∨ k < s j := ⟨n, Or.inl le_rfl⟩
  let d := Nat.find he
  refine ⟨d, Nat.find_min' he (Or.inl le_rfl), ?_⟩
  intro j hj
  have hd : n ≤ d ∨ k < s d := Nat.find_spec he
  constructor
  · intro h
    by_contra! h'
    have hkd := hd.resolve_left (by omega)
    rcases h'.eq_or_lt with h₁ | h₁
    · exact (not_lt_of_ge h) (h₁ ▸ hkd)
    have := hs d j h₁ hj
    omega
  · intro h
    exact le_of_not_gt fun h' => Nat.find_min he h (Or.inr h')

theorem mean_dropped {s : CutsSeq} {n k d : ℕ} (hn : 0 < n)
    (hd : Dropped s n k d) (x : SeqB) :
    meanAt n s (fun i => truncation i x) k = (1 - (d : ℝ) / n) * x k := by
  rw [meanAt_apply]
  have he : ∑ j ∈ Finset.range n, truncation (s j) x k =
      ∑ j ∈ Finset.range n, (x k - if j < d then x k else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    change (if k < s j then x k else 0) = _
    simp only [← hd.2 j (Finset.mem_range.mp hj)]
    by_cases h : k < s j
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  have hf : (Finset.range n).filter (fun j => j < d) = Finset.range d := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun h => h.trans_le hd.1
  rw [he, Finset.sum_sub_distrib, ← Finset.sum_filter, hf]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem ratio_mem {d n : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    0 ≤ (d : ℝ) / n ∧ (d : ℝ) / n ≤ 1 := by
  exact ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < n)).2 (by exact_mod_cast hd)⟩

theorem boundary_error {q : ℕ} (hq : 0 < q) {u : ℝ} (hu : 0 ≤ u) :
    |(boundary q u : ℝ) / q - u| ≤ 1 / q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h := Nat.floor_le (show 0 ≤ u * q + 1 / 2 by positivity)
  have h' := Nat.lt_floor_add_one (u * q + 1 / 2)
  unfold boundary
  generalize ⌊u * (q : ℝ) + 1 / 2⌋₊ = j at h h' ⊢
  rw [abs_le]
  constructor <;> field_simp <;> linarith


theorem dropped_marked {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    {a b : CutIndex} (ha : 0 < a.1) (hb : 0 < b.1)
    {k d e : ℕ} (hd : Dropped a.2 a.1 k d) (he : Dropped b.2 b.1 k e)
    (hde : d = a.1 ∨ e = 0) :
    Dropped (marked q w (a, b)) q k
      (boundary q (w * (d / (a.1 : ℝ)) + (1-w) * (e / (b.1 : ℝ)))) := by
  let u := w * (d / (a.1 : ℝ)) + (1-w) * (e / (b.1 : ℝ))
  obtain ⟨hd0, hd1⟩ := ratio_mem ha hd.1
  obtain ⟨he0, he1⟩ := ratio_mem hb he.1
  have hw0 := sub_nonneg.mpr hw'
  have hu : 0 ≤ u := add_nonneg (mul_nonneg hw hd0) (mul_nonneg hw0 he0)
  have h₁ := mul_le_mul_of_nonneg_left hd1 hw
  have h₂ := mul_le_mul_of_nonneg_left he1 hw0
  have hu' : u ≤ 1 := by unfold u; linarith
  refine ⟨boundary_le hq hu hu', ?_⟩
  intro i hi
  rw [mark_boundary hq hu]
  unfold u
  obtain ⟨hi0, hi1⟩ := mark_mem hi
  by_cases h : i < boundary q w
  · have h' := (mark_boundary hq hw i).1 h
    have hwpos := hi0.trans_le h'
    have hs : slot a.1 w (mark q i) < a.1 := by
      rw [slot_lt ha hwpos hi0, div_self (by positivity), mul_one]
      exact h'
    simp only [marked, joinCuts, selectCuts, ite_eq_left h, hd.2 _ hs, slot_lt ha hwpos hi0]
    rcases hde with hda | heb
    · rw [hda, div_self (by positivity), mul_one]
      exact iff_of_true h' (h'.trans (le_add_of_nonneg_right (mul_nonneg hw0 he0)))
    · simp [heb]
  · have h' := lt_of_not_ge fun hh => h ((mark_boundary hq hw i).2 hh)
    have hwpos := sub_pos.mpr (h'.trans hi1)
    have hi' := sub_pos.mpr h'
    have hs : slot b.1 (1-w) (mark q i - w) < b.1 := by
      rw [slot_lt hb hwpos hi', div_self (by positivity), mul_one]
      linarith
    have hp : i - boundary q w < q - boundary q w := by omega
    simp only [marked, joinCuts, selectCuts, ite_eq_right h, ite_eq_left hp,
      Nat.add_sub_of_le (le_of_not_gt h), he.2 _ hs, slot_lt hb hwpos hi']
    rcases hde with hda | heb
    · rw [hda, div_self (by positivity), mul_one]
      constructor <;> intro hh <;> linarith
    · simp only [heb, Nat.cast_zero, zero_div, mul_zero, add_zero]
      exact iff_of_false (not_le.mpr hi') (by linarith)


def OrderedPair (z : CutIndex × CutIndex) : Prop :=
  0 < z.1.1 ∧ 0 < z.2.1 ∧
  (∀ i j, i < j → j < z.1.1 → z.1.2 i < z.1.2 j) ∧
  (∀ i j, i < j → j < z.2.1 → z.2.2 i < z.2.2 j) ∧
  ∀ i < z.1.1, ∀ j < z.2.1, z.1.2 i < z.2.2 j

theorem ordered_pair {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∀ᶠ z in (doubleCuts U : Filter _), OrderedPair z := by
  rw [doubleCuts_iff, tuples_iff]
  filter_upwards [(eventually_gt_atTop 0).filter_mono hU] with l hl
  filter_upwards [cuts_separated hU l id] with s hs
  rw [tuples_iff]
  filter_upwards [(eventually_gt_atTop 0).filter_mono hU] with m hm
  filter_upwards [cuts_separated hU m id, cuts_large hU m (s (l-1)+1)] with t ht hb
  refine ⟨hl, hm, hs, ht, ?_⟩
  intro i hi j hj
  change i < l at hi
  change j < m at hj
  change s i < t j
  have := hb j hj
  by_cases he : i = l-1
  · rw [he]
    exact this
  have hh : s i < s (l-1) := hs i (l-1) (by omega) (by omega)
  omega


def sampledMean (q : ℕ) (w : ℝ) (z : CutIndex × CutIndex) (x : SeqB) :=
  meanAt q (marked q w z) (fun i => truncation i x)

/-- A deterministic quantile bound, including both endpoints. -/
theorem sampled_bound {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    {a b : CutIndex} (h : OrderedPair (a, b)) (x : SeqB) :
    ‖w • cutMean a x + (1-w) • cutMean b x - sampledMean q w (a, b) x‖ ≤ ‖x‖ / q := by
  obtain ⟨ha, hb, hs, ht, hab⟩ := h
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro k
  obtain ⟨d, hd⟩ := dropped_exists hs k
  obtain ⟨e, he⟩ := dropped_exists ht k
  have hde : d = a.1 ∨ e = 0 := by
    by_cases hh : e = 0
    · exact Or.inr hh
    have hz := (he.2 0 (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hh) he.1)).2 (by omega)
    apply Or.inl
    apply le_antisymm hd.1
    by_contra! h
    exact (lt_irrefl d) ((hd.2 d h).1 ((hab d h 0 hb).le.trans hz))
  have hr := dropped_marked hq hw hw' ha hb hd he hde
  have hma : cutMean a x k = (1 - (d : ℝ) / a.1) * x k := by
    change meanAt (max 1 a.1) a.2 _ k = _
    rw [max_eq_right (show 1 ≤ a.1 from ha)]
    exact mean_dropped ha hd x
  have hmb : cutMean b x k = (1 - (e : ℝ) / b.1) * x k := by
    change meanAt (max 1 b.1) b.2 _ k = _
    rw [max_eq_right (show 1 ≤ b.1 from hb)]
    exact mean_dropped hb he x
  let u := w * (d / (a.1 : ℝ)) + (1-w) * (e / (b.1 : ℝ))
  have hu : 0 ≤ u := add_nonneg (mul_nonneg hw (ratio_mem ha hd.1).1)
    (mul_nonneg (sub_nonneg.mpr hw') (ratio_mem hb he.1).1)
  change ‖w * cutMean a x k + (1-w) * cutMean b x k - sampledMean q w (a, b) x k‖ ≤ _
  rw [hma, hmb, sampledMean, mean_dropped hq hr x, Real.norm_eq_abs]
  calc
    _ = |((boundary q u : ℝ) / q - u) * x k| := by unfold u; congr 1; ring
    _ ≤ 1 / (q : ℝ) * ‖x‖ := by
      rw [abs_mul, ← Real.norm_eq_abs (x k)]
      exact mul_le_mul (boundary_error hq hu) (x.norm_coe_le_norm k)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end FPPc0
end
