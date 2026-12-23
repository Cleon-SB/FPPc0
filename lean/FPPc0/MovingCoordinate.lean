import FPPc0.ChangeTail

/-! # A single moving coordinate for all local comparisons -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ} {C : Set SeqB} {R : ℝ}

theorem radius_frequent (z : SeqB) (n : ℕ) {r : ℝ} (hr : r < radius z) :
    ∃ k ≥ n, r < |z k| := by
  by_contra! h
  have hr0 := (abs_nonneg _).trans (h n le_rfl)
  have hn : truncation n z ∈ nullSpace := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    change (0 : ℝ) = if k < n then z k else 0
    exact (ite_eq_right (not_lt.mpr hk)).symm
  apply not_le.mpr hr
  refine (radius_le hn).trans ((BoundedContinuousFunction.norm_le hr0).2 ?_)
  intro k
  change ‖z k - if k < n then z k else 0‖ ≤ r
  split
  · simpa using hr0
  next hk => simpa [Real.norm_eq_abs] using h k (le_of_not_gt hk)

theorem moving_choice (hU : (U : Filter ℕ) ≤ atTop) (z : SeqB)
    (v : CutIndex → SeqB) (hv : ∀ a, v a ∈ nullSpace) :
    ∃ j : CutIndex → ℕ, (∀ a, ∀ i < cutLength a, a.2 i < j a) ∧
      Tendsto (fun a => |z (j a)|) (tuples U : Filter _) (𝓝 (radius z)) ∧
      Tendsto (fun a => |v a (j a)|) (tuples U : Filter _) (𝓝 0) := by
  let δ := fun a : CutIndex => 1 / ((a.1 : ℝ) + 1)
  have hδ : Tendsto δ (tuples U : Filter _) (𝓝 0) := by
    have hp : Tendsto (fun a : CutIndex => a.1) (tuples U : Filter _) atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      rw [tuples_iff]
      filter_upwards [(eventually_ge_atTop b).filter_mono hU] with n hn
      exact Eventually.of_forall fun _ => hn
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hp
  have h (a : CutIndex) : ∃ k, (∀ i < cutLength a, a.2 i < k) ∧
      abs (|z k| - radius z) < δ a ∧ |v a k| < δ a := by
    have hd : 0 < δ a := by unfold δ; positivity
    have hh : Tendsto (fun k => v a k) atTop (𝓝 0) := hv a
    have hz := radius_eventually (lt_add_of_pos_right (radius z) hd)
    have he := hh.norm.eventually_lt_const (show ‖(0 : ℝ)‖ < δ a by simpa using hd)
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hz.and he)
    let m := (Finset.range (cutLength a)).sup a.2
    obtain ⟨k, hk, hl⟩ := radius_frequent z (max n (m+1)) (sub_lt_self (radius z) hd)
    obtain ⟨hz', hv'⟩ := hn k ((le_max_left _ _).trans hk)
    rw [Real.norm_eq_abs] at hz' hv'
    refine ⟨k, ?_, abs_lt.2 ⟨by linarith, by linarith⟩, hv'⟩
    intro i hi
    have hle : a.2 i ≤ m := Finset.le_sup (f := a.2) (Finset.mem_range.mpr hi)
    omega
  choose j hj using h
  refine ⟨j, fun a => (hj a).1, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun a => (hj a).2.1.le) hδ
  exact squeeze_zero (fun _ => abs_nonneg _) (fun a => (hj a).2.2.le) hδ


theorem scalar_pin {ξ z t r s : ℝ}
    (h : |ξ| ≤ r) (h' : |ξ - z| ≤ s) :
    |ξ-t*z| ≤ max (r-t*|z|) (s-(1 - t)*|z|) := by
  have ha := abs_le.mp h
  have hb := abs_le.mp h'
  obtain h₁ | h₁ := le_total 0 z
  · rw [abs_of_nonneg h₁, abs_le]
    exact ⟨neg_le.mp (le_max_of_le_right (by linarith)),
      le_max_of_le_left (by linarith)⟩
  rw [abs_of_nonpos h₁, abs_le]
  exact ⟨neg_le.mp (le_max_of_le_left (by linarith)),
    le_max_of_le_right (by linarith)⟩

theorem pin_limit {α : Type} {B : Filter α} {ξ z r s : α → ℝ} {t d : ℝ}
    (hz : Tendsto (fun i => |z i|) B (𝓝 d))
    (hr : Tendsto r B (𝓝 (t * d))) (hs : Tendsto s B (𝓝 ((1 - t) * d)))
    (h₁ : ∀ i, |ξ i| ≤ r i) (h₂ : ∀ i, |ξ i - z i| ≤ s i) :
    Tendsto (fun i => |ξ i - t*z i|) B (𝓝 0) := by
  have ht := (hr.sub (hz.const_mul t)).max (hs.sub (hz.const_mul (1 - t)))
  simp only [sub_self, max_self] at ht
  exact squeeze_zero (fun _ => abs_nonneg _) (fun i => scalar_pin (h₁ i) (h₂ i)) ht

theorem small_splice {N L : Seminorm ℝ SeqB} (hflat : FlatTest N L)
    (hL : ∀ x, ‖x‖ ≤ L x) (hU : (U : Filter ℕ) ≤ atTop)
    {p z : SeqB} {c : ℝ} {f : CutIndex → SeqB}
    (he : Tendsto (fun a => f a - (cutMean a p + c • (z - cutMean a z)))
      (tuples U : Filter _) (𝓝 0))
    (hs : L p ≤ |c| * radius z / 2) :
    Tendsto (fun a => N (f a)) (tuples U : Filter _) (𝓝 (|c| * radius z)) := by
  obtain ⟨hc, hn⟩ := mixed_tail_limit hU p z c
  have hp : ‖p‖ ≤ |c| * radius z := by linarith [hL p, norm_nonneg p]
  rw [max_eq_right hp] at hn
  obtain ⟨hc', hn'⟩ := transfer_limits he hc hn
  exact (hflat hc' hn').2 hs


/-- Lemma 5.5. The moving coordinate is independent of the new point
and its level. Only the two endpoint estimates on the images are needed. -/
theorem pin_coordinate {N L : Seminorm ℝ SeqB} (hflat : FlatTest N L)
    (hL : ∀ x, ‖x‖ ≤ L x) (hU : (U : Filter ℕ) ≤ atTop)
    {z x : SeqB} {s : CutIndex → C} (hs : GoodFamily U R z s)
    {j : CutIndex → ℕ} (hj : Tendsto (fun a => |z (j a)|) (tuples U : Filter _) (𝓝 (radius z)))
    {v : CutIndex → SeqB} (hv : Tendsto (fun a => |v a (j a)|) (tuples U : Filter _) (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsmall : L (x - z) ≤ min t (1 - t) * radius z / 2)
    {Y G : CutIndex → SeqB}
    (he : Tendsto (fun a => Y a - (cutMean a x + t • (z - cutMean a z)))
      (tuples U : Filter _) (𝓝 0))
    (hg : ∀ a, ‖G a - v a‖ ≤ N (Y a - s a))
    (hg' : ∀ a, ‖G a - z‖ ≤ N (Y a - z)) :
    Tendsto (fun a => |G a (j a) - t * z (j a)|) (tuples U : Filter _) (𝓝 0) := by
  have h₁ : Tendsto (fun a => N (Y a - s a)) (tuples U : Filter _) (𝓝 (t * radius z)) := by
    have hb : L (x - z) ≤ |t| * radius z / 2 := by
      rw [abs_of_nonneg ht]
      exact hsmall.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (radius_nonneg z)) (by norm_num))
    have h := small_splice hflat hL hU (f := fun a => Y a - s a) (c := t) (p := x - z)
      (z := z) (by
        have ha (a : CutIndex) : (Y a - s a) - (cutMean a (x - z) + t • (z - cutMean a z)) =
            (Y a - (cutMean a x + t • (z - cutMean a z))) - ((s a : SeqB) - cutMean a z) := by
          rw [map_sub]; abel
        simp only [ha]
        simpa only [sub_zero] using he.sub (cut_error hs)) hb
    rwa [abs_of_nonneg ht] at h
  have h₂ : Tendsto (fun a => N (Y a - z)) (tuples U : Filter _) (𝓝 ((1 - t) * radius z)) := by
    have hb : L (x - z) ≤ |t-1| * radius z / 2 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht')]
      exact hsmall.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (radius_nonneg z)) (by norm_num))
    have h := small_splice hflat hL hU (f := fun a => Y a - z) (c := t-1) (p := x - z)
      (z := z) (by
        have ha (a : CutIndex) : (Y a - z) - (cutMean a (x - z) + (t-1) • (z - cutMean a z)) =
            Y a - (cutMean a x + t • (z - cutMean a z)) := by
          rw [map_sub]
          module
        simp only [ha]
        exact he) hb
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht')] at h
  have hr := h₁.add hv
  rw [add_zero] at hr
  apply pin_limit (ξ := fun a => G a (j a)) (z := fun a => z (j a)) hj hr h₂
  · intro a
    have hb : |G a (j a) - v a (j a)| ≤ N (Y a - s a) := by
      rw [← Real.norm_eq_abs]
      exact ((G a - v a).norm_coe_le_norm _).trans (hg a)
    have he' := abs_add_le (G a (j a) - v a (j a)) (v a (j a))
    rw [sub_add_cancel] at he'
    exact he'.trans (add_le_add_left hb _)
  intro a
  rw [← Real.norm_eq_abs]
  exact ((G a - z).norm_coe_le_norm _).trans (hg' a)

end FPPc0
end
