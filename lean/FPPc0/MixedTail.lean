import FPPc0.TailRadius

/-! # Averages joining a prescribed head to a prescribed tail -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ}

def splice (a : CutIndex) (p z : SeqB) := cutMean a (p-z) + z

theorem splice_coordinates (hU : (U : Filter ℕ) ≤ atTop) (p z : SeqB) :
    Tendsto (fun a => coords (splice a p z)) (tuples U : Filter _) (𝓝 (coords p)) := by
  simpa only [splice, map_add, map_sub, sub_add_cancel] using
    (cutMean_coords hU (p-z)).add_const (coords z)

theorem cutMean_mem_null (a : CutIndex) (x : SeqB) : cutMean a x ∈ nullSpace := by
  change (cutLength a : ℝ)⁻¹ • ∑ j ∈ Finset.range (cutLength a),
    truncation (a.2 j) x ∈ nullSpace
  apply nullSpace.smul_mem
  apply nullSpace.sum_mem
  intro i _
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (a.2 i)] with k hk
  change (0 : ℝ) = if k < a.2 i then x k else 0
  exact (ite_eq_right (not_lt.mpr hk)).symm

theorem splice_lower (a : CutIndex) (p z : SeqB) : radius z ≤ ‖splice a p z‖ := by
  have h := radius_le (x := z) (nullSpace.neg_mem (cutMean_mem_null a (p-z)))
  rwa [sub_neg_eq_add, add_comm] at h

theorem splice_upper (a : CutIndex) (p z : SeqB) {r : ℝ}
    (hp : ‖p‖ ≤ r) {m : ℕ} (hz : ∀ k ≥ m, ‖z k‖ ≤ r)
    (ha : ∀ j < cutLength a, m ≤ a.2 j) : ‖splice a p z‖ ≤ r := by
  let f := fun i => truncation i (p-z) + z
  have hn : (0 : ℝ) < cutLength a := Nat.cast_pos.mpr (cutLength_pos a)
  have he : splice a p z = meanAt (cutLength a) a.2 f := by
    unfold splice
    change meanAt (cutLength a) a.2 (fun i => truncation i (p-z)) + z = _
    unfold meanAt f
    rw [Finset.sum_add_distrib, smul_add, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn.ne']
  rw [he, meanAt, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_le_iff₀ hn).2
  refine (norm_sum_le _ _).trans ?_
  have hb (j : ℕ) (hj : j ∈ Finset.range (cutLength a)) : ‖f (a.2 j)‖ ≤ r := by
    apply (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans hp)).2
    intro k
    change ‖(if k < a.2 j then p k - z k else 0) + z k‖ ≤ r
    split
    · rw [sub_add_cancel]
      exact (p.norm_coe_le_norm k).trans hp
    next h =>
      rw [zero_add]
      exact hz k ((ha j (Finset.mem_range.mp hj)).trans (le_of_not_gt h))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hb

theorem splice_limit (hU : (U : Filter ℕ) ≤ atTop) (p z : SeqB) :
    Tendsto (fun a => ‖splice a p z‖) (tuples U : Filter _) (𝓝 (max ‖p‖ (radius z))) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    rcases lt_max_iff.mp hr with h | h
    · by_cases h0 : 0 ≤ r
      · have hn := mt (BoundedContinuousFunction.norm_le (f := p) h0).2 (not_le.mpr h)
        push Not at hn
        obtain ⟨k, hk⟩ := hn
        have ht := (tendsto_pi_nhds.mp (splice_coordinates hU p z) k).norm
        filter_upwards [ht.eventually_const_lt hk] with a ha
        exact ha.trans_le ((splice a p z).norm_coe_le_norm k)
      · exact Eventually.of_forall fun a => (lt_of_not_ge h0).trans_le (norm_nonneg _)
    · exact Eventually.of_forall fun a => h.trans_le (splice_lower a p z)
  · intro r hr
    obtain ⟨s, hs, hs'⟩ := exists_between hr
    obtain ⟨hp, hz⟩ := max_lt_iff.mp hs
    obtain ⟨m, hm⟩ := eventually_atTop.1 (radius_eventually hz)
    filter_upwards [tuples_large hU m] with a ha
    exact (splice_upper a p z hp.le (fun k hk => (hm k hk).le) ha).trans_lt hs'

/-- Lemma 5.2 with arbitrary real multiplier, including negative values. -/
theorem mixed_tail_limit (hU : (U : Filter ℕ) ≤ atTop) (p z : SeqB) (c : ℝ) :
    Tendsto (fun a => coords (cutMean a p + c • (z - cutMean a z)))
      (tuples U : Filter _) (𝓝 (coords p)) ∧
    Tendsto (fun a => ‖cutMean a p + c • (z - cutMean a z)‖)
      (tuples U : Filter _) (𝓝 (max ‖p‖ (|c| * radius z))) := by
  have he (a : CutIndex) : cutMean a p + c • (z - cutMean a z) = splice a p (c • z) := by
    rw [splice, map_sub, cutMean_smul, smul_sub]
    abel
  simp only [he, ← radius_smul]
  exact ⟨splice_coordinates hU _ _, splice_limit hU _ _⟩

end FPPc0
end
