import FPPc0.WeightedNorm

/-! # Closed sublevels and the limit of the norms of truncations -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

theorem coord_lower {ι : Type} {D : Filter ι} [D.NeBot] {v : ι → SeqB}
    {x : SeqB} {A : ℝ} (hc : Tendsto (fun i => coords (v i)) D (𝓝 (coords x)))
    (hn : Tendsto (fun i => ‖v i‖) D (𝓝 A)) : ‖x‖ ≤ A := by
  have hA := ge_of_tendsto hn (Eventually.of_forall fun i => norm_nonneg _)
  apply (BoundedContinuousFunction.norm_le hA).2
  intro k
  exact le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hc k).norm hn
    (Eventually.of_forall fun i => (v i).norm_coe_le_norm k)

theorem ultra_norm {ι : Type} (D : Ultrafilter ι) {f : ι → SeqB} {r : ℝ}
    (hb : ∀ᶠ i in (D : Filter _), ‖f i‖ ≤ r) :
    ∃ A : ℝ, A ≤ r ∧ Tendsto (fun i => ‖f i‖) (D : Filter _) (𝓝 A) := by
  have hm : (↑(D.map (fun i => ‖f i‖)) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 r) := by
    apply le_principal_iff.mpr
    apply Ultrafilter.mem_map.mpr
    exact hb.mono fun i hi => ⟨norm_nonneg _, hi⟩
  obtain ⟨A, hA, ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
  exact ⟨A, hA.2, ht⟩

namespace Weights
variable (W : Weights)

theorem mono {x : SeqB} {A B : ℝ} (h : A ≤ B) : W.value A x ≤ W.value B x := by
  refine W.value_le (h.trans (W.base_le _ _)) ?_
  intro i
  exact (add_le_add_left (mul_le_mul_of_nonneg_left h (W.coeff i).1)
    (W.b i * |W.f i x|)).trans (W.term_le B x i)

theorem sublevels (r : ℝ) : IsClosed (coords '' {z : SeqB | W.norm z ≤ r}) := by
  let S : Set SeqB := {z | W.norm z ≤ r}
  apply isClosed_of_closure_subset
  intro p hp
  have hh := (compact_coordHull (C := S) (R := r)
    (fun x hx => (W.lower x).trans hx)).1
  obtain ⟨x, _, rfl⟩ := (show p ∈ coords '' coordHull S by rw [hh]; exact hp)
  obtain ⟨D, hd, hc⟩ := mem_closure_iff_ultrafilter.mp hp
  let v : (ℕ → ℝ) → SeqB := Function.invFun coords
  have hv (y : SeqB) : v (coords y) = y := Function.leftInverse_invFun coords_injective y
  have hd' : ∀ᶠ i in (D : Filter _), W.norm (v i) ≤ r ∧ coords (v i) = i := by
    filter_upwards [show ∀ᶠ i in (D : Filter _), i ∈ coords '' S from hd] with i hi
    obtain ⟨y, hy, rfl⟩ := hi
    rw [hv]
    exact ⟨hy, rfl⟩
  obtain ⟨A, _, hn⟩ := ultra_norm D (f := v) (r := r)
    (hd'.mono fun _ h => (W.lower _).trans h.1)
  have ht : Tendsto (fun i => coords (v i)) (D : Filter _) (𝓝 (coords x)) :=
    (tendsto_id.mono_left hc).congr' (hd'.mono fun _ h => h.2.symm)
  have hb := le_of_tendsto (W.limit ht hn) (hd'.mono fun _ h => h.1)
  exact ⟨x, (W.mono (x := x) (coord_lower ht hn)).trans hb, rfl⟩

theorem trunc_limit (x : SeqB) :
    Tendsto (fun n => W.norm (truncation n x)) atTop (𝓝 (W.norm x)) := by
  have hc : Tendsto (fun n => coords (truncation n x)) atTop (𝓝 (coords x)) := by
    apply tendsto_pi_nhds.2
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (ite_eq_left hn).symm
  apply W.limit (A := ‖x‖) hc
  apply tendsto_order.2
  constructor
  · intro r hr
    by_cases h : 0 ≤ r
    · have hneg := mt (BoundedContinuousFunction.norm_le (f := x) h).2 (not_le.mpr hr)
      push Not at hneg
      obtain ⟨k,hk⟩ := hneg
      filter_upwards [((tendsto_pi_nhds.mp hc k).norm.eventually_const_lt hk)] with i hi
      exact hi.trans_le ((truncation i x).norm_coe_le_norm _)
    exact Eventually.of_forall fun _ => (lt_of_not_ge h).trans_le (norm_nonneg _)
  intro r hr
  apply Eventually.of_forall
  intro n
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (norm_nonneg x)).2 ?_) hr
  intro k
  change ‖if k < n then x k else (0 : ℝ)‖ ≤ _
  split
  · exact x.norm_coe_le_norm k
  · simp

end Weights
end FPPc0
end
