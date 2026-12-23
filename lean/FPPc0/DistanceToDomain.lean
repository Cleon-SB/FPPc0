import FPPc0.MixedTail

/-! # Passing from a splice to its norm approximants -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0

variable {ι : Type} {B : Filter ι} {U : Ultrafilter ℕ} {C : Set SeqB} {R : ℝ}

/-- The part of the profile criterion used in Section 5. -/
def FlatTest (N L : Seminorm ℝ SeqB) : Prop :=
  ∀ {α : Type} {D : Filter α} [D.NeBot] {f : α → SeqB} {p : SeqB} {A : ℝ},
    Tendsto (fun i => coords (f i)) D (𝓝 (coords p)) →
    Tendsto (fun i => ‖f i‖) D (𝓝 A) →
    (Tendsto (fun i => N (f i)) D (𝓝 A) ↔ L p ≤ A / 2)

theorem small_coordinates {f : ι → SeqB} (h : Tendsto f B (𝓝 0)) :
    Tendsto (fun i => coords (f i)) B (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Pi.zero_apply, sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (f i).norm_coe_le_norm k)
    (by simpa only [norm_zero] using h.norm)

theorem transfer_limits {f g : ι → SeqB} {p : SeqB} {A : ℝ}
    (hd : Tendsto (fun i => f i - g i) B (𝓝 0))
    (hc : Tendsto (fun i => coords (g i)) B (𝓝 (coords p)))
    (hn : Tendsto (fun i => ‖g i‖) B (𝓝 A)) :
    Tendsto (fun i => coords (f i)) B (𝓝 (coords p)) ∧
    Tendsto (fun i => ‖f i‖) B (𝓝 A) := by
  constructor
  · simpa only [map_sub, sub_add_cancel, zero_add] using (small_coordinates hd).add hc
  have he : Tendsto (fun i => ‖f i‖ - ‖g i‖) B (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun i => abs_norm_sub_norm_le _ _)
      (by simpa only [norm_zero] using hd.norm)
  simpa only [sub_add_cancel, zero_add] using he.add hn

theorem cut_error {x : SeqB} {s : CutIndex → C} (hs : GoodFamily U R x s) :
    Tendsto (fun a => (s a : SeqB) - cutMean a x) (tuples U : Filter _) (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero] using hs.1

theorem distance_limits (hU : (U : Filter ℕ) ≤ atTop)
    {x : SeqB} {s : CutIndex → C} (hs : GoodFamily U R x s) :
    Tendsto (fun a => coords (s a)) (tuples U : Filter _) (𝓝 (coords x)) ∧
    Tendsto (fun a => ‖x - (s a : SeqB)‖) (tuples U : Filter _) (𝓝 (radius x)) := by
  constructor
  · simpa only [map_sub, sub_add_cancel, zero_add] using
      (small_coordinates (cut_error hs)).add (cutMean_coords hU x)
  have hd : Tendsto (fun a => (x - (s a : SeqB)) - splice a 0 x)
      (tuples U : Filter _) (𝓝 0) := by
    have he (a : CutIndex) : (x - (s a : SeqB)) - splice a 0 x =
        -((s a : SeqB) - cutMean a x) := by
      rw [splice, zero_sub, map_neg]
      abel
    simpa only [he, neg_zero] using (cut_error hs).neg
  have h := (transfer_limits (f := fun a => x - (s a : SeqB))
    (g := fun a => splice a 0 x) hd (splice_coordinates hU 0 x) (splice_limit hU 0 x)).2
  simpa only [norm_zero, max_eq_right (radius_nonneg x)] using h

theorem distance_to_set (hU : (U : Filter ℕ) ≤ atTop) (hn : C ⊆ nullSpace)
    {x : SeqB} {s : CutIndex → C} (hs : GoodFamily U R x s) :
    infDist x C = radius x := by
  refine le_antisymm (ge_of_tendsto (distance_limits hU hs).2 ?_) ?_
  · exact Eventually.of_forall fun a => by
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem (s a).property
  · apply (le_infDist (show C.Nonempty from ⟨_, (s (0, id)).property⟩)).2
    intro d hd
    rw [dist_eq_norm]
    exact radius_le (hn hd)

theorem distance_in_norm {N L : Seminorm ℝ SeqB} (hflat : FlatTest N L)
    (hU : (U : Filter ℕ) ≤ atTop) {x : SeqB} {s : CutIndex → C} (hs : GoodFamily U R x s) :
    Tendsto (fun a => N (x - (s a : SeqB))) (tuples U : Filter _) (𝓝 (radius x)) := by
  obtain ⟨hc, hn⟩ := distance_limits hU hs
  have h : Tendsto (fun a => coords (x - (s a : SeqB))) (tuples U : Filter _) (𝓝 (coords 0)) := by
    simpa only [map_sub, sub_self, map_zero] using hc.const_sub (coords x)
  exact (hflat h hn).2 (by rw [map_zero]; exact div_nonneg (radius_nonneg x) (by norm_num))

/-- Coordinate closure intersects the null sequences exactly in C.
This proof uses the averages instead of duality. -/
theorem intersection_null (hU : (U : Filter ℕ) ≤ atTop) (hC : Convex ℝ C)
    (hR : 0 ≤ R) (hb : ∀ y ∈ C, ‖y‖ ≤ R) (hn : C ⊆ nullSpace) (hcl : IsClosed C) :
    coordHull C ∩ (nullSpace : Set SeqB) = C := by
  refine Set.Subset.antisymm ?_ (fun x hx => ⟨subset_coordHull C hx, hn hx⟩)
  rintro x ⟨hx, hx'⟩
  obtain ⟨s, hs⟩ := good_family hU hC hR hb (fun _ h => hn h) ⟨x,hx⟩
  have he := distance_to_set hU hn (x := x) hs
  by_contra h
  have hp := (infDist_pos_iff_notMem_closure (x := x) (show C.Nonempty from
    ⟨_, (s (0, id)).property⟩)).1 (by rw [hcl.closure_eq]; exact h)
  rw [he, (radius_zero_iff x).2 hx'] at hp
  exact lt_irrefl _ hp

end FPPc0
end
