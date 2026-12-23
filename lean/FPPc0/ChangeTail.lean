import FPPc0.DistanceToDomain

/-! # Changing a tail without changing the coordinate limit of its image -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ} {C : Set SeqB} {R M : ℝ}
  {T : C → C} {F : coordHull C → coordHull C}

def along (z d : SeqB) (ρ : ℝ) := ρ • z + (1-ρ) • d
def replaceTail (z d u : SeqB) (ρ t : ℝ) :=
  t • z + (ρ-t) • u + (1-ρ) • d

theorem replace_rep {z d u : SeqB} (hd : d ∈ C) (hu : u ∈ C)
    (hC : Convex ℝ C) {ρ t : ℝ} (ht : t ≤ ρ) (hr : ρ ≤ 1) (ht' : t < 1) :
    ∃ e ∈ C, replaceTail z d u ρ t = along z e t := by
  have h := sub_pos.mpr ht'
  have he : (ρ-t)/(1-t) + (1-ρ)/(1-t) = 1 := by
    rw [← add_div, add_comm, sub_add_sub_cancel, div_self h.ne']
  refine ⟨_, hC hu hd (div_nonneg (sub_nonneg.mpr ht) h.le)
    (div_nonneg (sub_nonneg.mpr hr) h.le) he, ?_⟩
  rw [replaceTail, along, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne', add_assoc]

theorem replace_mem {K : Set SeqB} (hK : Convex ℝ K) (hC : Convex ℝ C)
    (hsub : C ⊆ K) {z d u : SeqB} (hz : z ∈ K) (hd : d ∈ C) (hu : u ∈ C)
    {ρ t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ρ) (hr : ρ ≤ 1) :
    replaceTail z d u ρ t ∈ K := by
  rcases (ht.trans hr).eq_or_lt with h | h
  · have he := le_antisymm hr (h ▸ ht)
    simpa [replaceTail, he, h] using hz
  obtain ⟨e, he, eq⟩ := replace_rep (z := z) hd hu hC ht hr h
  rw [eq]
  exact hK hz (hsub he) ht0 (sub_nonneg.mpr h.le) (by ring)

theorem null_error (hU : (U : Filter ℕ) ≤ atTop) {d : SeqB} (hd : d ∈ nullSpace) :
    Tendsto (fun a => d - cutMean a d) (tuples U : Filter _) (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [sub_zero] using cutMean_null hU d hd

theorem change_error (hU : (U : Filter ℕ) ≤ atTop) {z d : SeqB}
    {s : CutIndex → C} (hs : GoodFamily U R z s) (hd : d ∈ nullSpace) (ρ t : ℝ) :
    Tendsto (fun a => replaceTail z d (s a) ρ t -
      (cutMean a (along z d ρ) + t • (z - cutMean a z))) (tuples U : Filter _) (𝓝 0) := by
  have he (a : CutIndex) : replaceTail z d (s a) ρ t -
      (cutMean a (along z d ρ) + t • (z - cutMean a z)) =
      (ρ-t) • ((s a : SeqB) - cutMean a z) + (1-ρ) • (d - cutMean a d) := by
    rw [replaceTail, along, map_add, cutMean_smul, cutMean_smul]
    module
  simp only [he]
  simpa only [smul_zero, zero_add] using
    ((cut_error hs).const_smul (ρ-t)).add ((null_error hU hd).const_smul (1-ρ))

theorem change_image (H : ExtensionData U C R M T F) {z d : SeqB}
    {s : CutIndex → C} (hs : GoodFamily U R z s) (hd : d ∈ nullSpace)
    {ρ t : ℝ} (hr : 0 < ρ) (ht0 : 0 ≤ t) (ht : t ≤ ρ)
    {x : coordHull C} (hx : (x : SeqB) = along z d ρ)
    {V : CutIndex → coordHull C} (hV : ∀ a, (V a : SeqB) = replaceTail z d (s a) ρ t) :
    Tendsto (fun a => coords (F (V a))) (tuples U : Filter _) (𝓝 (coords (F x))) := by
  apply composition_identity H x (div_nonneg ht0 hr.le) ((div_le_one hr).2 ht) V
  have he (a : CutIndex) : (V a : SeqB) -
      ((1-t/ρ) • cutMean a x + (t/ρ) • (x : SeqB)) =
      (ρ-t) • ((s a : SeqB) - cutMean a z) +
      ((1-t/ρ)*(1-ρ)) • (d - cutMean a d) := by
    rw [hV, hx, replaceTail, along, map_add, cutMean_smul, cutMean_smul]
    have heq := div_mul_cancel₀ t hr.ne'
    rw [smul_add (t/ρ), smul_smul (t/ρ) ρ, heq, smul_add (1-t/ρ),
      smul_smul (1-t/ρ) ρ, sub_mul, one_mul, heq]
    module
  simp only [he]
  have h := ((cut_error hs).const_smul (ρ-t)).add
    ((null_error H.free hd).const_smul ((1-t/ρ)*(1-ρ)))
  simpa only [smul_zero, zero_add, norm_zero] using h.norm

end FPPc0
end
