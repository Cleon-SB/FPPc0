import FPPc0.SecondComparison

/-! # Obtaining all moving-coordinate data from the extension -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ} {C : Set SeqB} {R M : ℝ} {N L : Seminorm ℝ SeqB}
  {T : C → C} {F : coordHull C → coordHull C} {z : coordHull C}

theorem convex_hull_coords (hC : Convex ℝ C) : Convex ℝ (coordHull C) := by
  let q : SeqB →ₗ[ℝ] (ℕ → ℝ) :=
    { coords with map_smul' := by intro r x; rfl }
  exact (hC.linear_image q).closure.linear_preimage q

theorem build_tail_context (he : ExtensionData U C R M T F)
    (hC : Convex ℝ C) (hn : C ⊆ nullSpace)
    (hl : ∀ p, ‖p‖ ≤ N p) (hi : ∀ p, ‖p‖ ≤ L p) (hu : ∀ p, L p ≤ 2 * ‖p‖)
    (hf : FlatTest N L)
    (hne : ∀ x y, N ((F x : SeqB) - F y) ≤ N ((x : SeqB) - (y : SeqB)))
    (hres : ∀ x : C, (F ⟨x, subset_coordHull C x.property⟩ : SeqB) = T x)
    (hz : F z = z) (hout : (z : SeqB) ∉ nullSpace) :
    Nonempty (TailContext U C R M N L T F z) := by
  obtain ⟨s, hs⟩ := he.approx z
  obtain ⟨j, _, hj, hv⟩ := moving_choice he.free z
    (fun a => (T (s a) : SeqB)) (fun a => hn (T (s a)).property)
  have hr := (radius_nonneg (z : SeqB)).lt_of_ne
    (Ne.symm (mt (radius_zero_iff _).mp hout))
  exact ⟨⟨he, hC, convex_hull_coords hC, hn, hl, hi, hu, hf, hne, hres, hz,
    hr, s, hs, j, hj, hv⟩⟩

end FPPc0
end
