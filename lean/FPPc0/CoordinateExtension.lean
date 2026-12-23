import FPPc0.NonexpansiveExtension
import FPPc0.TruncationAverages

/-!
# Coordinate closure and the application of Proposition 4.2

The compact set is obtained from the actual product closure. The approximation
hypotheses of the abstract result are discharged by Lemma 4.1.
-/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ}

/-- The preimage of the product closure in the space of bounded sequences. -/
def coordHull (C : Set SeqB) : Set SeqB := coords ⁻¹' closure (coords '' C)

/-- Taking the preimage does not lose any points of the closure of a bounded set. -/
theorem compact_coordHull {C : Set SeqB} {R : ℝ} (hb : ∀ y ∈ C, ‖y‖ ≤ R) :
    coords '' coordHull C = closure (coords '' C) ∧ IsCompact (coords '' coordHull C) := by
  let B : Set (ℕ → ℝ) := Set.univ.pi (fun _ => Set.Icc (-R) R)
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : closure (coords '' C) ⊆ B := by
    apply closure_minimal _ hc.isClosed
    rintro _ ⟨y, hy, rfl⟩ k _
    have h := (y.norm_coe_le_norm k).trans (hb y hy)
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp h
  have he : coords '' coordHull C = closure (coords '' C) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro v hv
      have h (k : ℕ) : ‖v k‖ ≤ R := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (hsub hv k (Set.mem_univ k))
      let z : SeqB := BoundedContinuousFunction.mkOfBound
        ⟨v, continuous_of_discreteTopology⟩ (R+R)
        (fun k j => (dist_le_norm_add_norm (v k) (v j)).trans (add_le_add (h k) (h j)))
      exact ⟨z, hv, rfl⟩
  exact ⟨he, he.symm ▸ hc.of_isClosed_subset isClosed_closure hsub⟩

/-- Inclusion in the coordinate closure, used to state the restriction of F. -/
theorem subset_coordHull (C : Set SeqB) : C ⊆ coordHull C :=
  fun x hx => subset_closure (show coords x ∈ coords '' C from ⟨x, hx, rfl⟩)

/-- Proposition 4.2 for bounded sets of null sequences. The two topologies
are kept separate: N controls distances, while coords is used for limits.
The closed sublevels are stated in the product of the real coordinate lines. -/
theorem extension_on_coordHull {C : Set SeqB} {R M : ℝ} {N : Seminorm ℝ SeqB}
    (hU : (U : Filter ℕ) ≤ atTop) (hC : Convex ℝ C)
    (hR : 0 ≤ R) (hb : ∀ y ∈ C, ‖y‖ ≤ R)
    (hnull : ∀ y ∈ C, Tendsto (fun k => y k) atTop (𝓝 0))
    (hclosed : ∀ r : ℝ, IsClosed (coords '' {z : SeqB | N z ≤ r}))
    (hlower : ∀ z, ‖z‖ ≤ N z) (hupper : ∀ z, N z ≤ M * ‖z‖)
    (hreg : ∀ z, ∀ r : ℝ, N z < r → ∀ᶠ m in atTop, N (truncation m z) < r)
    (T : C → C) (hT : ∀ x y : C, N ((T x : SeqB) - T y) ≤ N ((x : SeqB) - y)) :
    ∃ F : coordHull C → coordHull C,
      (∀ x y, N ((F x : SeqB) - F y) ≤ N ((x : SeqB) - (y : SeqB))) ∧
      (∀ x : C, (F ⟨x, subset_coordHull C x.property⟩ : SeqB) = T x) ∧
      (∀ (x : coordHull C) (s : ℕ × (ℕ → ℕ) → C),
        Tendsto (fun a => ‖(s a : SeqB) - cutMean a x‖) (tuples U : Filter _) (𝓝 0) →
        Tendsto (fun a => coords (T (s a))) (tuples U : Filter _) (𝓝 (coords (F x)))) := by
  have hk := (compact_coordHull hb).2
  have ex (x : coordHull C) : ∃ p : ℕ × (ℕ → ℕ) → C,
      Tendsto (fun a => ‖(p a : SeqB) - cutMean a x‖) (tuples U : Filter _) (𝓝 0) := by
    obtain ⟨f, _, hm, _, ht⟩ := approximation_lemma hU (x := (x : SeqB))
      x.property hC hR hb hnull
    exact ⟨fun a => ⟨_, hm a⟩, ht⟩
  choose p hp using ex
  have ha := averaged_norm_tendsto coords_injective hclosed truncation
    cutMean cutLength Prod.snd cutLength_pos (fun _ _ => rfl)
    (tuples_large hU) hreg (cutMean_coords hU)
  obtain ⟨F, _, hne, hrest, hsame⟩ :=
    extension_from_approximants (tuples U) coords_injective hclosed hlower hupper
      (subset_coordHull C) hk T hT cutMean ha (fun x => cutMean_null hU x
        (hnull x x.property)) p hp
  refine ⟨F, hne, hrest, ?_⟩
  intro x s hs
  let g := fun a => coords (T (s a))
  have hm : (↑((tuples U).map g) : Filter (ℕ → ℝ)) ≤ 𝓟 (coords '' coordHull C) := by
    apply le_principal_iff.mpr
    apply Ultrafilter.mem_map.mpr
    exact (show ∀ᶠ a in (tuples U : Filter _), g a ∈ coords '' coordHull C from
      Eventually.of_forall (fun a => ⟨T (s a), subset_coordHull C (T (s a)).property, rfl⟩))
  obtain ⟨_, ⟨w, _, rfl⟩, hw⟩ := hk.ultrafilter_le_nhds _ hm
  have hlim : Tendsto g (tuples U : Filter _) (𝓝 (coords w)) := hw
  rw [hsame x s w hs hlim]
  exact hlim

end FPPc0
end
