import FPPc0.LocalFixation

/-! # Reduction of the global problem to fixed points on coordinate hulls -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ} {C : Set SeqB} {R M : ℝ} {N L : Seminorm ℝ SeqB}
  {T : C → C} {F : coordHull C → coordHull C}
  {g : ℕ → SeqB →ₗ[ℝ] ℝ} {d : ℕ → ℝ} {P : ℝ → SeqB → ℝ}

def fixedSet {K : Set SeqB} (G : K → K) : Set SeqB :=
  {x | ∃ hx : x ∈ K, G ⟨x, hx⟩ = ⟨x, hx⟩}

theorem fixed_closed {K : Set SeqB} (G : K → K)
    (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖) (hM : 0 ≤ M)
    (hne : ∀ x y, N ((G x : SeqB) - G y) ≤ N ((x : SeqB) - (y : SeqB))) :
    closure (fixedSet G) ∩ K ⊆ fixedSet G := by
  rintro p ⟨hp, hK⟩
  let x : K := ⟨p,hK⟩
  refine ⟨hK, Subtype.ext ?_⟩
  change (G x : SeqB) = p
  by_contra h
  have hd := dist_pos.mpr h
  have hm : 0 < M + 1 := by linarith
  obtain ⟨u, ⟨hKu, he⟩, hb⟩ := Metric.mem_closure_iff.mp hp _ (div_pos hd hm)
  let y : K := ⟨u,hKu⟩
  have he' : G y = y := he
  have hh := (hl _).trans ((hne x y).trans (hu _))
  rw [he', ← dist_eq_norm, ← dist_eq_norm] at hh
  change dist (G x : SeqB) u ≤ M * dist p u at hh
  have hd' := (lt_div_iff₀ hm).mp hb
  linarith [dist_triangle (G x : SeqB) u p, dist_comm p u]

/-- A fixed point in the coordinate closure supplies a genuine fixed point
of the original mapping, including when the first point lies outside c₀. -/
theorem return_to_domain
    (H : ExtensionData U C R M T F) (hC : Convex ℝ C) (hn : C ⊆ nullSpace)
    (hneC : C.Nonempty) (hcl : IsClosed C) (hR : 0 ≤ R)
    (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖)
    (hi : ∀ p, ‖p‖ ≤ L p) (hu' : ∀ p, L p ≤ 2 * ‖p‖)
    (hf : FlatTest N L)
    (hne : ∀ x y, N ((F x : SeqB) - F y) ≤ N ((x : SeqB) - (y : SeqB)))
    (hres : ∀ x : C, (F ⟨x, subset_coordHull C x.property⟩ : SeqB) = T x)
    (h : InnerProfile L g d P) (D : RigidityTests g d P) (hp : PairTests g)
    (hfix : ∃ z, F z = z) : ∃ u, T u = u := by
  have bring (u : SeqB) (hcu : u ∈ C) (hfu : u ∈ fixedSet F) : ∃ a, T a = a := by
    obtain ⟨hu, he⟩ := hfu
    let a : C := ⟨u, hcu⟩
    refine ⟨a, Subtype.ext ?_⟩
    rw [← hres a]
    exact congrArg Subtype.val he
  have hinter := intersection_null H.free hC hR H.bound hn hcl
  obtain ⟨z, hz⟩ := hfix
  by_cases hh : (z : SeqB) ∈ nullSpace
  · exact bring z (hinter.le ⟨z.property, hh⟩) ⟨z.property, hz⟩
  have hs : coordHull C ∩ (nullSpace : Set SeqB) ⊆ fixedSet F := by
    refine segment_descent nullSpace nullSpace_closed (convex_hull_coords hC)
      (fixed_closed F hl hu H.nonneg hne) (by norm_num : (0:ℝ) < 1/256)
      (by norm_num : (0:ℝ) < 1/512) (by norm_num) ?_ (z := (z : SeqB))
      ⟨⟨z.property, hz⟩, z.property⟩ hh
    rintro p ⟨⟨hK, hfp⟩, _⟩ hout u hcu t ht ht' hb
    rw [hinter] at hcu
    let v : coordHull C := ⟨p,hK⟩
    obtain ⟨ct⟩ := build_tail_context H hC hn hl hi hu' hf hne hres
      (z := v) hfp hout
    have hmem := towards_mem ct.convexK hK (subset_coordHull C hcu) ht.le
      (show t ≤ 1 by linarith)
    have hstep : t * ‖u-p‖ ≤ radius p / 256 := by
      unfold radius
      linarith
    have he := fix_towards ct h D hp hcu ht ht' hstep (x := ⟨_, hmem⟩) rfl
    have eq : (1-t) • p + t • u = towards p u t := by rw [towards_eq, add_comm]
    rw [eq]
    exact ⟨hmem, he⟩
  rw [hinter] at hs
  obtain ⟨u,hu⟩ := hneC
  exact bring u hu (hs hu)

end FPPc0
end
