import FPPc0.CompactFixedPoint
import FPPc0.ReturnToDomain

/-! # Fixed points for all closed bounded convex domains of null sequences -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

theorem null_domain_fpp {η : ℝ} (hη : 0 < η)
    {C : Set SeqB} (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C)
    (hn : C ⊆ nullSpace) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ y ∈ C, ‖y‖ ≤ R)
    (T : C → C) (hT : ∀ x y : C, (outerW hη).norm ((T x : SeqB) - T y) ≤
      (outerW hη).norm ((x : SeqB) - y)) : ∃ x, T x = x := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨hm,hm',_⟩ := factor_bounds hη
  have reg (x : SeqB) (s : ℝ) (hs : (outerW hη).norm x < s) :
      ∀ᶠ m in atTop, (outerW hη).norm (truncation m x) < s :=
    ((outerW hη).trunc_limit x).eventually_lt_const hs
  obtain ⟨F, hF, hres, data⟩ := build_extension_data hU hc hR hb (fun _ h => hn h)
    (outerW hη).sublevels (outerW hη).lower (outer_upper hη) hm reg hT
  have hex := compact_fixed_subtype F (hne.mono (subset_coordHull C)) (convex_hull_coords hc)
    (compact_coordHull hb).2 (fun x hx => coordHull_bound hb ⟨x,hx⟩)
    (outerW hη).sublevels hF (outer_flat hη) (outerW hη).lower (outer_upper hη)
    innerW.lower inner_upper hm hm'
  exact return_to_domain data hc hn hne hcl hR (outerW hη).lower (outer_upper hη)
    innerW.lower inner_upper (outer_flat hη) hF hres inner_profile rigidity_tests tests_pairs hex

end FPPc0
end
