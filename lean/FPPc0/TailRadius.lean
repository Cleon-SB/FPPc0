import FPPc0.Composition
import FPPc0.SegmentDescent

/-! # Null sequences and the radius of a tail -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0

def nullSpace : Submodule ℝ SeqB where
  carrier := {x | Tendsto (fun k => x k) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun k => x k) atTop (𝓝 0) at hx
    change Tendsto (fun k => y k) atTop (𝓝 0) at hy
    change Tendsto (fun k => x k + y k) atTop (𝓝 0)
    simpa only [add_zero] using hx.add hy
  smul_mem' := by
    intro c x hx
    change Tendsto (fun k => x k) atTop (𝓝 0) at hx
    change Tendsto (fun k => c * x k) atTop (𝓝 0)
    simpa only [mul_zero] using hx.const_mul c

def radius (x : SeqB) := infDist x (nullSpace : Set SeqB)

theorem radius_le {x d : SeqB} (hd : d ∈ nullSpace) : radius x ≤ ‖x-d‖ := by
  rw [← dist_eq_norm]
  exact infDist_le_dist_of_mem hd

theorem radius_nonneg (x : SeqB) : 0 ≤ radius x := infDist_nonneg

theorem radius_eventually {x : SeqB} {r : ℝ} (hr : radius x < r) :
    ∀ᶠ k in atTop, ‖x k‖ < r := by
  have hh : ¬r ≤ infDist x (nullSpace : Set SeqB) := not_le.mpr hr
  rw [le_infDist (show (nullSpace : Set SeqB).Nonempty from ⟨0, nullSpace.zero_mem⟩)] at hh
  push Not at hh
  obtain ⟨d, hd, hs⟩ := hh
  rw [dist_eq_norm] at hs
  have h : Tendsto (fun k => d k) atTop (𝓝 0) := hd
  filter_upwards [h.norm.eventually_lt_const (by simpa using sub_pos.mpr hs :
    ‖(0 : ℝ)‖ < r - ‖x-d‖)] with k hk
  have hl : ‖x k - d k‖ ≤ ‖x-d‖ := (x-d).norm_coe_le_norm k
  have hb := norm_add_le (x k - d k) (d k)
  rw [sub_add_cancel] at hb
  exact hb.trans_lt (by linarith)

theorem radius_zero_iff (x : SeqB) : radius x = 0 ↔ x ∈ nullSpace := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    simpa only [dist_zero_right] using radius_eventually (show radius x < ε by rwa [h])
  · intro hx
    exact le_antisymm (by simpa using radius_le (x := x) hx) (radius_nonneg x)

theorem nullSpace_closed : IsClosed (nullSpace : Set SeqB) := by
  have he : (nullSpace : Set SeqB) = {x | radius x = 0} :=
    Set.ext fun x => (radius_zero_iff x).symm
  rw [he]
  exact isClosed_eq (continuous_infDist_pt _) continuous_const

theorem radius_smul (c : ℝ) (x : SeqB) : radius (c • x) = |c| * radius x := by
  have hb (t : ℝ) (z : SeqB) : |t| * radius z ≤ radius (t • z) := by
    by_cases h : t = 0
    · simpa [h] using radius_nonneg (0 : SeqB)
    apply (le_infDist (show (nullSpace : Set SeqB).Nonempty from ⟨0, nullSpace.zero_mem⟩)).2
    intro u hu
    have he : t • z - u = t • (z - t⁻¹ • u) := by rw [smul_sub, smul_inv_smul₀ h]
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (radius_le (nullSpace.smul_mem _ hu)) (abs_nonneg _)
  refine le_antisymm ?_ (hb c x)
  by_cases h : c = 0
  · simpa [h] using (radius_zero_iff 0).mpr nullSpace.zero_mem |>.le
  have he := hb c⁻¹ (c • x)
  rw [inv_smul_smul₀ h, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr h)] at he
  exact he

end FPPc0
end
