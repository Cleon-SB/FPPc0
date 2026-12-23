import FPPc0.QuantileBound

/-! # Descent from a fixed point along a segment -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def towards (d z : Y) (t : ℝ) := d + t • (z-d)

theorem towards_eq (d z : Y) (t : ℝ) :
    towards d z t = t • z + (1-t) • d := by
  rw [towards, smul_sub, sub_smul, one_smul]
  abel

theorem towards_norm (d z : Y) {t : ℝ} (ht : 0 ≤ t) :
    ‖d - towards d z t‖ = t * ‖d-z‖ := by
  rw [norm_sub_rev, towards, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht,
    norm_sub_rev z]

theorem towards_lower (E : Submodule ℝ Y) {d : Y} (hd : d ∈ E)
    (z : Y) {t : ℝ} (ht : 0 < t) :
    t * infDist z (E : Set Y) ≤ infDist (towards d z t) (E : Set Y) := by
  apply (le_infDist (show (E : Set Y).Nonempty from ⟨d, hd⟩)).2
  intro u hu
  let v := d + t⁻¹ • (u-d)
  have hv : v ∈ E := E.add_mem hd (E.smul_mem _ (E.sub_mem hu hd))
  have he : towards d z t - u = t • (z-v) := by
    unfold towards v
    rw [smul_sub, smul_sub, smul_add, smul_inv_smul₀ ht.ne']
    abel
  rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (by
    rw [← dist_eq_norm]
    exact infDist_le_dist_of_mem hv) ht.le

/-- Proposition 5.1. D is the set of fixed points, closed relative to K.
The proof needs a lower bound for the distance, not its exact scaling. -/
theorem segment_descent (E : Submodule ℝ Y) (hE : IsClosed (E : Set Y))
    {K D : Set Y} (hK : Convex ℝ K) (hD : closure D ∩ K ⊆ D)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (he : ε < 1)
    (hstep : ∀ z ∈ D ∩ K, z ∉ E → ∀ d ∈ K ∩ (E : Set Y),
      ∀ t : ℝ, 0 < t → t ≤ ε → t * ‖d-z‖ ≤ α * infDist z (E : Set Y) →
        (1-t) • z + t • d ∈ D)
    {z : Y} (hz : z ∈ D ∩ K) (hzE : z ∉ E) :
    K ∩ (E : Set Y) ⊆ D := by
  intro d hd
  have hn : (E : Set Y).Nonempty := ⟨d, hd.2⟩
  have hr : 0 < infDist z (E : Set Y) :=
    (infDist_pos_iff_notMem_closure hn).1 (by rw [hE.closure_eq]; exact hzE)
  have hdz : d ≠ z := fun eq => hzE (eq ▸ hd.2)
  have hnorm : 0 < ‖d-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdz)
  let t := min ε (α * infDist z (E : Set Y) / ‖d-z‖)
  have ht : 0 < t := lt_min hε (div_pos (mul_pos hα hr) hnorm)
  have hte : t ≤ ε := min_le_left _ _
  have ht' : t * ‖d-z‖ ≤ α * infDist z (E : Set Y) :=
    (le_div_iff₀ hnorm).mp (min_le_right _ _)
  let r := 1-t
  have hr0 : 0 < r := sub_pos.mpr (hte.trans_lt he)
  have hr1 : r < 1 := sub_lt_self _ ht
  let u := fun n : ℕ => towards d z (r^n)
  have hmem (n : ℕ) : u n ∈ D ∩ K := by
    induction n with
    | zero => simpa [u, towards] using hz
    | succ n ih =>
      have hrn := pow_pos hr0 n
      have hb : r^n * infDist z (E : Set Y) ≤ infDist (u n) (E : Set Y) :=
        towards_lower E hd.2 z hrn
      have hout : u n ∉ E := by
        have h := (infDist_pos_iff_notMem_closure hn).2 ((mul_pos hrn hr).trans_le hb)
        rw [hE.closure_eq] at h
        exact h
      have hh : t * ‖d-u n‖ ≤ α * infDist (u n) (E : Set Y) := by
        unfold u
        rw [towards_norm d z hrn.le]
        calc
          _ = r^n * (t * ‖d-z‖) := by ring
          _ ≤ r^n * (α * infDist z (E : Set Y)) := mul_le_mul_of_nonneg_left ht' hrn.le
          _ = α * (r^n * infDist z (E : Set Y)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hb hα.le
      have hu : u (n+1) = (1-t) • u n + t • d := by
        change towards d z (r^(n+1)) = r • towards d z (r^n) + t • d
        rw [pow_succ', towards, towards, smul_add, ← mul_smul]
        have heq : r • d + t • d = d := by
          rw [← add_smul, show r + t = 1 by unfold r; ring, one_smul]
        conv_lhs => lhs; rw [← heq]
        abel
      rw [hu]
      exact ⟨hstep _ ih hout d hd t ht hte hh, hK ih.2 hd.1 hr0.le ht.le (by ring)⟩
  have hu : Tendsto u atTop (𝓝 d) := by
    simpa [u, towards] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).smul_const (z-d) |>.const_add d
  exact hD ⟨isClosed_closure.mem_of_tendsto hu
    (Eventually.of_forall fun n => subset_closure (hmem n).1), hd.1⟩

end FPPc0
end
