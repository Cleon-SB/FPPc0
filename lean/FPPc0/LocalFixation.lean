import FPPc0.SegmentScalar

/-! # Local fixation from two types of segments -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ} {C : Set SeqB} {R M : ℝ} {N L : Seminorm ℝ SeqB}
  {T : C → C} {F : coordHull C → coordHull C} {z : coordHull C}
  {g : ℕ → SeqB →ₗ[ℝ] ℝ} {d : ℕ → ℝ} {P : ℝ → SeqB → ℝ}

theorem near_step {p u : SeqB} (hu : u ∈ C) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1 / 512) (hb : t * ‖u - p‖ ≤ radius p / 256) :
    NearBase C p (towards p u t) := by
  refine ⟨⟨1 - t, by linarith, by linarith, u, hu, ?_⟩, ?_⟩
  · rw [towards_eq, along, sub_sub_cancel, add_comm]
  rw [norm_sub_rev, towards_norm p u ht, norm_sub_rev p]
  exact hb

theorem near_ray {p u : SeqB} (hu : u ∈ C) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1 / 512) (hb : t * ‖u - p‖ ≤ radius p / 256)
    (b : ℝ) (h : 0 ≤ b) (h' : b ≤ 1) :
    NearBase C p (towards p (towards p u t) b) := by
  have he : towards p (towards p u t) b = towards p u (b*t) := by
    rw [towards, towards, add_sub_cancel_left, smul_smul]
    rfl
  have hbt := mul_le_of_le_one_left ht h'
  rw [he]
  exact near_step hu (mul_nonneg h ht) (hbt.trans ht')
    ((mul_le_mul_of_nonneg_right hbt (norm_nonneg _)).trans hb)

theorem near_chord (hC : Convex ℝ C) {p u v : SeqB} (hu : u ∈ C) (hv : v ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 512)
    (hb : t * ‖u - p‖ ≤ radius p / 256) (hc : t * ‖v - p‖ ≤ radius p / 256)
    (b : ℝ) (h : 0 ≤ b) (h' : b ≤ 1) :
    NearBase C p (towards (towards p u t) (towards p v t) b) := by
  have he : towards (towards p u t) (towards p v t) b = towards p (towards u v b) t := by
    unfold towards
    module
  rw [he]
  have hk : towards u v b ∈ C := by
    rw [towards_eq]
    exact hC hv hu h (sub_nonneg.mpr h') (by ring)
  apply near_step hk ht ht'
  have hn := sub_nonneg.mpr h'
  have he' : towards u v b - p = b • (v-p) + (1-b) • (u-p) := by
    rw [towards_eq]; module
  rw [he']
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h, Real.norm_of_nonneg hn]
  linarith [mul_le_mul_of_nonneg_left hb hn, mul_le_mul_of_nonneg_left hc h]

theorem towards_mem {K : Set SeqB} (hK : Convex ℝ K) {p u : SeqB}
    (hp : p ∈ K) (hu : u ∈ K) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    towards p u t ∈ K := by
  rw [towards_eq]
  exact hK hu hp ht (sub_nonneg.mpr ht') (by ring)

theorem chord_bound (H : TailContext U C R M N L T F z)
    (h : InnerProfile L g d P) (D : RigidityTests g d P) (hp : PairTests g)
    {u v : SeqB} (hu : u ∈ C) (hv : v ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 512)
    (hb : t * ‖u - z‖ ≤ radius z / 256) (hc : t * ‖v - z‖ ≤ radius z / 256)
    {x : coordHull C} (hx : (x : SeqB) = towards (z : SeqB) u t)
    {μ : ℝ} (hμ : (F x : SeqB) - z = μ • ((x : SeqB) - z)) :
    (1 - μ*t) * radius z ≤ (1 - t) * N ((z : SeqB) - v) := by
  have ht1 : t ≤ 1 := by linarith
  let y : coordHull C := ⟨_, towards_mem H.convexK z.property (subset_coordHull C hv) ht ht1⟩
  obtain ⟨ν, _, hν⟩ := segment_scalar H h D hp y x (by
    rw [hx]
    exact near_chord H.convex hu hv ht ht' hb hc)
  let e : C := ⟨v,hv⟩
  let e' : coordHull C := ⟨v, subset_coordHull C hv⟩
  have he : (F e' : SeqB) = T e := H.restr e
  have hy : (y : SeqB) = towards (z : SeqB) v t := rfl
  have hdiff : (y : SeqB) - x = t • (v-u) := by
    rw [hy, hx, towards, towards]; module
  have hnull : (F y : SeqB) - F x ∈ nullSpace := by
    rw [hν, hdiff]
    exact nullSpace.smul_mem _ (nullSpace.smul_mem _ (nullSpace.sub_mem (H.null hv) (H.null hu)))
  let w := (F e' : SeqB) - ((F y : SeqB) - F x) - (μ*t) • u
  have hw : w ∈ nullSpace := nullSpace.sub_mem
    (nullSpace.sub_mem (he.symm ▸ H.null (T e).property) hnull) (nullSpace.smul_mem _ (H.null hu))
  have heq : (1 - μ*t) • (z : SeqB) - w = (F y : SeqB) - F e' := by
    have hf : (F x : SeqB) = μ • (t • (u - z)) + (z : SeqB) := by
      rw [hx, towards, add_sub_cancel_left] at hμ
      exact sub_eq_iff_eq_add.mp hμ
    unfold w
    rw [hf]
    module
  have hrad := radius_le (x := (1 - μ*t) • (z : SeqB)) hw
  rw [radius_smul, heq] at hrad
  have hne := H.ne y e'
  have hh : (y : SeqB) - e' = (1 - t) • ((z : SeqB) - v) := by
    change towards (z : SeqB) v t - v = _
    rw [towards]; module
  rw [hh, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)] at hne
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) H.pos.le).trans
    (hrad.trans ((H.low _).trans hne))

/-- Local fixation. The radial multiplier is compared with the images of
parallel endpoints. No common affine multiplier on the entire set is needed. -/
theorem fix_towards (H : TailContext U C R M N L T F z)
    (h : InnerProfile L g d P) (D : RigidityTests g d P) (hp : PairTests g)
    {u : SeqB} (hu : u ∈ C) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 512)
    (hb : t * ‖u - z‖ ≤ radius z / 256)
    {x : coordHull C} (hx : (x : SeqB) = towards (z : SeqB) u t) : F x = x := by
  obtain ⟨μ, hμ, he⟩ := segment_scalar H h D hp x z (by
    rw [hx]
    exact near_ray hu ht.le ht' hb)
  rw [H.fixed] at he
  have hr := H.pos
  have hd := (distance_limits H.extn.free H.good).2
  have hl := (distance_in_norm H.flat H.extn.free H.good).const_mul (1 - t)
  have hle : (1 - μ*t) * radius z ≤ (1 - t) * radius z := by
    apply ge_of_tendsto hl
    filter_upwards [hd.eventually_lt_const (show radius z < 2 * radius z by linarith)] with a ha
    have hc : t * ‖(H.s a : SeqB) - z‖ ≤ radius z / 256 := by
      rw [norm_sub_rev]
      exact (mul_le_mul ht' ha.le (norm_nonneg _) (by norm_num)).trans (by linarith)
    exact chord_bound H h D hp hu (H.s a).property ht.le ht' hb hc hx he
  have hm : μ = 1 := by
    have hl' := le_of_mul_le_mul_right hle hr
    have htμ : 1*t ≤ μ*t := by linarith
    exact le_antisymm (abs_le.mp hμ).2 (le_of_mul_le_mul_right htμ ht)
  rw [hm, one_smul] at he
  exact Subtype.ext (sub_left_inj.mp he)

end FPPc0
end
