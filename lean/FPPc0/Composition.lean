import FPPc0.QuantileBound

/-! # Comparing two successive averages with a single average -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

theorem cutMean_le (b : CutIndex) (x : SeqB) : ‖cutMean b x‖ ≤ ‖x‖ := by
  have hn : (0 : ℝ) < cutLength b := by exact_mod_cast cutLength_pos b
  change ‖(cutLength b : ℝ)⁻¹ • ∑ j ∈ Finset.range (cutLength b), truncation (b.2 j) x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (inv_mul_le_iff₀ hn).2
  refine (norm_sum_le _ _).trans ?_
  have hb (j : ℕ) : ‖truncation (b.2 j) x‖ ≤ ‖x‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
    intro k
    change ‖if k < b.2 j then x k else (0 : ℝ)‖ ≤ _
    split
    · exact x.norm_coe_le_norm _
    · simp
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range (cutLength b)) (fun j _ => hb j)

theorem cutMean_smul (b : CutIndex) (w : ℝ) (x : SeqB) :
    cutMean b (w • x) = w • cutMean b x := by
  ext k
  change meanAt (cutLength b) b.2 (fun i => truncation i (w • x)) k =
    w * meanAt (cutLength b) b.2 (fun i => truncation i x) k
  rw [meanAt_apply, meanAt_apply, mul_left_comm w, Finset.mul_sum (a := w)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change (if k < b.2 i then w * x k else 0) = w * (if k < b.2 i then x k else 0)
  split <;> simp

theorem cutMean_absorb {a b : CutIndex} (h : OrderedPair (a, b)) (x : SeqB) :
    cutMean b (cutMean a x) = cutMean a x := by
  obtain ⟨ha, hb, _, _, hab⟩ := h
  have hla : cutLength a = a.1 := max_eq_right ha
  have hlb : cutLength b = b.1 := max_eq_right hb
  have he (j : ℕ) (hj : j < cutLength b) :
      truncation (b.2 j) (cutMean a x) = cutMean a x := by
    ext k
    change (if k < b.2 j then cutMean a x k else 0) = _
    split
    · rfl
    next hk =>
      change (0 : ℝ) = meanAt (cutLength a) a.2 (fun i => truncation i x) k
      rw [meanAt_apply, Finset.sum_eq_zero, mul_zero]
      intro i hi
      have ht := hab i (hla ▸ Finset.mem_range.mp hi) j (hlb ▸ hj)
      change (if k < a.2 i then x k else 0) = 0
      exact ite_eq_right (not_lt.mpr (ht.le.trans (le_of_not_gt hk)))
  have hn : (cutLength b : ℝ) ≠ 0 := (Nat.cast_pos.mpr (cutLength_pos b) : (0 : ℝ) < _).ne'
  change (cutLength b : ℝ)⁻¹ • ∑ j ∈ Finset.range (cutLength b),
    truncation (b.2 j) (cutMean a x) = _
  rw [Finset.sum_congr rfl (fun j hj => he j (Finset.mem_range.mp hj)),
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]

def mixed (a : CutIndex) (w : ℝ) (x : SeqB) : SeqB :=
  w • cutMean a x + (1-w) • x

theorem four_errors {q : ℕ} (hq : 0 < q) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    {a b : CutIndex} (h : OrderedPair (a, b)) (x v u t : SeqB) :
    ‖u - t‖ ≤ ‖u - cutMean b v‖ + ‖v - mixed a w x‖ +
      ‖x‖ / q + ‖t - sampledMean q w (a, b) x‖ := by
  have h₁ := cutMean_le b (v - mixed a w x)
  rw [map_sub] at h₁
  have h₂ := sampled_bound hq hw hw' h x
  have he : cutMean b (mixed a w x) = w • cutMean a x + (1-w) • cutMean b x := by
    rw [mixed, map_add, cutMean_smul, cutMean_smul, cutMean_absorb h]
  rw [← he] at h₂
  let y := sampledMean q w (a, b) x
  rw [norm_sub_rev t]
  have tri (r s t : SeqB) : ‖r-t‖ ≤ ‖r-s‖ + ‖s-t‖ := by
    simpa only [dist_eq_norm] using dist_triangle r s t
  exact (tri _ y _).trans (add_le_add_left
    ((tri _ (cutMean b (mixed a w x)) _).trans (add_le_add
      ((tri _ (cutMean b v) _).trans (add_le_add le_rfl h₁)) h₂)) _)

end FPPc0
end

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ} {R M : ℝ} {C : Set SeqB}

def GoodFamily (U : Ultrafilter ℕ) (R : ℝ) (x : SeqB) (s : CutIndex → C) : Prop :=
  Tendsto (fun a => ‖(s a : SeqB) - cutMean a x‖) (tuples U : Filter _) (𝓝 0) ∧
  ∀ q : ℕ, 0 < q → ∃ L : ℝ, L ≤ R / q ∧
    Tendsto (fun t => ‖(s (q, t) : SeqB) - cutMean (q, t) x‖) (cuts U q : Filter _) (𝓝 L)

theorem good_family (hU : (U : Filter ℕ) ≤ atTop) (hC : Convex ℝ C)
    (hR : 0 ≤ R) (hb : ∀ y ∈ C, ‖y‖ ≤ R)
    (hn : ∀ y ∈ C, Tendsto (fun k => y k) atTop (𝓝 0)) (x : coordHull C) :
    ∃ s : CutIndex → C, GoodFamily U R x s := by
  obtain ⟨f, _, hm, herr, ht⟩ := approximation_lemma hU (x := (x : SeqB))
    x.property hC hR hb hn
  refine ⟨fun a => ⟨_, hm a⟩, ht, ?_⟩
  intro q hq
  obtain ⟨L, hl, h⟩ := herr q hq
  refine ⟨L, hl, ?_⟩
  change Tendsto (fun t => ‖meanAt (max 1 q) t f -
    meanAt (max 1 q) t (fun i => truncation i (x : SeqB))‖) _ _
  rw [max_eq_right hq]
  exact h

theorem hull_limit (hb : ∀ y ∈ C, ‖y‖ ≤ R) {ι : Type*} (V : Ultrafilter ι)
    (f : ι → coordHull C) :
    ∃ y : coordHull C, Tendsto (fun i => coords (f i)) (V : Filter _) (𝓝 (coords y)) := by
  have hm : (↑(V.map (fun i => coords (f i))) : Filter (ℕ → ℝ)) ≤ 𝓟 (coords '' coordHull C) := by
    apply le_principal_iff.mpr
    apply Ultrafilter.mem_map.mpr
    exact (show ∀ᶠ i in (V : Filter _), coords (f i) ∈ coords '' coordHull C from
      Eventually.of_forall (fun i => ⟨f i, (f i).property, rfl⟩))
  obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := (compact_coordHull hb).2.ultrafilter_le_nhds _ hm
  exact ⟨⟨w,hw⟩, h⟩


/-- Nested convergence with a real target. -/
theorem double_limit {g : CutIndex → ℝ} {f : CutIndex → CutIndex → ℝ} {y : ℝ}
    (hout : Tendsto g (tuples U : Filter _) (𝓝 y))
    (hin : ∀ a, Tendsto (f a) (tuples U : Filter _) (𝓝 (g a))) :
    Tendsto (fun z : CutIndex × CutIndex => f z.1 z.2) (doubleCuts U : Filter _) (𝓝 y) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    rw [doubleCuts_iff]
    filter_upwards [hout.eventually_const_lt hr] with a ha
    exact (hin a).eventually_const_lt ha
  · intro r hr
    rw [doubleCuts_iff]
    filter_upwards [hout.eventually_lt_const hr] with a ha
    exact (hin a).eventually_lt_const ha

/-- All data of the extension used in the composition argument. -/
structure ExtensionData (U : Ultrafilter ℕ) (C : Set SeqB) (R M : ℝ)
    (T : C → C) (F : coordHull C → coordHull C) : Prop where
  free : (U : Filter ℕ) ≤ atTop
  bound : ∀ y ∈ C, ‖y‖ ≤ R
  nonneg : 0 ≤ M
  lip : ∀ u v : C, ‖(T u : SeqB) - T v‖ ≤ M * ‖(u : SeqB) - v‖
  approx : ∀ x : coordHull C, ∃ s : CutIndex → C, GoodFamily U R x s
  extension : ∀ (x : coordHull C) (s : CutIndex → C),
    Tendsto (fun a => ‖(s a : SeqB) - cutMean a x‖) (tuples U : Filter _) (𝓝 0) →
    Tendsto (fun a => coords (T (s a))) (tuples U : Filter _) (𝓝 (coords (F x)))

variable {T : C → C} {F : coordHull C → coordHull C}

/-- The hypotheses needed for the composition law follow from the same
data as the construction of the extension. -/
theorem build_extension_data {N : Seminorm ℝ SeqB}
    (hU : (U : Filter ℕ) ≤ atTop) (hC : Convex ℝ C)
    (hR : 0 ≤ R) (hb : ∀ y ∈ C, ‖y‖ ≤ R)
    (hnull : ∀ y ∈ C, Tendsto (fun k => y k) atTop (𝓝 0))
    (hclosed : ∀ r : ℝ, IsClosed (coords '' {z : SeqB | N z ≤ r}))
    (hlower : ∀ z, ‖z‖ ≤ N z) (hupper : ∀ z, N z ≤ M * ‖z‖)
    (hM : 0 ≤ M)
    (hreg : ∀ z, ∀ r : ℝ, N z < r → ∀ᶠ m in atTop, N (truncation m z) < r)
    (hT : ∀ x y : C, N ((T x : SeqB) - T y) ≤ N ((x : SeqB) - y)) :
    ∃ G : coordHull C → coordHull C,
      (∀ x y, N ((G x : SeqB) - G y) ≤ N ((x : SeqB) - (y : SeqB))) ∧
      (∀ x : C, (G ⟨x, subset_coordHull C x.property⟩ : SeqB) = T x) ∧
      ExtensionData U C R M T G := by
  obtain ⟨G, hne, hres, he⟩ := extension_on_coordHull hU hC hR hb hnull hclosed
    hlower hupper hreg T hT
  exact ⟨G, hne, hres, hU, hb, hM,
    fun x y => (hlower _).trans ((hT x y).trans (hupper _)),
    good_family hU hC hR hb hnull, he⟩

set_option maxHeartbeats 420000 in
-- The comparison combines limits over three filters and two subtypes of bounded functions.
theorem comparison_limit (H : ExtensionData U C R M T F)
    {x : coordHull C} {s : CutIndex → C} (hs : GoodFamily U R x s)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) {V : CutIndex → coordHull C}
    (hV : Tendsto (fun a => ‖(V a : SeqB) - mixed a w x‖) (tuples U : Filter _) (𝓝 0))
    {y : coordHull C}
    (hy : Tendsto (fun a => coords (F (V a))) (tuples U : Filter _) (𝓝 (coords y)))
    {q : ℕ} (hq : 0 < q) {v : coordHull C}
    (hv : Tendsto (fun t => coords (T (s (q, t)))) (cuts U q : Filter _) (𝓝 (coords v))) :
    ‖(y : SeqB) - v‖ ≤ M * (‖(x : SeqB)‖ / q + R / q) := by
  choose p hp using fun a => H.approx (V a)
  have hR : 0 ≤ R := (norm_nonneg _).trans (H.bound _ (s (q, id)).property)
  have he : Tendsto (fun z : CutIndex × CutIndex =>
      ‖(p z.1 z.2 : SeqB) - cutMean z.2 (V z.1)‖) (doubleCuts U : Filter _) (𝓝 0) :=
    double_limit (U := U) (f := fun a b => ‖(p a b : SeqB) - cutMean b (V a)‖)
      (g := fun _ => 0) tendsto_const_nhds (fun a => (hp a).1)
  have hd : Tendsto (fun z : CutIndex × CutIndex =>
      ‖(V z.1 : SeqB) - mixed z.1 w x‖) (doubleCuts U : Filter _) (𝓝 0) :=
    double_limit (U := U) (f := fun a _ => ‖(V a : SeqB) - mixed a w x‖) hV
      (fun _ => tendsto_const_nhds)
  obtain ⟨L, hL, hl⟩ := hs.2 q hq
  have hlaw := marked_law H.free hq hw hw'
  have he' := hl.comp hlaw
  have hr := ((he.add hd).add_const (‖(x : SeqB)‖ / q)).add he'
  have hM := H.nonneg
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro k
  have ht : Tendsto (fun z : CutIndex × CutIndex => coords (T (p z.1 z.2)) k)
      (doubleCuts U : Filter _) (𝓝 (coords y k)) :=
    double_limit (U := U) (f := fun a b => coords (T (p a b)) k)
      (g := fun a => coords (F (V a)) k) (tendsto_pi_nhds.mp hy k)
      (fun a => tendsto_pi_nhds.mp (H.extension _ _ (hp a).1) k)
  have ht' := (tendsto_pi_nhds.mp hv k).comp hlaw
  change ‖coords y k - coords v k‖ ≤ _
  refine le_trans (b := M * (0 + 0 + ‖(x : SeqB)‖ / q + L)) ?_ ?_
  · refine le_of_tendsto_of_tendsto (ht.sub ht').norm (hr.const_mul M) ?_
    unfold Filter.EventuallyLE
    filter_upwards [ordered_pair H.free] with z hz
    let u := p z.1 z.2
    let t := s (q, marked q w z)
    have hb := ((T u : SeqB) - T t).norm_coe_le_norm k
    have hsm : cutMean (q, marked q w z) x = sampledMean q w z x := by
      change meanAt (max 1 q) (marked q w z) (fun i => truncation i x) = _
      rw [max_eq_right hq]
      rfl
    have hh := four_errors hq hw hw' (a := z.1) (b := z.2) hz x (V z.1) u t
    rw [← hsm] at hh
    exact hb.trans ((H.lip u t).trans (mul_le_mul_of_nonneg_left hh H.nonneg))
  · apply mul_le_mul_of_nonneg_left _ H.nonneg
    simp only [zero_add]
    exact add_le_add_right hL (‖(x : SeqB)‖ / q)


theorem fixed_length_limit (H : ExtensionData U C R M T F)
    (s : CutIndex → C) (q : ℕ) :
    ∃ v : coordHull C, Tendsto (fun t => coords (T (s (q, t))))
      (cuts U q : Filter _) (𝓝 (coords v)) :=
  hull_limit H.bound (cuts U q)
    (fun t => ⟨T (s (q, t)), subset_coordHull C (T (s (q, t))).property⟩)

/-- The constant family V = x corresponds to w = 0. -/
theorem constant_comparison (H : ExtensionData U C R M T F)
    {x : coordHull C} {s : CutIndex → C} (hs : GoodFamily U R x s)
    {q : ℕ} (hq : 0 < q) {v : coordHull C}
    (hv : Tendsto (fun t => coords (T (s (q, t)))) (cuts U q : Filter _) (𝓝 (coords v))) :
    ‖(F x : SeqB) - v‖ ≤ M * (‖(x : SeqB)‖ / q + R / q) := by
  apply comparison_limit H hs (w := 0) le_rfl zero_le_one (V := fun _ => x)
    _ tendsto_const_nhds hq hv
  simp [mixed]

theorem coordHull_bound (hb : ∀ y ∈ C, ‖y‖ ≤ R) (x : coordHull C) :
    ‖(x : SeqB)‖ ≤ R := by
  have h (k : ℕ) : ‖(x : SeqB) k‖ ≤ R := by
    have hc : IsClosed {z : ℕ → ℝ | ‖z k‖ ≤ R} :=
      isClosed_le (continuous_apply k).norm continuous_const
    exact (closure_minimal (s := coords '' C) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (y.norm_coe_le_norm k).trans (hb y hy)) hc) x.property
  exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (h 0))).2 h

/-- Corollary 4.4, with a rate independent of the point. -/
theorem uniform_estimate (H : ExtensionData U C R M T F)
    {x : coordHull C} {s : CutIndex → C} (hs : GoodFamily U R x s)
    {q : ℕ} (hq : 0 < q) {v : coordHull C}
    (hv : Tendsto (fun t => coords (T (s (q, t)))) (cuts U q : Filter _) (𝓝 (coords v))) :
    ‖(v : SeqB) - F x‖ ≤ 2 * M * R / q := by
  rw [norm_sub_rev]
  refine (constant_comparison H hs hq hv).trans ?_
  have h := div_le_div_of_nonneg_right (coordHull_bound H.bound x)
    (show (0 : ℝ) ≤ q by positivity)
  calc
    _ ≤ M * (R / q + R / q) := mul_le_mul_of_nonneg_left (add_le_add_left h _) H.nonneg
    _ = _ := by ring

/-- Lemma 4.3. Here c is the weight of the unchanged tail. -/
theorem composition_identity (H : ExtensionData U C R M T F) (x : coordHull C)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (V : CutIndex → coordHull C)
    (hV : Tendsto (fun a => ‖(V a : SeqB) - ((1 - c) • cutMean a x + c • (x : SeqB))‖)
      (tuples U : Filter _) (𝓝 0)) :
    Tendsto (fun a => coords (F (V a))) (tuples U : Filter _) (𝓝 (coords (F x))) := by
  obtain ⟨y, hy⟩ := hull_limit H.bound (tuples U) (fun a => F (V a))
  obtain ⟨s, hs⟩ := H.approx x
  have hm : Tendsto (fun a => ‖(V a : SeqB) - mixed a (1-c) x‖)
      (tuples U : Filter _) (𝓝 0) := by simpa only [mixed, sub_sub_cancel] using hV
  have he : ∀ᶠ q : ℕ in atTop, ‖(y : SeqB) - F x‖ ≤ 4 * M * R / q := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    obtain ⟨v, hv⟩ := fixed_length_limit H s q
    have h₁ := comparison_limit H hs (sub_nonneg.mpr hc') (sub_le_self 1 hc)
      hm hy hq hv
    have h₂ := uniform_estimate H hs hq hv
    have h₃ := div_le_div_of_nonneg_right (coordHull_bound H.bound x)
      (show (0 : ℝ) ≤ q by positivity)
    have tri := dist_triangle (y : SeqB) (v : SeqB) (F x : SeqB)
    simp only [dist_eq_norm] at tri
    refine tri.trans ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left h₃ _) H.nonneg)) h₂).trans ?_)
    exact le_of_eq (by ring)
  have hz : Tendsto (fun q : ℕ => 4 * M * R / q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have heq : (y : SeqB) = F x := sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hz he))
  rw [← heq]
  exact hy

end FPPc0
end
