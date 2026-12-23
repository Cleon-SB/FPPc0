import FPPc0.IteratedUltrafilters

/-!
# Truncations and averages in the space of bounded real sequences

Coordinates start at zero, so the cut i retains k < i. The head error
is bounded by 1/(i+1), which is defined also for the unused zero cut.
-/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

/-- Bounded sequences with the usual supremum norm, as in Definitions. -/
abbrev SeqB := BoundedContinuousFunction ℕ ℝ

/-- Cutting at i preserves exactly the first i coordinates. -/
def truncation (i : ℕ) : SeqB →+ SeqB where
  toFun x := BoundedContinuousFunction.mkOfBound
    ⟨fun k => if k < i then x k else 0, continuous_of_discreteTopology⟩
    (‖x‖ + ‖x‖) (by
      intro k j
      refine (dist_le_norm_add_norm _ _).trans (add_le_add ?_ ?_)
      · change ‖if k < i then x k else (0 : ℝ)‖ ≤ ‖x‖
        split
        · exact x.norm_coe_le_norm _
        · simp
      · change ‖if j < i then x j else (0 : ℝ)‖ ≤ ‖x‖
        split
        · exact x.norm_coe_le_norm _
        · simp)
  map_zero' := by
    ext k
    change (if k < i then (0 : ℝ) else 0) = 0
    simp
  map_add' x y := by
    ext k
    change (if k < i then x k + y k else 0) =
      (if k < i then x k else 0) + (if k < i then y k else 0)
    split <;> simp

/-- The coordinate map uses the product topology on its target. -/
def coords : SeqB →+ (ℕ → ℝ) where
  toFun x := fun k => x k
  map_add' _ _ := rfl
  map_zero' := rfl

/-- Coordinates separate bounded sequences. -/
theorem coords_injective : Function.Injective coords := by
  intro x y h
  ext k
  exact congrFun h k

/-- Mean of a family of bounded sequences at the given cuts. -/
def meanAt (n : ℕ) (s : ℕ → ℕ) (f : ℕ → SeqB) : SeqB :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, f (s j)

/-- Evaluating the mean is the same as averaging the evaluations. -/
theorem meanAt_apply (n : ℕ) (s : ℕ → ℕ) (f : ℕ → SeqB) (k : ℕ) :
    meanAt n s f k = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (s j) k := by
  simp only [meanAt, smul_apply,
    sum_apply, smul_eq_mul]

/-- Each average of a family in C is still in C. -/
theorem meanAt_mem {C : Set SeqB} (hC : Convex ℝ C)
    {n : ℕ} (hn : 0 < n) (s : ℕ → ℕ) (f : ℕ → SeqB) (hf : ∀ i, f i ∈ C) :
    meanAt n s f ∈ C := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [meanAt, Finset.smul_sum]
  apply hC.sum_mem
  · exact fun _ _ => inv_nonneg.mpr hn'.le
  · simp [nsmul_eq_mul, hn'.ne']
  · exact fun _ _ => hf _

/-- Averages of the linear cuts as additive maps. -/
def cutMean (a : ℕ × (ℕ → ℕ)) : SeqB →+ SeqB where
  toFun x := meanAt (cutLength a) a.2 (fun i => truncation i x)
  map_zero' := by simp [meanAt]
  map_add' x y := by simp [meanAt, Finset.sum_add_distrib, smul_add]

variable {U : Ultrafilter ℕ}

/-- Any fixed coordinate is preserved once every cut exceeds it. -/
theorem cutMean_coords (hU : (U : Filter ℕ) ≤ atTop) (x : SeqB) :
    Tendsto (fun a => coords (cutMean a x)) (tuples U : Filter _) (𝓝 (coords x)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [tuples_large hU (k + 1)] with a ha
  change x k = meanAt (cutLength a) a.2 (fun i => truncation i x) k
  rw [meanAt_apply]
  have h : ∀ j ∈ Finset.range (cutLength a), truncation (a.2 j) x k = x k := by
    intro j hj
    exact ite_eq_left (show k < a.2 j from ha j (Finset.mem_range.mp hj))
  rw [Finset.sum_congr rfl h]
  have hp : (0 : ℝ) < cutLength a := Nat.cast_pos.mpr (cutLength_pos a)
  simp [nsmul_eq_mul, hp.ne']

/-- If at most one error per coordinate costs an extra R, the average
costs at most R/n plus the common small error. The exceptional index
may depend on the coordinate and need not be in the summation range. -/
theorem mean_error_bound {n : ℕ} (hn : 0 < n) (s : ℕ → ℕ) (f g : ℕ → SeqB)
    {R δ : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ δ)
    (h : ∀ k : ℕ, ∃ t : ℕ, ∀ j < n, ‖f (s j) k - g (s j) k‖ ≤
      (if j = t then R else 0) + δ) :
    ‖meanAt n s f - meanAt n s g‖ ≤ R / n + δ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (BoundedContinuousFunction.norm_le (add_nonneg (div_nonneg hR hn'.le) hd)).mpr
  intro k
  obtain ⟨t, ht⟩ := h k
  change ‖meanAt n s f k - meanAt n s g k‖ ≤ _
  rw [meanAt_apply, meanAt_apply, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)]
  have hsum : (∑ j ∈ Finset.range n, ‖f (s j) k - g (s j) k‖) ≤ R + n * δ := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, ((if j = t then R else 0) + δ) :=
        Finset.sum_le_sum fun j hj => ht j (Finset.mem_range.mp hj)
      _ ≤ R + n * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        split <;> simp [hR]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
    (inv_nonneg.mpr hn'.le)).trans
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul, inv_mul_eq_div]

/-- On c₀ the averages converge in supremum norm. -/
theorem cutMean_null (hU : (U : Filter ℕ) ≤ atTop) (x : SeqB)
    (hx : Tendsto (fun k => x k) atTop (𝓝 0)) :
    Tendsto (fun a => ‖x - cutMean a x‖) (tuples U : Filter _) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hx (ε/2) (half_pos he))
  filter_upwards [tuples_large hU b] with a ha
  have hn : (0 : ℝ) < cutLength a := Nat.cast_pos.mpr (cutLength_pos a)
  have hc : meanAt (cutLength a) a.2 (fun _ => x) = x := by
    simp [meanAt, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn.ne']
  have h := mean_error_bound (cutLength_pos a) a.2 (fun _ => x)
    (fun i => truncation i x) (le_refl (0 : ℝ)) (half_pos he).le (by
      intro k
      refine ⟨0, ?_⟩
      intro j hj
      change ‖x k - (if k < a.2 j then x k else 0)‖ ≤ _
      simp only [ite_self, zero_add]
      split
      · simpa using (half_pos he).le
      · rename_i hkj
        simpa [dist_zero_right] using (hb k ((ha j hj).trans (le_of_not_gt hkj))).le)
  rw [hc, zero_div, zero_add] at h
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  exact h.trans_lt (half_lt_self he)

/-- The head approximation uses the product closure, and the tail estimate
uses only that each chosen witness tends to zero. -/
theorem head_tail_choices {C : Set SeqB} {x : SeqB} (hx : coords x ∈ closure (coords '' C))
    (hnull : ∀ y ∈ C, Tendsto (fun k => y k) atTop (𝓝 0)) :
    ∃ (f : ℕ → SeqB) (m : ℕ → ℕ), (∀ i, f i ∈ C) ∧ (∀ i, i < m i) ∧
      (∀ i k, k < i → ‖f i k - x k‖ ≤ 1 / ((i : ℝ) + 1)) ∧
      (∀ i k, m i ≤ k → ‖f i k‖ ≤ 1 / ((i : ℝ) + 1)) := by
  have aux (i : ℕ) : ∃ y ∈ C, ∀ k < i, ‖y k - x k‖ ≤ 1 / ((i : ℝ) + 1) := by
    have he : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h : ∀ᶠ z in 𝓝 (coords x), ∀ k ∈ Finset.range i,
        ‖z k - x k‖ < 1 / ((i : ℝ) + 1) := by
      apply (eventually_all_finset _).mpr
      intro k _
      have ht := (continuous_apply k : Continuous (fun z : ℕ → ℝ => z k)).tendsto (coords x)
      change ∀ᶠ z in 𝓝 (coords x), ‖z k - coords x k‖ < 1 / ((i : ℝ) + 1)
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp ht _ he
    obtain ⟨_, ⟨y, hy, rfl⟩, ht⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually h).exists
    exact ⟨y, hy, fun k hk => (ht k (Finset.mem_range.mpr hk)).le⟩
  choose f hf head using aux
  have tail (i : ℕ) : ∃ m : ℕ, i < m ∧ ∀ k ≥ m, ‖f i k‖ ≤ 1 / ((i : ℝ) + 1) := by
    have he : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (hnull _ (hf i)) _ he)
    refine ⟨max (i+1) b, Nat.lt_of_succ_le (le_max_left _ _), fun k hk => ?_⟩
    simpa only [dist_zero_right] using (hb k (le_trans (le_max_right _ _) hk)).le
  choose m hm ht using tail
  exact ⟨f, m, hf, hm, head, ht⟩

/-- At each coordinate at most one of the half-open intervals [s j,m (s j))
contains that coordinate. This is the source of the single R in the sum. -/
theorem unique_exception {n : ℕ} (s m : ℕ → ℕ)
    (hsep : ∀ j k : ℕ, j < k → k < n → m (s j) < s k) (k : ℕ) :
    ∃ t : ℕ, ∀ j < n, s j ≤ k → k < m (s j) → j = t := by
  by_cases h : ∃ t < n, s t ≤ k ∧ k < m (s t)
  · obtain ⟨t, ht, htk, hkt⟩ := h
    refine ⟨t, ?_⟩
    intro j hj hjk hkj
    rcases lt_trichotomy j t with h | h | h
    · exact False.elim ((not_lt_of_ge htk) (hkj.trans (hsep j t h ht)))
    · exact h
    · exact False.elim ((not_lt_of_ge hjk) (hkt.trans (hsep t j h hj)))
  · exact ⟨n, fun j hj hjk hkj => False.elim (h ⟨j, hj, hjk, hkj⟩)⟩

/-- The fixed length and variable length conclusions of Lemma 4.1.
The witnesses f are chosen once for x and are used at every length. -/
theorem approximation_lemma {C : Set SeqB} {x : SeqB} {R : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hx : coords x ∈ closure (coords '' C))
    (hC : Convex ℝ C) (hR : 0 ≤ R) (hb : ∀ y ∈ C, ‖y‖ ≤ R)
    (hnull : ∀ y ∈ C, Tendsto (fun k => y k) atTop (𝓝 0)) :
    ∃ f : ℕ → SeqB, (∀ i, f i ∈ C) ∧
      (∀ a, meanAt (cutLength a) a.2 f ∈ C) ∧
      (∀ n : ℕ, 0 < n → ∃ L : ℝ, L ≤ R / n ∧
        Tendsto (fun s => ‖meanAt n s f - meanAt n s (fun i => truncation i x)‖)
          (cuts U n : Filter _) (𝓝 L)) ∧
      Tendsto (fun a => ‖meanAt (cutLength a) a.2 f - cutMean a x‖)
        (tuples U : Filter _) (𝓝 0) := by
  obtain ⟨f, m, hf, _, head, tail⟩ := head_tail_choices hx hnull
  let err := fun (n : ℕ) (s : ℕ → ℕ) =>
    ‖meanAt n s f - meanAt n s (fun i => truncation i x)‖
  have est (n : ℕ) (hn : 0 < n) (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ s in (cuts U n : Filter _), err n s ≤ R / n + δ := by
    obtain ⟨b, hsmall⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hd)
    filter_upwards [cuts_large hU n b, cuts_separated hU n m] with s hs hsep
    apply mean_error_bound hn s f (fun i => truncation i x) hR hd.le
    intro k
    obtain ⟨t, ht⟩ := unique_exception s m hsep k
    refine ⟨t, ?_⟩
    intro j hj
    have small := (hsmall (s j) (hs j hj)).le
    have d : δ ≤ (if j = t then R else 0) + δ :=
      le_add_of_nonneg_left (by split <;> simp [hR])
    change ‖f (s j) k - (if k < s j then x k else 0)‖ ≤ _
    split
    · rename_i hki
      exact (head _ _ hki).trans (small.trans d)
    · rename_i hki
      rw [sub_zero]
      by_cases hkm : k < m (s j)
      · simp only [ht j hj (le_of_not_gt hki) hkm, ↓reduceIte]
        exact ((f (s t)).norm_coe_le_norm k).trans
          ((hb _ (hf _)).trans (le_add_of_nonneg_right hd.le))
      · exact (tail _ _ (le_of_not_gt hkm)).trans (small.trans d)
  refine ⟨f, hf, fun a => meanAt_mem hC (cutLength_pos a) _ _ hf, ?_, ?_⟩
  · intro n hn
    have hi : (↑((cuts U n).map (err n)) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (R / n + 1)) := by
      apply le_principal_iff.mpr
      apply Ultrafilter.mem_map.mpr
      exact (est n hn 1 one_pos).mono fun s h => ⟨norm_nonneg _, h⟩
    obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds _ hi
    have ht : Tendsto (err n) (cuts U n : Filter _) (𝓝 L) := hL
    refine ⟨L, ?_, ht⟩
    by_contra! hlt
    have h := le_of_tendsto ht (est n hn ((L - R / n) / 2) (by linarith))
    linarith
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    have ht : Tendsto (fun n : ℕ => R / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [tuples_iff]
    filter_upwards [(eventually_ge_atTop 1).filter_mono hU,
      (ht.eventually_lt_const (half_pos he)).filter_mono hU] with n hn hsmall
    filter_upwards [est n hn (ε/2) (half_pos he)] with s hs
    change dist (err (max 1 n) s) 0 < ε
    rw [max_eq_right hn, dist_zero_right, Real.norm_of_nonneg (show 0 ≤ err n s from norm_nonneg _)]
    exact hs.trans_lt (by linarith)

end FPPc0
end
