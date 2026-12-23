import FPPc0.MainTheorem

/-!
# Normal structure of renormed ℓ∞ and c₀ (Proposition 3.1)

This is a separate verification of the sequential argument. It imports the
norms of the fixed point project and its finite constraint lemma. It does
not invoke the earlier normal structure theorem for compact sets.

Coordinates and sequence indices start at 0. The error at index n is
1 / (n+1). The finite constraints are combined by successive midpoints.
The final declaration uses the actual suprema in the definition of normal
structure on both spaces.
-/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

/-- A test detecting a nonzero coordinate recurs at arbitrarily small weights.
Its linear contribution then exceeds the quadratic loss in the base term. -/
theorem inner_strict {x : SeqB} (hx : x ≠ 0) : ‖x‖ < innerW.norm x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    ext i
    exact h i
  obtain ⟨j, c, hc, hj⟩ := tests_pairs i i 0
  have hpos : 0 < |tests j x| := by
    rw [hj, Rat.cast_zero, zero_mul, sub_zero]
    exact abs_pos.mpr (mul_ne_zero hc.ne' hi)
  have ht : Tendsto (fun k => gapWeight k * ‖x‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using gap_tends.mul_const ‖x‖
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually_lt_const hpos)
  obtain ⟨k, hk, he⟩ := tests_repeat j n
  refine lt_of_lt_of_le ?_ (innerW.term_le ‖x‖ x k)
  change ‖x‖ < (1 - (gapWeight k)^2) * ‖x‖ + gapWeight k * |tests k x|
  rw [he]
  linarith only [mul_lt_mul_of_pos_left (hn k hk) (gap_pos k)]

/-- The next point satisfies the distance tests for all ordered pairs of earlier points. -/
theorem choose_diametral_sequence {A : Set SeqB} {N : Seminorm ℝ SeqB} {D : ℝ}
    (hne : A.Nonempty) (hc : Convex ℝ A)
    (hb : ∀ x ∈ A, ∀ y ∈ A, N (x - y) ≤ D)
    (hall : ∀ v ∈ A, ∀ b < D, ∃ x ∈ A, b < N (x - v)) :
    ∃ x : ℕ → SeqB, (∀ n, x n ∈ A) ∧ ∀ n j k : ℕ, j < n → k < n →
      D - 1 / ((n : ℝ) + 1) < N (x n - ((7/8 : ℝ) • x j + (1/8 : ℝ) • x k)) := by
  classical
  let test (n : ℕ) (u : ∀ j : ℕ, j < n → A) (p : Fin n × Fin n) : A × ℝ :=
    (⟨(7/8 : ℝ) • (u p.1 p.1.isLt : SeqB) + (1/8 : ℝ) • (u p.2 p.2.isLt : SeqB),
      hc (u p.1 p.1.isLt).property (u p.2 p.2.isLt).property
        (by norm_num) (by norm_num) (by norm_num)⟩, D - 1 / ((n : ℝ) + 1))
  have step (n : ℕ) (u : ∀ j : ℕ, j < n → A) : ∃ z : A, ∀ p : Fin n × Fin n,
      (test n u p).2 < N ((z : SeqB) - ((test n u p).1 : SeqB)) := by
    obtain ⟨v, hv, b, hb', ht⟩ :=
      finite_deficit hne hc hb (Finset.univ.image (test n u))
    obtain ⟨z, hz, hz'⟩ := hall v hv b hb'
    refine ⟨⟨z, hz⟩, fun p ↦ ht z hz hz' _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)) ?_⟩
    exact sub_lt_self D (by positivity : 0 < 1 / ((n : ℝ) + 1))
  choose pick hpick using step
  let x : ℕ → A := fun n ↦ Nat.strongRecOn n pick
  refine ⟨fun n ↦ x n, fun n ↦ (x n).property, ?_⟩
  intro n j k hj hk
  have hx : x n = pick n (fun i _ ↦ x i) := Nat.strongRecOn_eq pick n
  have h := hpick n (fun i _ ↦ x i) (⟨j, hj⟩, ⟨k, hk⟩)
  rw [← hx] at h
  exact h

/-- Every bounded sequence in ℓ∞ has a coordinatewise convergent subsequence
whose limit still belongs to ℓ∞. -/
theorem coords_subseq {x : ℕ → SeqB} {R : ℝ} (hb : ∀ n, ‖x n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (w : SeqB), StrictMono φ ∧
      Tendsto (fun n => coords (x (φ n))) atTop (𝓝 (coords w)) := by
  have hR : ∀ y ∈ Set.range x, ‖y‖ ≤ R := by
    rintro _ ⟨n, rfl⟩
    exact hb n
  have hx (n : ℕ) : coords (x n) ∈ coords '' coordHull (Set.range x) :=
    ⟨x n, subset_coordHull _ (Set.mem_range_self n), rfl⟩
  obtain ⟨_, ⟨w, _, rfl⟩, φ, hφ, ht⟩ := (compact_coordHull hR).2.tendsto_subseq hx
  exact ⟨φ, w, hφ, ht⟩

/-- Every subsequence of the sup norms has a further subsequence converging
to the same value D, by compactness of [0,D] and the flat profile. -/
theorem seq_low_displacement {N L : Seminorm ℝ SeqB} {M D : ℝ}
    (hf : FlatTest N L) (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖)
    (hm : 0 ≤ M) (hm' : M < 2) (hd : 0 < D)
    {f : ℕ → SeqB} {p : SeqB}
    (hc : Tendsto (fun i => coords (f i)) atTop (𝓝 (coords p)))
    (hn : Tendsto (fun i => N (f i)) atTop (𝓝 D))
    (hb : ∀ i, N (f i) ≤ D) (hp : L p ≤ D / 4) :
    Tendsto (fun i => ‖f i‖) atTop (𝓝 D) := by
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have hbound (n : ℕ) : ‖f (φ n)‖ ∈ Set.Icc 0 D :=
    ⟨norm_nonneg _, (hl _).trans (hb _)⟩
  obtain ⟨b, _, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq hbound
  have hsub := hφ.comp hψ.tendsto_atTop
  have he : D ≤ M * b := le_of_tendsto_of_tendsto (hn.comp hsub) (ht.const_mul M)
    (Eventually.of_forall fun i => hu (f (φ (ψ i))))
  have hb' : D / 2 ≤ b := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h.le hm]
  have hflat := hf (f := fun i => f (φ (ψ i))) (hc.comp hsub) ht
  have heq : D = b := tendsto_nhds_unique (hn.comp hsub) (hflat.2 (by linarith))
  exact ⟨ψ, heq.symm ▸ ht⟩

/-- For the sequence chosen in Step 1, every fixed term gives a test
    of the diameter after taking a coordinatewise convergent subsequence.
    We write u (n+1) for the later term and u n for its predecessor. -/
theorem seq_pair_estimates {A : Set SeqB} {N L : Seminorm ℝ SeqB} {M D : ℝ}
    (hc : Convex ℝ A) (hb : ∀ x ∈ A, ∀ y ∈ A, N (x - y) ≤ D)
    (hd : 0 < D) (hf : FlatTest N L)
    (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖)
    (hi : ∀ p, L p ≤ 2 * ‖p‖) (hm : 0 ≤ M) (hm' : M < 2)
    {x : ℕ → SeqB} (hx : ∀ n, x n ∈ A)
    (htest : ∀ n j k : ℕ, j < n → k < n →
      D - 1 / ((n : ℝ) + 1) < N (x n - ((7/8 : ℝ) • x j + (1/8 : ℝ) • x k)))
    {φ : ℕ → ℕ} {w : SeqB} (hφ : StrictMono φ)
    (hw : Tendsto (fun n => coords (x (φ n))) atTop (𝓝 (coords w))) (k : ℕ) :
    Tendsto (fun n => ‖x (φ (n+1)) - x (φ k)‖) atTop (𝓝 D) ∧
      L (w - x (φ k)) ≤ D / 2 := by
  let u := fun n => x (φ n)
  let y := u k
  let v := fun n => (7/8 : ℝ) • u n + (1/8 : ℝ) • y
  let f := fun n => u (n+1) - v n
  have hmem (n : ℕ) : u n ∈ A := hx _
  have hy : y ∈ A := hmem k
  have hv (n : ℕ) : v n ∈ A := hc (hmem n) hy (by norm_num) (by norm_num) (by norm_num)
  have hfd (n : ℕ) : N (f n) ≤ D := hb _ (hmem (n+1)) _ (hv n)
  have hdist (n : ℕ) (z : SeqB) (hz : z ∈ A) : ‖u n - z‖ ≤ D :=
    (hl _).trans (hb _ (hmem n) z hz)
  -- Step 2. Both earlier indices precede φ (n+1) once k ≤ n.
  have hdec : Tendsto (fun n => 1 / ((φ (n+1) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have hN : Tendsto (fun n => N (f n)) atTop (𝓝 D) := by
    have ht := (tendsto_const_nhds (x := D)).sub hdec
    rw [sub_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
      (Eventually.of_forall hfd)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (htest _ _ _ (hφ (Nat.lt_succ_self n)) (hφ (Nat.lt_succ_of_le hn))).le
  have hshift : Tendsto (fun n => coords (u (n+1))) atTop (𝓝 (coords w)) :=
    hw.comp (tendsto_add_atTop_nat 1)
  have hcoord : Tendsto (fun n => coords (f n)) atTop
      (𝓝 (coords ((1/8 : ℝ) • (w - y)))) := by
    apply tendsto_pi_nhds.2
    intro i
    have ha : Tendsto (fun n => u n i) atTop (𝓝 (w i)) := tendsto_pi_nhds.mp hw i
    have ha' : Tendsto (fun n => u (n+1) i) atTop (𝓝 (w i)) := tendsto_pi_nhds.mp hshift i
    have ht := ha'.sub ((ha.const_mul (7/8 : ℝ)).add_const ((1/8 : ℝ) * y i))
    rw [show w i - (7/8 * w i + 1/8 * y i) = 1/8 * (w i - y i) by ring] at ht
    exact ht
  -- Step 3. No membership of the coordinatewise limit in A is used.
  have hcY : Tendsto (fun n => coords (u (n+1) - y)) atTop (𝓝 (coords (w - y))) := by
    simpa only [map_sub] using hshift.sub_const (coords y)
  have hwy : ‖w - y‖ ≤ D := by
    apply (BoundedContinuousFunction.norm_le hd.le).2
    intro i
    apply le_of_tendsto (tendsto_pi_nhds.mp hcY i).norm
    exact Eventually.of_forall fun n =>
      ((u (n+1) - y).norm_coe_le_norm i).trans (hdist _ y hy)
  have hp : L ((1/8 : ℝ) • (w-y)) ≤ D/4 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/8)]
    linarith [hi (w-y)]
  have hmix := seq_low_displacement hf hl hu hm hm' hd hcoord hN hfd hp
  -- Step 4. Squeeze the distances to the fixed term y and use the profile again.
  have hlim : Tendsto (fun n => ‖u (n+1) - y‖) atTop (𝓝 D) := by
    have ht := (hmix.const_mul 8).sub_const (7 * D)
    rw [show 8 * D - 7 * D = D by ring] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_
      (fun n => hdist _ y hy)
    intro n
    have he : f n = (7/8 : ℝ) • (u (n+1) - u n) + (1/8 : ℝ) • (u (n+1) - y) := by
      unfold f v
      module
    have h := norm_add_le ((7/8 : ℝ) • (u (n+1) - u n)) ((1/8 : ℝ) • (u (n+1) - y))
    rw [← he, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7/8),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)] at h
    linarith [hdist (n+1) _ (hmem n)]
  have hlimN : Tendsto (fun n => N (u (n+1) - y)) atTop (𝓝 D) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
      (fun _ => hl _) (fun n => hb _ (hmem (n+1)) _ hy)
  exact ⟨hlim, (hf hcY hlim).1 hlimN⟩

/-- Sequential normal structure criterion. D is any positive upper bound for
    the distances, so one may in particular use the diameter. -/
theorem sequential_normal_criterion {A : Set SeqB} {N L : Seminorm ℝ SeqB} {M D : ℝ}
    (hne : A.Nonempty) (hc : Convex ℝ A) (hb : ∀ x ∈ A, ∀ y ∈ A, N (x - y) ≤ D)
    (hd : 0 < D) (hf : FlatTest N L)
    (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖)
    (hs : ∀ p : SeqB, p ≠ 0 → ‖p‖ < L p) (hi : ∀ p, L p ≤ 2 * ‖p‖)
    (hm : 0 ≤ M) (hm' : M < 2) :
    ∃ v ∈ A, ∃ r < D, ∀ y ∈ A, N (v - y) ≤ r := by
  classical
  by_contra! hall
  obtain ⟨x,hx,htest⟩ := choose_diametral_sequence hne hc hb (fun v hv b hbd => by
    obtain ⟨z,hz,hz'⟩ := hall v hv b hbd
    exact ⟨z,hz, by rw [map_sub_rev]; exact hz'⟩)
  have hbounded (n : ℕ) : ‖x n‖ ≤ D + ‖x 0‖ := by
    calc
      ‖x n‖ = ‖x n - x 0 + x 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖x n - x 0‖ + ‖x 0‖ := norm_add_le _ _
      _ ≤ D + ‖x 0‖ := add_le_add ((hl _).trans (hb _ (hx n) _ (hx 0))) le_rfl
  obtain ⟨φ,w,hφ,hw⟩ := coords_subseq hbounded
  have pair := seq_pair_estimates hc hb hd hf hl hu hi hm hm' hx htest hφ hw
  -- Step 5. Fix a single k = 0 for the strict gap. No uniform strict gap is assumed.
  have small (k : ℕ) : ‖w - x (φ k)‖ < D / 2 := by
    by_cases he : w - x (φ k) = 0
    · rw [he, norm_zero]
      exact half_pos hd
    exact (hs _ he).trans_le (pair k).2
  have bad : D ≤ D / 2 + ‖w - x (φ 0)‖ := by
    apply le_of_tendsto (pair 0).1
    refine Eventually.of_forall fun n => ?_
    have h := (small (n+1)).le
    rw [norm_sub_rev] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans (add_le_add h le_rfl)
  linarith [small 0]

/-- Proposition 3.1 for the renormed ℓ∞. The only assumptions on A are
    nonemptiness, convexity and a positive upper bound for pairwise distances. -/
theorem normal_structure_linf {η : ℝ} (hη : 0 < η) {A : Set SeqB} {D : ℝ}
    (hne : A.Nonempty) (hc : Convex ℝ A)
    (hb : ∀ x ∈ A, ∀ y ∈ A, (outerW hη).norm (x - y) ≤ D) (hd : 0 < D) :
    ∃ v ∈ A, ∃ r < D, ∀ y ∈ A, (outerW hη).norm (v - y) ≤ r :=
  sequential_normal_criterion hne hc hb hd (outer_flat hη) (outerW hη).lower
    (outer_upper hη) (fun _ hx => inner_strict hx) inner_upper
    (factor_bounds hη).1 (factor_bounds hη).2.1

/-- The c₀ conclusion uses the restriction of the very same norm.
The image of a convex set under the inclusion need not be closed. -/
theorem normal_structure_c0 {η : ℝ} (hη : 0 < η) {C : Set CZero} {D : ℝ}
    (hne : C.Nonempty) (hc : Convex ℝ C)
    (hb : ∀ x ∈ C, ∀ y ∈ C, renorm hη (x - y) ≤ D) (hd : 0 < D) :
    ∃ v ∈ C, ∃ r < D, ∀ y ∈ C, renorm hη (v - y) ≤ r := by
  have hbc : ∀ x ∈ inclusion '' C, ∀ y ∈ inclusion '' C, (outerW hη).norm (x - y) ≤ D := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← map_sub]
    exact hb x hx y hy
  obtain ⟨_,⟨v,hv,rfl⟩,r,hr,hy⟩ :=
    normal_structure_linf hη (hne.image inclusion) (hc.linear_image inclusion) hbc hd
  refine ⟨v,hv,r,hr,fun y h => ?_⟩
  change (outerW hη).norm (inclusion (v - y)) ≤ r
  rw [map_sub]
  exact hy _ ⟨y,h,rfl⟩

/- The next definitions express the usual diameter and the radius about a
   point as suprema. We test boundedness using the original norm, which is
   equivalent to the norm appearing in each of the two conclusions. -/
section Diameter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nsDiameter (N : Seminorm ℝ E) (A : Set E) : ℝ :=
  sSup {t : ℝ | ∃ x ∈ A, ∃ y ∈ A, N (x-y) = t}

def HasNormalStructure (N : Seminorm ℝ E) : Prop :=
  ∀ A : Set E, A.Nonempty → Bornology.IsBounded A → Convex ℝ A →
    0 < nsDiameter N A →
      ∃ v ∈ A, sSup {t : ℝ | ∃ y ∈ A, N (v-y) = t} < nsDiameter N A

theorem normal_structure_of_bound {N : Seminorm ℝ E} {M : ℝ}
    (hm : 0 ≤ M) (hu : ∀ x, N x ≤ M * ‖x‖)
    (h : ∀ (A : Set E) (D : ℝ), A.Nonempty → Convex ℝ A →
      (∀ x ∈ A, ∀ y ∈ A, N (x-y) ≤ D) → 0 < D →
      ∃ v ∈ A, ∃ r < D, ∀ y ∈ A, N (v-y) ≤ r) : HasNormalStructure N := by
  intro A hne hb hc hd
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbdd : BddAbove {t : ℝ | ∃ x ∈ A, ∃ y ∈ A, N (x-y) = t} := by
    refine ⟨M * (R+R), ?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (hu _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hR x hx) (hR y hy))) hm)
  have hdiam (x : E) (hx : x ∈ A) (y : E) (hy : y ∈ A) : N (x-y) ≤ nsDiameter N A :=
    le_csSup hbdd ⟨x,hx,y,hy,rfl⟩
  obtain ⟨v,hv,r,hr,hr'⟩ := h A _ hne hc hdiam hd
  refine ⟨v,hv,lt_of_le_of_lt (csSup_le ⟨_,v,hv,rfl⟩ ?_) hr⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hr' y hy

end Diameter

/-- Proposition 3.1, for every η > 0. Both spaces use the same weights.
No closedness, separability or coordinatewise compactness of A is assumed. -/
theorem proposition_3_1 {η : ℝ} (hη : 0 < η) :
    HasNormalStructure (outerW hη).norm ∧ HasNormalStructure (renorm hη) := by
  constructor
  · exact normal_structure_of_bound (factor_bounds hη).1 (outer_upper hη)
      (fun _ _ => normal_structure_linf hη)
  exact normal_structure_of_bound (by positivity : 0 ≤ 1 + η) (fun x => (renorm_bounds hη x).2)
    (fun _ _ => normal_structure_c0 hη)

end FPPc0
end

#print FPPc0.HasNormalStructure
#print FPPc0.nsDiameter
#check FPPc0.proposition_3_1
#print axioms FPPc0.inner_strict
#print axioms FPPc0.choose_diametral_sequence
#print axioms FPPc0.coords_subseq
#print axioms FPPc0.seq_low_displacement
#print axioms FPPc0.seq_pair_estimates
#print axioms FPPc0.sequential_normal_criterion
#print axioms FPPc0.normal_structure_linf
#print axioms FPPc0.normal_structure_c0
#print axioms FPPc0.proposition_3_1
