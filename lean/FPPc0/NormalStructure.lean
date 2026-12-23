import FPPc0.DiametralNet

/-! # Normal structure from the flat profile and a small convex displacement -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

variable {A : Set SeqB} {N L : Seminorm ℝ SeqB} {M D : ℝ}

theorem low_displacement {ι : Type} (U : Ultrafilter ι) (hf : FlatTest N L)
    (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖)
    (hm : 0 ≤ M) (hm' : M < 2) (hd : 0 < D)
    {f : ι → SeqB} {p : SeqB} (hc : Tendsto (fun i => coords (f i)) (U : Filter _) (𝓝 (coords p)))
    (hn : Tendsto (fun i => N (f i)) (U : Filter _) (𝓝 D))
    (hb : ∀ i, N (f i) ≤ D) (hp : L p ≤ D / 4) :
    Tendsto (fun i => ‖f i‖) (U : Filter _) (𝓝 D) := by
  obtain ⟨b, _, ht⟩ := ultra_norm U (f := f) (r := D) (Eventually.of_forall
    fun i => (hl _).trans (hb i))
  have he : D ≤ M*b := le_of_tendsto_of_tendsto hn (ht.const_mul M)
    (Eventually.of_forall fun i => hu _)
  have hb' : D/2 ≤ b := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h.le hm]
  have heq := tendsto_nhds_unique hn ((hf hc ht).2 (by linarith))
  rw [heq]
  exact ht

theorem normal_structure (hne : A.Nonempty) (hc : Convex ℝ A)
    (hk : IsCompact (coords '' A)) (hb : ∀ x ∈ A, ∀ y ∈ A, N (x - y) ≤ D)
    (hd : 0 < D) (hf : FlatTest N L)
    (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖)
    (hlow : ∀ p, ‖p‖ ≤ L p) (hi : ∀ p, L p ≤ 2 * ‖p‖) (hm : 0 ≤ M) (hm' : M < 2) :
    ∃ w ∈ A, ∃ r < D, ∀ y ∈ A, N (w - y) ≤ r := by
  classical
  by_contra! hall
  obtain ⟨f, h⟩ := diametral_net hne hc hb (fun v hv b hbd => by
    obtain ⟨x,hx,hb'⟩ := hall v hv b hbd
    exact ⟨x,hx, by rw [map_sub_rev]; exact hb'⟩)
  let U := Ultrafilter.of (atTop : Filter (Finset (A × ℝ)))
  have hU : (U : Filter (Finset (A × ℝ))) ≤ atTop :=
    Ultrafilter.of_le (atTop : Filter (Finset (A × ℝ)))
  have hh : (↑(U.map (fun i => coords (f i))) : Filter (ℕ → ℝ)) ≤ 𝓟 (coords '' A) := by
    apply le_principal_iff.mpr
    apply Ultrafilter.mem_map.mpr
    exact (show ∀ᶠ i in (U : Filter _), coords (f i) ∈ coords '' A from
      Eventually.of_forall (fun i => ⟨f i, (f i).property, rfl⟩))
  obtain ⟨_, ⟨w,hw,rfl⟩, ht⟩ := hk.ultrafilter_le_nhds _ hh
  have hcoord : Tendsto (fun i => coords (f i)) (U : Filter _) (𝓝 (coords w)) := ht
  have hsub (v : SeqB) : Tendsto (fun i => coords ((f i : SeqB) - v))
      (U : Filter _) (𝓝 (coords (w - v))) := by
    simpa only [map_sub] using hcoord.sub_const (coords v)
  have hub (y : SeqB) (hy : y ∈ A) : N (w - y) ≤ M * (D/2) := by
    let v := (7/8 : ℝ) • w + (1/8 : ℝ) • y
    have hv : v ∈ A := hc hw hy (by norm_num) (by norm_num) (by norm_num)
    have hp : L (w - v) ≤ D/4 := by
      have he : w - v = (1/8 : ℝ) • (w - y) := by unfold v; module
      rw [he, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/8)]
      linarith [hi (w - y), hl (w - y), hb w hw y hy]
    have hmixed := low_displacement U hf hl hu hm hm' hd (hsub v)
      ((h v hv).mono_left hU) (fun i => hb _ (f i).property v hv) hp
    have hlim : Tendsto (fun i => ‖(f i : SeqB) - y‖) (U : Filter _) (𝓝 D) := by
      have he := (hmixed.const_mul 8).sub_const (7 * D)
      rw [show 8 * D - 7 * D = D by ring] at he
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds ?_
        (fun i => (hl _).trans (hb _ (f i).property y hy))
      intro i
      have heq (x : SeqB) : x-v = (7/8 : ℝ) • (x-w) + (1/8 : ℝ) • (x-y) := by
        unfold v
        module
      have he' := norm_add_le ((7/8 : ℝ) • ((f i : SeqB) - w))
        ((1/8 : ℝ) • ((f i : SeqB) - y))
      rw [← heq, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7/8),
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)] at he'
      linarith [hl ((f i : SeqB) - w), hb _ (f i).property w hw]
    have hL := (hf (hsub y) hlim).1 ((h y hy).mono_left hU)
    exact (hu _).trans (mul_le_mul_of_nonneg_left ((hlow (w - y)).trans hL) hm)
  obtain ⟨y, hy, hgt⟩ := hall w hw (M * (D/2)) (by nlinarith)
  exact not_le.mpr hgt (hub y hy)

end FPPc0
end
