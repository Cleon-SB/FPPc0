import FPPc0.MinimalDomain
import FPPc0.NormalStructure

/-! # A fixed point on a coordinatewise compact convex domain -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

variable {N L : Seminorm ℝ SeqB} {A K : Set SeqB} {G : SeqB → SeqB} {M R : ℝ}

theorem invariant_centers (hmin : Minimal (Stable K G) A)
    (hcl : ∀ r : ℝ, IsClosed (coords '' {z : SeqB | N z ≤ r}))
    (hne : ∀ x ∈ K, ∀ y ∈ K, N (G x - G y) ≤ N (x - y))
    {r : ℝ} (hn : (centers A N A r).Nonempty) :
    A ⊆ centers A N A r := by
  obtain ⟨hs, he, hc, hk, hg⟩ := hmin.1
  have sub (S : Set SeqB) : centers A N S r ⊆ A := fun _ h => h.1
  apply hmin.2 _ (sub A)
  refine ⟨(sub A).trans hs, hn, centers_convex hc _ _, centers_compact hk hcl _ _, ?_⟩
  intro x hx
  have hall (u : SeqB) (hu : u ∈ A) : G u ∈ centers A N {G x} r := by
    refine ⟨hg hu, ?_⟩
    rintro y rfl'
    have heq : y = G x := rfl'
    rw [heq, map_sub_rev]
    exact (hne _ (hs hx.1) _ (hs hu)).trans (hx.2 _ hu)
  obtain ⟨v,hv⟩ := he
  have hsub : A ⊆ centers A N {G x} r := by
    apply hmin.2 _ (sub _)
    exact ⟨(sub _).trans hs, ⟨_, hall v hv⟩, centers_convex hc _ _,
      centers_compact hk hcl _ _, fun _ h => hall _ h.1⟩
  refine ⟨hg hx.1, fun y hy => ?_⟩
  rw [map_sub_rev]
  exact (hsub hy).2 _ rfl

theorem compact_fixed (hK : Stable K G K) (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (hcl : ∀ r : ℝ, IsClosed (coords '' {z : SeqB | N z ≤ r}))
    (hne : ∀ x ∈ K, ∀ y ∈ K, N (G x - G y) ≤ N (x - y))
    (hf : FlatTest N L) (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖)
    (hlow : ∀ p, ‖p‖ ≤ L p) (hi : ∀ p, L p ≤ 2 * ‖p‖)
    (hm : 0 ≤ M) (hm' : M < 2) : ∃ x ∈ K, G x = x := by
  obtain ⟨A, hmin⟩ := minimal_domain hK
  obtain ⟨hs, he, hc, hk, hg⟩ := hmin.1
  let S := {r : ℝ | ∃ x ∈ A, ∃ y ∈ A, N (x - y) = r}
  let D := sSup S
  have hbd : BddAbove S := by
    refine ⟨M * (R+R), ?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (hu _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hR x (hs hx)) (hR y (hs hy)))) hm)
  have hb (x : SeqB) (hx : x ∈ A) (y : SeqB) (hy : y ∈ A) : N (x - y) ≤ D :=
    le_csSup hbd ⟨x,hx,y,hy,rfl⟩
  obtain ⟨v,hv⟩ := he
  by_cases hd : 0 < D
  · obtain ⟨w,hw,r,hr,hr'⟩ := normal_structure ⟨v,hv⟩ hc hk hb hd hf hl hu hlow hi hm hm'
    have hh := invariant_centers hmin hcl hne (r := r) ⟨w,hw,hr'⟩
    apply False.elim
    apply not_le.mpr hr
    apply csSup_le (show S.Nonempty from ⟨_,v,hv,v,hv,rfl⟩)
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (hh hx).2 y hy
  exact ⟨v, hs hv, sub_eq_zero.mp (norm_le_zero_iff.mp
    ((hl _).trans ((hb _ (hg hv) v hv).trans (le_of_not_gt hd))))⟩

theorem compact_fixed_subtype (F : K → K) (hK : K.Nonempty)
    (hconv : Convex ℝ K) (hk : IsCompact (coords '' K)) (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (hcl : ∀ r : ℝ, IsClosed (coords '' {z : SeqB | N z ≤ r}))
    (hne : ∀ x y, N ((F x : SeqB) - F y) ≤ N ((x : SeqB) - (y : SeqB)))
    (hf : FlatTest N L) (hl : ∀ p, ‖p‖ ≤ N p) (hu : ∀ p, N p ≤ M * ‖p‖)
    (hlow : ∀ p, ‖p‖ ≤ L p) (hi : ∀ p, L p ≤ 2 * ‖p‖)
    (hm : 0 ≤ M) (hm' : M < 2) : ∃ x, F x = x := by
  classical
  let G : SeqB → SeqB := fun x => if h : x ∈ K then F ⟨x,h⟩ else x
  have he (x : SeqB) (hx : x ∈ K) : G x = F ⟨x,hx⟩ := dite_eq_left hx
  have hg : Stable K G K := ⟨Set.Subset.rfl, hK, hconv, hk, fun x hx =>
    (he x hx).symm ▸ (F ⟨x,hx⟩).property⟩
  obtain ⟨x,hx,hf'⟩ := compact_fixed hg hR hcl (by
    intro u hu v hv
    rw [he u hu, he v hv]
    exact hne ⟨u,hu⟩ ⟨v,hv⟩) hf hl hu hlow hi hm hm'
  exact ⟨⟨x,hx⟩, Subtype.ext ((he x hx).symm.trans hf')⟩

end FPPc0
end
