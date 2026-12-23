import FPPc0.DiametralNet

/-! # Minimal invariant coordinatewise compact convex subsets -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

def Stable (K : Set SeqB) (G : SeqB → SeqB) (A : Set SeqB) : Prop :=
  A ⊆ K ∧ A.Nonempty ∧ Convex ℝ A ∧ IsCompact (coords '' A) ∧ Set.MapsTo G A A

theorem coord_inter {ι : Type} [Nonempty ι] (s : ι → Set SeqB) :
    coords '' (⋂ i, s i) = ⋂ i, coords '' s i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Set.mem_iInter.mpr fun i => ⟨x, Set.mem_iInter.mp hx i, rfl⟩
  intro hy
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x, _, rfl⟩ := Set.mem_iInter.mp hy i
  refine ⟨x, Set.mem_iInter.mpr ?_, rfl⟩
  intro j
  obtain ⟨v,hv,he⟩ := Set.mem_iInter.mp hy j
  rwa [← coords_injective he]

theorem minimal_domain {K : Set SeqB} {G : SeqB → SeqB} (h : Stable K G K) :
    ∃ A, Minimal (Stable K G) A := by
  obtain ⟨A,_,hA⟩ := zorn_superset_nonempty {s | Stable K G s} (by
    intro c hc hchain hne
    let _ : Nonempty c := hne.to_subtype
    let s := fun i : c => i.val
    let t := fun i : c => coords '' s i
    have ha (i : c) : Stable K G (s i) := hc i.property
    have hd : Directed (· ⊇ ·) t := by
      intro i j
      by_cases he : i = j
      · subst j
        exact ⟨i, le_rfl, le_rfl⟩
      rcases hchain i.property j.property (fun e => he (Subtype.ext e)) with hij | hji
      · exact ⟨i, le_rfl, Set.image_mono hij⟩
      exact ⟨j, Set.image_mono hji, le_rfl⟩
    have hco (i : c) : IsCompact (t i) := (ha i).2.2.2.1
    have hcl (i : c) : IsClosed (t i) := (hco i).isClosed
    have hn := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
      (fun i => (ha i).2.1.image coords) hco hcl
    have he : coords '' (⋂ i, s i) = ⋂ i, t i := coord_inter s
    obtain ⟨i⟩ := ‹Nonempty c›
    refine ⟨⋂ i, s i, ?_, fun u hu => Set.iInter_subset s ⟨u,hu⟩⟩
    refine ⟨(Set.iInter_subset s i).trans (ha i).1, ?_, convex_iInter (fun j => (ha j).2.2.1),
      ?_, ?_⟩
    · rw [← he] at hn
      exact hn.of_image
    · rw [he]
      exact (hco i).of_isClosed_subset (isClosed_iInter hcl) (Set.iInter_subset t i)
    intro x hx
    exact Set.mem_iInter.mpr fun j => (ha j).2.2.2.2 (Set.mem_iInter.mp hx j)) K h
  exact ⟨A,hA⟩

variable {N : Seminorm ℝ SeqB} {A K : Set SeqB} {G : SeqB → SeqB}

def centers (A : Set SeqB) (N : Seminorm ℝ SeqB) (S : Set SeqB) (r : ℝ) :=
  {x ∈ A | ∀ y ∈ S, N (x - y) ≤ r}

theorem centers_convex (hc : Convex ℝ A) (S : Set SeqB) (r : ℝ) :
    Convex ℝ (centers A N S r) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  intro v hv
  have he : a • x + b • y - v = a • (x-v) + b • (y-v) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [he]
  refine (map_add_le_add N _ _).trans ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 v hv) ha)
    (mul_le_mul_of_nonneg_left (hy.2 v hv) hb)).trans (by rw [← add_mul, hab, one_mul])

theorem centers_compact (hk : IsCompact (coords '' A))
    (hcl : ∀ r : ℝ, IsClosed (coords '' {z : SeqB | N z ≤ r})) (S : Set SeqB) (r : ℝ) :
    IsCompact (coords '' centers A N S r) := by
  let B := coords '' {z : SeqB | N z ≤ r}
  let D := fun y : SeqB => {p : ℕ → ℝ | p - coords y ∈ B}
  have hd (y : SeqB) : IsClosed (D y) := (hcl r).preimage (continuous_id.sub continuous_const)
  have he : coords '' centers A N S r = (coords '' A) ∩ ⋂ y ∈ S, D y := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, fun y hy => ⟨x - y, hx.2 y hy, map_sub coords x y⟩⟩
    rintro ⟨⟨x,hx,rfl⟩,hh⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro y hy
    obtain ⟨v,hv,he⟩ := hh y hy
    have he' : v = x - y := coords_injective (he.trans (map_sub coords _ _).symm)
    exact he' ▸ (show N v ≤ r from hv)
  rw [he]
  exact hk.inter_right (isClosed_biInter fun y _ => hd y)

end FPPc0
end
