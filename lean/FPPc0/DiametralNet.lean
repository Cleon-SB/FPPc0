import FPPc0.OuterNorm

/-! # Normal structure without sequential extraction -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

variable {N : Seminorm ℝ SeqB} {A : Set SeqB} {D : ℝ}

/-- Finite constraints are combined by taking midpoints of their witnesses. -/
theorem finite_deficit (hne : A.Nonempty) (hc : Convex ℝ A)
    (hb : ∀ x ∈ A, ∀ y ∈ A, N (x - y) ≤ D) (S : Finset (A × ℝ)) :
    ∃ v ∈ A, ∃ b < D, ∀ x ∈ A, b < N (x - v) →
      ∀ p ∈ S, p.2 < D → p.2 < N (x - (p.1 : SeqB)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, D-1, by linarith, by simp⟩
  | @insert p S _ ih =>
    obtain ⟨u, hu, b, hb', h⟩ := ih
    let v := (p.1 : SeqB)
    have hv : v ∈ A := p.1.property
    let m := (1/2 : ℝ) • u + (1/2 : ℝ) • v
    have hm : m ∈ A := hc hu hv (by norm_num) (by norm_num) (by norm_num)
    by_cases hp : p.2 < D
    · refine ⟨m, hm, (D + max b p.2)/2, by linarith [max_lt hb' hp], ?_⟩
      intro x hx hmx
      have he : x-m = (1/2 : ℝ) • (x-u) + (1/2 : ℝ) • (x - v) := by unfold m; module
      rw [he] at hmx
      have ht := hmx.trans_le (map_add_le_add N _ _)
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at ht
      intro a ha ha'
      rcases Finset.mem_insert.mp ha with rfl | ha
      · change _ < N (x - v)
        linarith [hb x hx u hu, le_max_right b a.2]
      exact h x hx (by linarith [hb x hx v hv, le_max_left b p.2]) a ha ha'
    refine ⟨u, hu, b, hb', ?_⟩
    intro x hx hxu a ha ha'
    rcases Finset.mem_insert.mp ha with rfl | ha
    · contradiction
    exact h x hx hxu a ha ha'

theorem diametral_net (hne : A.Nonempty) (hc : Convex ℝ A)
    (hb : ∀ x ∈ A, ∀ y ∈ A, N (x - y) ≤ D)
    (hall : ∀ v ∈ A, ∀ b < D, ∃ x ∈ A, b < N (x - v)) :
    ∃ f : Finset (A × ℝ) → A, ∀ y ∈ A,
      Tendsto (fun S => N ((f S : SeqB) - y)) atTop (𝓝 D) := by
  classical
  have h (S : Finset (A × ℝ)) : ∃ x : A,
      ∀ p ∈ S, p.2 < D → p.2 < N ((x : SeqB) - (p.1 : SeqB)) := by
    obtain ⟨v,hv,b,hb',hv'⟩ := finite_deficit hne hc hb S
    obtain ⟨x,hx,hx'⟩ := hall v hv b hb'
    exact ⟨⟨x,hx⟩, hv' x hx hx'⟩
  choose f hf using h
  refine ⟨f, ?_⟩
  intro y hy
  apply tendsto_order.2
  constructor
  · intro r hr
    let p : A × ℝ := (⟨y,hy⟩,r)
    filter_upwards [eventually_ge_atTop ({p} : Finset (A × ℝ))] with S hS
    exact hf S p (hS (Finset.mem_singleton_self p)) hr
  exact fun _ hr => Eventually.of_forall (fun S => (hb _ (f S).property y hy).trans_lt hr)

end FPPc0
end
