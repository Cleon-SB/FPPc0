import FPPc0.MathImports
/-!
# Nonexpansiveness in Proposition 4.2

The ambient norm measures approximation errors. The function q sends a
vector to its coordinates with the product topology. The two inputs may
use different approximants, but the filter and the cuts are shared.
-/

open Filter
open scoped Topology

namespace FPPc0

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Filter ι} [U.NeBot] {M : ℝ} {N : Seminorm ℝ E}
  {q : E →+ (ℕ → ℝ)}

/-- A closed coordinate sublevel set transfers an eventual estimate to the limit. -/
theorem coord_limit_bound (hq : Function.Injective q)
    (hclosed : ∀ r : ℝ, IsClosed (q '' {z : E | N z ≤ r}))
    {u : ι → E} {x : E} {b : ℝ}
    (hu : Tendsto (fun i => q (u i)) U (𝓝 (q x)))
    (hbound : ∀ r : ℝ, b < r → ∀ᶠ i in U, N (u i) ≤ r) :
    N x ≤ b := by
  by_contra! h
  obtain ⟨r, hr, hx⟩ := exists_between h
  have hmem : q x ∈ q '' {z : E | N z ≤ r} := by
    apply (hclosed r).mem_of_tendsto hu
    exact (hbound r hr).mono fun i hi => ⟨u i, hi, rfl⟩
  obtain ⟨z, hz, he⟩ := hmem
  have heq : z = x := hq he
  subst z
  exact (not_le_of_gt hx) hz

/-- Passing to the limit in the two-point estimate of Proposition 4.2.
The norm bound on the errors and the convergence of the cut norms
suffice. No coordinatewise continuity of the original map is required. -/
theorem extension_pair_bound (hq : Function.Injective q)
    (hclosed : ∀ r : ℝ, IsClosed (q '' {z : E | N z ≤ r}))
    (hupper : ∀ z : E, N z ≤ M * ‖z‖)
    (a : ι → E →+ E) (x y fx fy : E)
    (p s u v : ι → E)
    (hp : Tendsto (fun i => ‖p i - a i x‖) U (𝓝 0))
    (hs : Tendsto (fun i => ‖s i - a i y‖) U (𝓝 0))
    (ha : Tendsto (fun i => N (a i (x - y))) U (𝓝 (N (x - y))))
    (hu : Tendsto (fun i => q (u i)) U (𝓝 (q fx)))
    (hv : Tendsto (fun i => q (v i)) U (𝓝 (q fy)))
    (hT : ∀ i, N (u i - v i) ≤ N (p i - s i)) :
    N (fx - fy) ≤ N (x - y) := by
  have huv : Tendsto (fun i => q (u i - v i)) U (𝓝 (q (fx - fy))) := by
    simp only [map_sub]
    exact hu.sub hv
  apply coord_limit_bound hq hclosed huv
  intro r hr
  have ht : Tendsto (fun i => N (a i (x - y)) +
      M * ‖p i - a i x‖ + M * ‖s i - a i y‖) U (𝓝 (N (x - y))) := by
    simpa only [mul_zero, add_zero] using
      (ha.add (hp.const_mul M)).add (hs.const_mul M)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with i hi
  apply (hT i).trans
  have eq : p i - s i = a i (x - y) + (p i - a i x) - (s i - a i y) := by
    rw [map_sub]
    abel
  rw [eq]
  have h₁ := (map_add_le_add N (a i (x - y)) (p i - a i x)).trans
    (add_le_add le_rfl (hupper (p i - a i x)))
  exact (map_sub_le_add N _ _).trans
    ((add_le_add h₁ (hupper (s i - a i y))).trans (le_of_lt hi))



omit [U.NeBot] in
/-- The two inequalities giving convergence of the averaged norms.
Cuts are numbered by natural numbers, and all cuts eventually exceed any
fixed threshold. The upper estimate uses only the last condition in (4.1),
written in its eventual form. -/
theorem averaged_norm_tendsto (hq : Function.Injective q)
    (hclosed : ∀ r : ℝ, IsClosed (q '' {z : E | N z ≤ r}))
    (P : ℕ → E →+ E) (a : ι → E →+ E)
    (l : ι → ℕ) (cut : ι → ℕ → ℕ) (hl : ∀ i, 0 < l i)
    (hav : ∀ i z, a i z = (l i : ℝ)⁻¹ •
      ∑ j ∈ Finset.range (l i), P (cut i j) z)
    (hlarge : ∀ m : ℕ, ∀ᶠ i in U, ∀ j < l i, m ≤ cut i j)
    (hreg : ∀ z : E, ∀ r : ℝ, N z < r → ∀ᶠ m in atTop, N (P m z) < r)
    (hcoord : ∀ z : E, Tendsto (fun i => q (a i z)) U (𝓝 (q z)))
    (z : E) : Tendsto (fun i => N (a i z)) U (𝓝 (N z)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hx : q z ∈ (q '' {w : E | N w ≤ b})ᶜ := by
      rintro ⟨w, hw, he⟩
      have heq : w = z := hq he
      subst w
      exact (not_le_of_gt hb) hw
    filter_upwards [(hcoord z).eventually
      ((hclosed b).isOpen_compl.mem_nhds hx)] with i hi
    exact lt_of_not_ge (fun h => hi ⟨a i z, h, rfl⟩)
  · intro b hb
    obtain ⟨r, hr, hrb⟩ := exists_between hb
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hreg z r hr)
    filter_upwards [hlarge m] with i hi
    have hpos : (0 : ℝ) < l i := Nat.cast_pos.mpr (hl i)
    rw [hav, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    refine lt_of_le_of_lt ?_ hrb
    have hs (n : ℕ) (hn : n ≤ l i) :
        N (∑ j ∈ Finset.range n, P (cut i j) z) ≤ (n : ℝ) * r := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
        exact (map_add_le_add N _ _).trans
          (add_le_add (ih (Nat.le_of_succ_le hn)) (hm _ (hi n hn)).le)
    exact (inv_mul_le_iff₀ hpos).mpr (hs (l i) le_rfl)

/-- Given the approximants of Lemma 4.1 and the convergence of the cut norms,
(4.4) defines a nonexpansive extension. The last clause gives uniqueness for
any other approximating family along this filter, at each individual point. -/
theorem extension_from_approximants
    (V : Ultrafilter ι)
    (hq : Function.Injective q)
    (hclosed : ∀ r : ℝ, IsClosed (q '' {z : E | N z ≤ r}))
    (hlower : ∀ z : E, ‖z‖ ≤ N z)
    (hupper : ∀ z : E, N z ≤ M * ‖z‖)
    {C K : Set E} (hCK : C ⊆ K) (hK : IsCompact (q '' K))
    (T : C → C)
    (hT : ∀ x y : C, N ((T x : E) - T y) ≤ N ((x : E) - y))
    (a : ι → E →+ E)
    (ha : ∀ z : E, Tendsto (fun i => N (a i z)) (V : Filter ι) (𝓝 (N z)))
    (haC : ∀ x : C, Tendsto (fun i => ‖(x : E) - a i x‖) (V : Filter ι) (𝓝 0))
    (p : K → ι → C)
    (hp : ∀ x : K, Tendsto (fun i => ‖(p x i : E) - a i x‖) (V : Filter ι) (𝓝 0)) :
    ∃ F : K → K,
      (∀ x : K, Tendsto (fun i => q (T (p x i))) (V : Filter ι) (𝓝 (q (F x)))) ∧
      (∀ x y : K, N ((F x : E) - F y) ≤ N ((x : E) - y)) ∧
      (∀ x : C, (F ⟨x, hCK x.property⟩ : E) = T x) ∧
      (∀ (x : K) (s : ι → C) (w : E),
        Tendsto (fun i => ‖(s i : E) - a i x‖) (V : Filter ι) (𝓝 0) →
        Tendsto (fun i => q (T (s i))) (V : Filter ι) (𝓝 (q w)) →
        (F x : E) = w) := by
  have hex (x : K) : ∃ y : K,
      Tendsto (fun i => q (T (p x i))) (V : Filter ι) (𝓝 (q y)) := by
    let f : ι → ℕ → ℝ := fun i => q (T (p x i))
    have hm : (↑(Ultrafilter.map f V) : Filter (ℕ → ℝ)) ≤ 𝓟 (q '' K) := by
      apply le_principal_iff.mpr
      apply Ultrafilter.mem_map.mpr
      exact (show ∀ᶠ i in (V : Filter ι), f i ∈ q '' K from
        Eventually.of_forall (fun i => ⟨T (p x i), hCK (T (p x i)).property, rfl⟩))
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := hK.ultrafilter_le_nhds _ hm
    exact ⟨⟨z, hz⟩, h⟩
  choose F hF using hex
  have hsame (x : K) (s : ι → C) (w : E)
      (hs : Tendsto (fun i => ‖(s i : E) - a i x‖) (V : Filter ι) (𝓝 0))
      (hw : Tendsto (fun i => q (T (s i))) (V : Filter ι) (𝓝 (q w))) :
      (F x : E) = w := by
    have h := extension_pair_bound hq hclosed hupper a x x (F x) w
      (fun i => p x i) (fun i => s i) (fun i => T (p x i)) (fun i => T (s i))
      (hp x) hs (ha _) (hF x) hw (fun i => hT _ _)
    rw [sub_self, map_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm ((hlower _).trans h) (norm_nonneg _)))
  refine ⟨F, hF, ?_, ?_, hsame⟩
  · intro x y
    exact extension_pair_bound hq hclosed hupper a x y (F x) (F y)
      (fun i => p x i) (fun i => p y i) (fun i => T (p x i)) (fun i => T (p y i))
      (hp x) (hp y) (ha _) (hF x) (hF y) (fun i => hT _ _)
  · intro x
    exact hsame ⟨x, hCK x.property⟩ (fun _ => x) (T x) (haC x) tendsto_const_nhds

end FPPc0
