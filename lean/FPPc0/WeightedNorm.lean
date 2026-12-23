import FPPc0.MovingCoordinate

/-! # Two families of weighted tests with a common profile argument -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

structure Weights where
  a : ℕ → ℝ
  b : ℕ → ℝ
  f : ℕ → SeqB →ₗ[ℝ] ℝ
  coeff : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  pos : ∀ i, 0 < b i
  small : ∀ i, b i ≤ 1
  decay : Tendsto b atTop (𝓝 0)
  bound : ∀ i x, |f i x| ≤ 2 * ‖x‖
  coord : ∀ {ι : Type} {B : Filter ι} {v : ι → SeqB} {x : SeqB},
    Tendsto (fun i => coords (v i)) B (𝓝 (coords x)) →
    ∀ k, Tendsto (fun i => f k (v i)) B (𝓝 (f k x))

namespace Weights
variable (W : Weights)

def term (A : ℝ) (x : SeqB) (i : ℕ) := W.a i * A + W.b i * |W.f i x|
def value (A : ℝ) (x : SeqB) := max A (⨆ i, W.term A x i)

theorem value_le {A : ℝ} {x : SeqB} {r : ℝ} (ha : A ≤ r)
    (ht : ∀ i, W.term A x i ≤ r) : W.value A x ≤ r :=
  max_le ha (ciSup_le ht)

theorem base_le (A : ℝ) (x : SeqB) : A ≤ W.value A x := le_max_left _ _

theorem term_le (A : ℝ) (x : SeqB) (i : ℕ) : W.term A x i ≤ W.value A x := by
  have hb : BddAbove (Set.range (W.term A x)) := by
    refine ⟨|A| + 2*‖x‖, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact add_le_add ((mul_le_mul_of_nonneg_left (le_abs_self A) (W.coeff j).1).trans
      (mul_le_of_le_one_left (abs_nonneg _) (W.coeff j).2))
      ((mul_le_of_le_one_left (abs_nonneg _) (W.small j)).trans (W.bound j x))
  exact (le_ciSup hb i).trans (le_max_right _ _)

def norm : Seminorm ℝ SeqB := Seminorm.ofSMulLE (fun x => W.value ‖x‖ x)
  (le_antisymm (W.value_le (by simp) (by intro i; simp [term]))
    (by simpa using W.base_le 0 0))
  (by
    intro x y
    apply W.value_le ((norm_add_le x y).trans (add_le_add (W.base_le _ _) (W.base_le _ _)))
    intro i
    refine le_trans ?_ (add_le_add (W.term_le ‖x‖ x i) (W.term_le ‖y‖ y i))
    unfold term
    rw [map_add, add_add_add_comm (W.a i * ‖x‖), ← mul_add, ← mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le x y) (W.coeff i).1)
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (W.pos i).le))
  (by
    intro c x
    apply W.value_le
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (W.base_le _ _) (norm_nonneg _)
    intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.term_le ‖x‖ x i) (norm_nonneg c))
    unfold term
    rw [norm_smul, map_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    exact le_of_eq (by ring))

theorem lower (x : SeqB) : ‖x‖ ≤ W.norm x := W.base_le _ _

theorem upper {B : ℝ} (hb : ∀ i, W.b i ≤ B) (x : SeqB) :
    W.norm x ≤ (1+2*B) * ‖x‖ := by
  have hB := (W.pos 0).trans_le (hb 0)
  refine W.value_le (x := x) (A := ‖x‖) ?_ ?_
  · nlinarith [norm_nonneg x]
  intro i
  have h₁ := mul_le_of_le_one_left (norm_nonneg x) (W.coeff i).2
  have h₂ := mul_le_mul (hb i) (W.bound i x) (abs_nonneg _) hB.le
  exact (add_le_add h₁ h₂).trans (by linarith)

theorem limit {ι : Type} {B : Filter ι} {v : ι → SeqB} {x : SeqB} {A : ℝ}
    (hc : Tendsto (fun i => coords (v i)) B (𝓝 (coords x)))
    (hn : Tendsto (fun i => ‖v i‖) B (𝓝 A)) :
    Tendsto (fun i => W.norm (v i)) B (𝓝 (W.value A x)) := by
  have he (j : ℕ) : Tendsto (fun i => W.term ‖v i‖ (v i) j) B (𝓝 (W.term A x j)) :=
    (hn.const_mul _).add (((W.coord hc j).abs).const_mul _)
  apply tendsto_order.2
  constructor
  · intro r hr
    rcases lt_max_iff.mp hr with hr | hr
    · filter_upwards [hn.eventually_const_lt hr] with i hi
      exact hi.trans_le (W.lower _)
    obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hr
    filter_upwards [(he j).eventually_const_lt hj] with i hi
    exact hi.trans_le (W.term_le _ _ _)
  intro r hr
  obtain ⟨s, hs, hr'⟩ := exists_between hr
  have ha := (W.base_le A x).trans_lt hs
  have ht : Tendsto (fun j => W.b j * (2 * (A+1))) atTop (𝓝 0) := by
    simpa only [zero_mul] using W.decay.mul_const (2 * (A+1))
  obtain ⟨n, htail⟩ := eventually_atTop.1
    (ht.eventually_lt_const (half_pos (sub_pos.mpr ha)))
  have hfin : ∀ᶠ i in B, ∀ j ∈ Set.Iio n, W.term ‖v i‖ (v i) j < s :=
    (eventually_all_finite (Set.finite_Iio n)).2 fun j _ =>
      (he j).eventually_lt_const ((W.term_le A x j).trans_lt hs)
  filter_upwards [hfin, hn.eventually_lt_const (show A < (s+A)/2 by linarith),
    hn.eventually_lt_const (show A < A+1 by linarith)] with i hi hi' hi''
  refine lt_of_le_of_lt (W.value_le (A := ‖v i‖) (x := v i) (by linarith : ‖v i‖ ≤ s) ?_) hr'
  intro j
  rcases lt_or_ge j n with hj | hj
  · exact (hi j hj).le
  have h₁ := mul_le_of_le_one_left (norm_nonneg (v i)) (W.coeff j).2
  have h₂ := mul_le_mul_of_nonneg_left
    ((W.bound j (v i)).trans (by linarith : 2 * ‖v i‖ ≤ 2 * (A+1))) (W.pos j).le
  exact (add_le_add h₁ h₂).trans (by linarith [htail j hj])

end Weights
end FPPc0
end
