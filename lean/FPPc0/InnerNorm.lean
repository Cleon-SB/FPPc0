import FPPc0.GapWeights
import FPPc0.RationalTests

/-! # Inner norm, profile and the tests required for rigidity -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

def innerW : Weights where
  a := fun k => 1 - (gapWeight k)^2
  b := gapWeight
  f := tests
  coeff := by
    intro i
    constructor <;> nlinarith [gap_pos i, gap_half i]
  pos := gap_pos
  small := fun i => (gap_half i).trans (by norm_num)
  decay := gap_tends
  bound := fun i x => (test_bound x _).trans (by linarith [norm_nonneg x])
  coord := fun h _ => test_coord h _

def excess (A : ℝ) (v : SeqB) := innerW.value A v - A

theorem inner_upper (x : SeqB) : innerW.norm x ≤ 2 * ‖x‖ := by
  convert innerW.upper gap_half x using 1
  norm_num

theorem inner_profile : InnerProfile innerW.norm tests gapWeight excess := by
  refine ⟨gap_pos, fun i => (gap_half i).trans (by norm_num),
    fun i v => innerW.term_le ‖v‖ v i, fun h k => innerW.coord h k, ?_⟩
  intro ι B _ f x A hc hn
  rw [excess, add_sub_cancel]
  exact innerW.limit hc hn

theorem rigidity_tests : RigidityTests tests gapWeight excess := by
  refine ⟨gap_pos, fun _ v => test_bound v _, ?_, isolate_gap tests_repeat⟩
  intro A v b hb hh
  rw [excess, sub_le_iff_le_add]
  refine innerW.value_le (le_add_of_nonneg_left hb) ?_
  intro i
  change (1 - (gapWeight i)^2) * A + gapWeight i * |tests i v| ≤ b + A
  linarith [hh i]

abbrev SignedIndex := ℕ × ℕ × Bool
def indices : ℕ → SignedIndex := Classical.choose (exists_surjective_nat SignedIndex)
def signedTest (k j : ℕ) (s : Bool) : SeqB →ₗ[ℝ] ℝ :=
  innerW.a k • ev j + (if s then gapWeight k else -gapWeight k) • tests k
def signedTests (i : ℕ) := signedTest (indices i).1 (indices i).2.1 (indices i).2.2

theorem signed_bound (x : SeqB) (k j : ℕ) (s : Bool) :
    |signedTest k j s x| ≤ innerW.norm x := by
  let b := if s then gapWeight k else -gapWeight k
  have h : |b| = gapWeight k := by
    unfold b
    split <;> simp [abs_of_pos (gap_pos k)]
  change |innerW.a k * x j + b * tests k x| ≤ _
  refine (abs_add_le _ _).trans (le_trans ?_ (innerW.term_le ‖x‖ x k))
  rw [abs_mul, abs_mul, h, abs_of_nonneg (innerW.coeff k).1]
  have hj := x.norm_coe_le_norm j
  rw [Real.norm_eq_abs] at hj
  exact add_le_add (mul_le_mul_of_nonneg_left hj (innerW.coeff k).1) le_rfl

theorem signed_coord {ι : Type} {B : Filter ι} {v : ι → SeqB} {x : SeqB}
    (hc : Tendsto (fun i => coords (v i)) B (𝓝 (coords x))) (k j : ℕ) (s : Bool) :
    Tendsto (fun i => signedTest k j s (v i)) B (𝓝 (signedTest k j s x)) :=
  ((tendsto_pi_nhds.mp hc j).const_mul (innerW.a k)).add
    ((innerW.coord hc k).const_mul (if s then gapWeight k else -gapWeight k))

theorem signed_norming {x : SeqB} {r : ℝ} (_hr : 0 ≤ r) :
    innerW.norm x ≤ r ↔ ∀ i, |signedTests i x| ≤ r := by
  constructor
  · exact fun h _ => (signed_bound x _ _ _).trans h
  intro h
  have hall (k j : ℕ) (s : Bool) : |signedTest k j s x| ≤ r := by
    obtain ⟨i, hi⟩ := Classical.choose_spec (exists_surjective_nat SignedIndex) (k,j,s)
    have he : indices i = (k,j,s) := hi
    simpa only [signedTests, he] using h i
  have hpair (k j : ℕ) : innerW.a k * |x j| + gapWeight k * |tests k x| ≤ r := by
    have hp := hall k j true
    have hm := hall k j false
    change |innerW.a k * x j + gapWeight k * tests k x| ≤ r at hp
    change |innerW.a k * x j + -gapWeight k * tests k x| ≤ r at hm
    rw [abs_le] at hp hm
    rcases le_total 0 (x j) with hj | hj <;>
      rcases le_total 0 (tests k x) with ht | ht
    · rw [abs_of_nonneg hj, abs_of_nonneg ht]; linarith
    · rw [abs_of_nonneg hj, abs_of_nonpos ht]; linarith
    · rw [abs_of_nonpos hj, abs_of_nonneg ht]; linarith
    · rw [abs_of_nonpos hj, abs_of_nonpos ht]; linarith
  have hterm (k : ℕ) : innerW.term ‖x‖ x k ≤ r := by
    have hk : 0 < innerW.a k := by
      change 0 < 1 - (gapWeight k)^2
      nlinarith [gap_pos k, gap_half k]
    have he (j : ℕ) : ‖x j‖ ≤ (r - gapWeight k * |tests k x|) / innerW.a k := by
      rw [Real.norm_eq_abs, le_div_iff₀ hk]
      linarith [hpair k j]
    have hb := (BoundedContinuousFunction.norm_le
      ((norm_nonneg _).trans (he 0))).2 he
    change innerW.a k * ‖x‖ + gapWeight k * |tests k x| ≤ r
    linarith [(le_div_iff₀ hk).1 hb]
  apply innerW.value_le (x := x) (A := ‖x‖) _ hterm
  have hl : Tendsto (fun k => (1 - (gapWeight k)^2) * ‖x‖) atTop (𝓝 ‖x‖) := by
    simpa using ((gap_tends.pow 2).const_sub 1).mul_const ‖x‖
  apply le_of_tendsto hl
  exact Eventually.of_forall fun i => (le_add_of_nonneg_right
    (mul_nonneg (gap_pos i).le (abs_nonneg (tests i x)))).trans (hterm i)

end FPPc0
end
