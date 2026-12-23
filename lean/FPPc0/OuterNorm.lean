import FPPc0.InnerNorm

/-! # The outer norm with arbitrarily small prescribed distortion -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

def budget (η : ℝ) := min (1/50) η
def cost (η : ℝ) (i : ℕ) := budget η / 2^(i+1)
def factor (η : ℝ) := 1 + budget η

variable {η : ℝ}

theorem budget_pos (hη : 0 < η) : 0 < budget η := lt_min (by norm_num) hη

theorem factor_bounds (hη : 0 < η) :
    0 ≤ factor η ∧ factor η < 2 ∧ factor η ≤ 1 + η := by
  have h := budget_pos hη
  have ha : budget η ≤ 1/50 := min_le_left _ _
  have hb : budget η ≤ η := min_le_right _ _
  unfold factor
  exact ⟨by linarith, by linarith, by linarith⟩

theorem cost_bound (hη : 0 < η) (i : ℕ) : cost η i ≤ budget η / 2 := by
  apply div_le_div_of_nonneg_left (budget_pos hη).le (by norm_num)
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_pos i)

def outerW (hη : 0 < η) : Weights where
  a := fun i => 1 - cost η i / 2
  b := cost η
  f := signedTests
  coeff := by
    intro i
    have hp : 0 < cost η i := div_pos (budget_pos hη) (by positivity)
    have ha : budget η ≤ 1/50 := min_le_left _ _
    constructor <;> linarith [cost_bound hη i]
  pos := fun i => div_pos (budget_pos hη) (by positivity)
  small := by
    intro i
    have ha : budget η ≤ 1/50 := min_le_left _ _
    linarith [cost_bound hη i]
  decay := tendsto_const_nhds.div_atTop (exp_grows.comp (tendsto_add_atTop_nat 1))
  bound := fun i x => (signed_bound x _ _ _).trans (inner_upper x)
  coord := fun hc i => signed_coord hc _ _ _

theorem outer_upper (hη : 0 < η) (x : SeqB) :
    (outerW hη).norm x ≤ factor η * ‖x‖ := by
  have h := (outerW hη).upper (B := budget η / 2) (cost_bound hη) x
  unfold factor
  linarith

theorem outer_flat (hη : 0 < η) : FlatTest (outerW hη).norm innerW.norm := by
  intro ι B hB f x A hc hn
  let W := outerW hη
  have ha : 0 ≤ A := ge_of_tendsto hn (Eventually.of_forall fun i => norm_nonneg _)
  have hv := W.limit hc hn
  rw [signed_norming (by positivity : 0 ≤ A / 2)]
  have he (i : ℕ) : W.term A x i = A + W.b i * (|signedTests i x| - A / 2) := by
    change (1 - cost η i / 2) * A + cost η i * |signedTests i x| =
      A + cost η i * (|signedTests i x| - A / 2)
    ring
  constructor
  · intro h i
    have heq : W.value A x = A := tendsto_nhds_unique hv h
    have hb := W.term_le A x i
    rw [he, heq] at hb
    by_contra! hh
    linarith [mul_pos (W.pos i) (sub_pos.mpr hh)]
  intro h
  have heq : W.value A x = A := by
    refine le_antisymm (W.value_le le_rfl ?_) (W.base_le A x)
    intro i
    rw [he]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (W.pos i).le (sub_nonpos.mpr (h i)))
  rw [heq] at hv
  exact hv

end FPPc0
end
