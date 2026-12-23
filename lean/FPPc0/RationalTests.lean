import FPPc0.SegmentScalar
import FPPc0.ClosedSublevels

/-! # A countable family containing every finite rational test in the unit ball -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

def ev (j : ℕ) : SeqB →ₗ[ℝ] ℝ where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Code := List (ℕ × ℚ)

def mass : Code → ℝ
  | [] => 0
  | (_,r) :: l => |(r : ℝ)| + mass l

def raw : Code → SeqB →ₗ[ℝ] ℝ
  | [] => 0
  | (i,r) :: l => (r : ℝ) • ev i + raw l

def test (l : Code) : SeqB →ₗ[ℝ] ℝ := (max 1 (mass l))⁻¹ • raw l

theorem raw_bound (x : SeqB) (l : Code) : |raw l x| ≤ mass l * ‖x‖ := by
  induction l with
  | nil => simp [raw, mass]
  | cons p l ih =>
    obtain ⟨i,r⟩ := p
    change |(r : ℝ) * x i + raw l x| ≤ (|(r : ℝ)| + mass l) * ‖x‖
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, ← Real.norm_eq_abs (x i)]
    exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm i) (abs_nonneg _)

theorem test_bound (x : SeqB) (l : Code) : |test l x| ≤ ‖x‖ := by
  have h : 0 < max 1 (mass l) := lt_max_of_lt_left one_pos
  change |(max 1 (mass l))⁻¹ * raw l x| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h]
  exact (raw_bound x l).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem test_coord {ι : Type} {B : Filter ι} {v : ι → SeqB} {x : SeqB}
    (hc : Tendsto (fun i => coords (v i)) B (𝓝 (coords x))) (l : Code) :
    Tendsto (fun i => test l (v i)) B (𝓝 (test l x)) := by
  have h : Tendsto (fun i => raw l (v i)) B (𝓝 (raw l x)) := by
    induction l with
    | nil => exact tendsto_const_nhds
    | cons p l ih =>
      obtain ⟨j,r⟩ := p
      exact ((tendsto_pi_nhds.mp hc j).const_mul (r : ℝ)).add ih
  exact h.const_mul (max 1 (mass l))⁻¹

def codes : ℕ → Code := Classical.choose (exists_surjective_nat Code)
def tests (k : ℕ) := test (codes (Nat.unpair k).1)

theorem tests_repeat (j n : ℕ) : ∃ k ≥ n, tests k = tests j := by
  refine ⟨Nat.pair (Nat.unpair j).1 n, Nat.right_le_pair _ _, ?_⟩
  simp [tests]

theorem tests_pairs : PairTests tests := by
  intro i j r
  let l : Code := [(j,1),(i,-r)]
  obtain ⟨m,hm⟩ := Classical.choose_spec (exists_surjective_nat Code) l
  have he : codes m = l := hm
  refine ⟨Nat.pair m 0, (max 1 (mass l))⁻¹, inv_pos.mpr (lt_max_of_lt_left one_pos), ?_⟩
  intro x
  rw [tests, Nat.unpair_pair]
  change test (codes m) x = _
  rw [he]
  change (max 1 (mass l))⁻¹ * raw l x = _
  congr 1
  simp [l, raw, ev, sub_eq_add_neg]

end FPPc0
end
