import Mathlib

/-!
# The statement of Theorem 1.1

Real sequences are indexed from zero. The space of null sequences has the
usual supremum norm. An alternative norm is passed explicitly, so that
the two norms remain distinct in every expression.
-/

open Filter
open scoped Topology ZeroAtInfty

namespace FPPc0

/-- Real sequences converging to zero, with the supremum norm. -/
abbrev CZero := C₀(ℕ, ℝ)

/-- Real bounded sequences. The natural numbers have the discrete topology. -/
abbrev Linfty := BoundedContinuousFunction ℕ ℝ

/-- Membership in our model of c₀ means precisely convergence to zero. -/
theorem mem_cZero_iff (u : ℕ → ℝ) :
    (∃ x : CZero, ∀ k, x k = u k) ↔ Tendsto u atTop (𝓝 0) := by
  constructor
  · rintro ⟨x, hx⟩
    rw [← funext hx]
    simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty x
  · intro hu
    refine ⟨⟨⟨u, continuous_of_discreteTopology⟩, ?_⟩, fun _ => rfl⟩
    simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using hu

/-- The usual inclusion into bounded sequences preserves the norm. -/
theorem inclusion_norm (x : CZero) : ‖(x.toBCF : Linfty)‖ = ‖x‖ :=
  ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

/-- The two quantitative inequalities of Theorem 1.1. -/
def NearSup (η : ℝ) (N : Seminorm ℝ CZero) : Prop :=
  ∀ x : CZero, ‖x‖ ≤ N x ∧ N x ≤ (1 + η) * ‖x‖

/-- The lower bound guarantees definiteness, so N is a norm. -/
theorem NearSup.eq_zero_iff {η : ℝ} {N : Seminorm ℝ CZero}
    (hN : NearSup η N) (x : CZero) : N x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    exact norm_eq_zero.mp (le_antisymm ((hN x).1.trans_eq hx) (norm_nonneg x))
  · rintro rfl
    exact map_zero N

/-- Nonexpansiveness for the specified norm, on the actual domain C. -/
def NonexpansiveOn (N : Seminorm ℝ CZero) (C : Set CZero) (T : C → C) : Prop :=
  ∀ x y : C, N ((T x : CZero) - (T y : CZero)) ≤ N ((x : CZero) - (y : CZero))

/-- Fixed points for all nonempty bounded closed convex sets and all
nonexpansive self-maps. Under NearSup, boundedness and closedness may be
tested in the usual supremum norm. No affinity is assumed. -/
def HasFPP (N : Seminorm ℝ CZero) : Prop :=
  ∀ C : Set CZero, C.Nonempty → Bornology.IsBounded C → IsClosed C →
    Convex ℝ C → ∀ T : C → C, NonexpansiveOn N C T → ∃ x : C, T x = x

/-- Theorem 1.1 as a proposition to be proved. This definition asserts no proof. -/
def MainStatement : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : Seminorm ℝ CZero, NearSup η N ∧ HasFPP N

end FPPc0
