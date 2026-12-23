import Mathlib

/-!
# Coordinatewise limits in Proposition 4.2

The ambient space here is the space of all real sequences with the product
topology. Only the membership of the limit in the closed set is at issue.
-/

open Filter
open scoped Topology

namespace FPPc0

/-- A coordinatewise ultralimit of points in a closed set belongs to that set. -/
theorem coordinatewise_limit_mem
    {α : Type*} (U : Ultrafilter α)
    (K : Set (ℕ → ℝ)) (hK : IsClosed K)
    (u : α → ℕ → ℝ) (v : ℕ → ℝ)
    (hu : ∀ a, u a ∈ K)
    (hlim : ∀ k, Tendsto (fun a => u a k)
      (U : Filter α) (𝓝 (v k))) :
    v ∈ K := by
  have hprod : Tendsto u (U : Filter α) (𝓝 v) :=
    tendsto_pi_nhds.mpr hlim
  exact hK.mem_of_tendsto hprod (Eventually.of_forall hu)

/-- For (4.4), take u a to be the sequence of coordinates of T(cₐ(x)).
The closure is taken in the product topology. -/
theorem coordinatewise_limit_mem_closure
    {α : Type*} (U : Ultrafilter α)
    (C : Set (ℕ → ℝ)) (u : α → ℕ → ℝ) (v : ℕ → ℝ)
    (hu : ∀ a, u a ∈ C)
    (hlim : ∀ k, Tendsto (fun a => u a k)
      (U : Filter α) (𝓝 (v k))) :
    v ∈ closure C :=
  coordinatewise_limit_mem U (closure C) isClosed_closure u v
    (fun a => subset_closure (hu a)) hlim

end FPPc0
