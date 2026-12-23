import FPPc0.NullDomain
import FPPc0.Definitions

/-! # A renorming of real c₀ with the fixed point property

Theorem 1.1, with the witness chosen before the domain and the map.
The imported statement uses the ordinary norm topology on the null sequences.
-/

open Filter
open scoped Topology ZeroAtInfty
noncomputable section
namespace FPPc0

def inclusion : CZero →ₗ[ℝ] SeqB where
  toFun x := x.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def renorm {η : ℝ} (hη : 0 < η) : Seminorm ℝ CZero :=
  (outerW hη).norm.comp inclusion

theorem renorm_bounds {η : ℝ} (hη : 0 < η) : NearSup η (renorm hη) := by
  intro x
  have he : ‖inclusion x‖ = ‖x‖ := inclusion_norm x
  constructor
  · exact he.symm.le.trans ((outerW hη).lower _)
  exact (outer_upper hη (inclusion x)).trans
    (by rw [he]; exact mul_le_mul_of_nonneg_right (factor_bounds hη).2.2 (norm_nonneg _))

theorem renorm_fpp {η : ℝ} (hη : 0 < η) : HasFPP (renorm hη) := by
  intro C hne hb hcl hc T hT
  let S := inclusion '' C
  have hIso : Isometry inclusion := ZeroAtInftyContinuousMap.isometry_toBCF
  have hS : IsClosed S := hIso.isClosedEmbedding.isClosedMap C hcl
  have hcS : Convex ℝ S := hc.linear_image inclusion
  have hnS : S ⊆ nullSpace := by
    rintro _ ⟨x,_,rfl⟩
    exact (mem_cZero_iff (fun k => x k)).mp ⟨x, fun _ => rfl⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbS (v : SeqB) (hv : v ∈ S) : ‖v‖ ≤ R := by
    obtain ⟨x,hx,rfl⟩ := hv
    exact (inclusion_norm x).le.trans (hR x hx)
  obtain ⟨x₀,hx₀⟩ := hne
  have hr := (norm_nonneg _).trans (hR x₀ hx₀)
  have hneS : S.Nonempty := ⟨inclusion x₀, x₀, hx₀, rfl⟩
  have liftPoint (u : S) : ∃ x : C, inclusion x = (u : SeqB) := by
    obtain ⟨x,hx,he⟩ := u.property
    exact ⟨⟨x,hx⟩,he⟩
  choose p hp using liftPoint
  let G : S → S := fun u => ⟨inclusion (T (p u)), T (p u), (T (p u)).property, rfl⟩
  have hg (u v : S) : (outerW hη).norm ((G u : SeqB) - G v) ≤
      (outerW hη).norm ((u : SeqB) - v) := by
    have h := hT (p u) (p v)
    unfold renorm at h
    simp only [Seminorm.comp_apply, map_sub inclusion, hp] at h
    exact h
  obtain ⟨u,hu⟩ := null_domain_fpp hη hneS hS hcS hnS hr hbS G hg
  have he : inclusion (T (p u)) = inclusion (p u) :=
    (congrArg Subtype.val hu).trans (hp u).symm
  exact ⟨p u, Subtype.ext (hIso.injective he)⟩

/-- Theorem 1.1, exactly the proposition declared in Definitions.lean. -/
theorem main_theorem : MainStatement := by
  intro η hη
  exact ⟨renorm hη, renorm_bounds hη, renorm_fpp hη⟩

end FPPc0
end
