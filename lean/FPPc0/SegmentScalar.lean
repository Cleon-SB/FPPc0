import FPPc0.Subdivision

/-! # From single-segment domination to a fixed point -/

open Filter Metric
open scoped Topology
noncomputable section
namespace FPPc0

/-- Rational tests on pairs of coordinates suffice. -/
def PairTests (g : ℕ → SeqB →ₗ[ℝ] ℝ) : Prop :=
  ∀ i j : ℕ, ∀ r : ℚ, ∃ n : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ x : SeqB, g n x = c * (x j - r * x i)

theorem scalar_multiple {g : ℕ → SeqB →ₗ[ℝ] ℝ} (hpair : PairTests g)
    {v w : SeqB} (h : ∀ i, |g i w| ≤ |g i v|) :
    ∃ μ : ℝ, |μ| ≤ 1 ∧ w = μ • v := by
  have hd (i j : ℕ) (r : ℝ) : |w j - r * w i| ≤ |v j - r * v i| := by
    have hc : IsClosed {t : ℝ | |w j - t * w i| ≤ |v j - t * v i|} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hs : Set.range (fun t : ℚ => (t : ℝ)) ⊆
        {t : ℝ | |w j - t * w i| ≤ |v j - t * v i|} := by
      rintro _ ⟨t,rfl⟩
      obtain ⟨n,c,hc',he⟩ := hpair i j t
      have hh := h n
      rw [he, he, abs_mul, abs_mul] at hh
      exact le_of_mul_le_mul_left hh (abs_pos.mpr hc'.ne')
    exact closure_minimal hs hc (Rat.denseRange_cast r)
  have hb (i : ℕ) : |w i| ≤ |v i| := by simpa using hd i i 0
  by_cases hz : ∀ i, v i = 0
  · refine ⟨0, by simp, ?_⟩
    ext i
    simpa [hz] using hb i
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  refine ⟨w i / v i, ?_, ?_⟩
  · rw [abs_div]
    exact (div_le_one (abs_pos.mpr hi)).2 (hb i)
  ext j
  have he := hd i j (v j / v i)
  rw [div_mul_cancel₀ _ hi, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at he
  change w j = w i / v i * v j
  rw [he]
  ring

variable {U : Ultrafilter ℕ} {C : Set SeqB} {R M : ℝ} {N L : Seminorm ℝ SeqB}
  {T : C → C} {F : coordHull C → coordHull C} {z : coordHull C}
  {g : ℕ → SeqB →ₗ[ℝ] ℝ} {d : ℕ → ℝ} {P : ℝ → SeqB → ℝ}

theorem segment_scalar (H : TailContext U C R M N L T F z)
    (h : InnerProfile L g d P) (D : RigidityTests g d P) (hp : PairTests g)
    (x y : coordHull C)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → NearBase C z (towards y x t)) :
    ∃ μ : ℝ, |μ| ≤ 1 ∧ (F x : SeqB) - F y = μ • ((x : SeqB) - y) := by
  let S := {v : coordHull C // NearBase C z v}
  let E := fun v : S => (v.val : SeqB)
  let G := fun v : S => (F v.val : SeqB)
  let x' : S := ⟨x, by simpa [towards] using hseg 1 zero_le_one le_rfl⟩
  let y' : S := ⟨y, by simpa [towards] using hseg 0 le_rfl zero_le_one⟩
  have hinj : Function.Injective E := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hs (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      ∃ p : S, E p = towards (E y') (E x') t := by
    have hh : towards (y : SeqB) x t ∈ coordHull C := by
      rw [towards_eq]
      exact H.convexK x.property y.property ht (sub_nonneg.mpr ht') (by ring)
    exact ⟨⟨⟨_, hh⟩, hseg t ht ht'⟩, rfl⟩
  have hA : 0 < radius z / 64 := div_pos H.pos (by norm_num)
  apply scalar_multiple hp
  exact dominate_segment D (E := E) (G := G) (x := x') (y := y') hA hs hinj
    (fun p q => recovered H h p.property q.property)

end FPPc0
end
