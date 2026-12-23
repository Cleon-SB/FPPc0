import FPPc0.LocalComparison

/-! # The second comparison at one positive level -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

variable {U : Ultrafilter ℕ} {C : Set SeqB} {R M : ℝ} {N L : Seminorm ℝ SeqB}
  {T : C → C} {F : coordHull C → coordHull C} {z : coordHull C}

def NearBase (C : Set SeqB) (z v : SeqB) : Prop :=
  (∃ ρ : ℝ, 1-1/512 ≤ ρ ∧ ρ ≤ 1 ∧ Level C z v ρ) ∧ ‖v - z‖ ≤ radius z / 256

/-- The two high levels admit further changes at every fixed outer index. -/
theorem high_change (H : TailContext U C R M N L T F z)
    {x : coordHull C} (hx : NearBase C z x)
    {t : ℝ} (ht : 61 / 64 ≤ t) (ht' : t ≤ 31 / 32) :
    ∃ X, Changed H x t X ∧
    ∀ᶠ a in (tuples U : Filter _), L ((X a : SeqB) - z) ≤ 3 * radius z / 16 := by
  obtain ⟨⟨ρ, hρ, hρ', hx⟩, hb⟩ := hx
  have hr := H.pos
  have hlo := mul_le_mul_of_nonneg_right (show (1:ℝ)/32 ≤ 1 - t by linarith) hr.le
  have hhi := mul_le_mul_of_nonneg_right (show 1 - t ≤ (3:ℝ)/64 by linarith) hr.le
  have hs : L ((x : SeqB) - z) ≤ min t (1 - t) * radius z / 2 := by
    rw [min_eq_right (by linarith : 1 - t ≤ t)]
    linarith [H.upper ((x : SeqB) - z)]
  obtain ⟨X, hX⟩ := change_exists H hx hρ' (by linarith : 0 < t)
    (by linarith) (by linarith) hs
  refine ⟨X, hX, ?_⟩
  have hn := hX.from_base (by linarith) (by linarith)
  filter_upwards [hn.eventually_lt_const (show (1 - t) * radius z < 3 * radius z / 32 by
    linarith)] with a ha
  linarith [H.upper ((X a : SeqB) - z)]

/-- The input/output families for Proposition 6.3. -/
theorem second_families (H : TailContext U C R M N L T F z)
    {x y : coordHull C} (hx : NearBase C z x) (hy : NearBase C z y) :
    ∃ f g : CutIndex → SeqB,
      Tendsto (fun a => coords (f a)) (tuples U : Filter _) (𝓝 (coords ((x : SeqB) - y))) ∧
      Tendsto (fun a => ‖f a‖) (tuples U : Filter _) (𝓝 (radius z / 64)) ∧
      Tendsto (fun a => coords (g a)) (tuples U : Filter _) (𝓝 (coords ((F x : SeqB) - F y))) ∧
      Tendsto (fun a => |g a (H.j a)|) (tuples U : Filter _) (𝓝 (radius z / 64)) ∧
      ∀ᶠ a in (tuples U : Filter _), L (g a) ≤ L (f a) := by
  obtain ⟨X, hX, hX'⟩ := high_change H hx (by norm_num : (61:ℝ)/64 ≤ 31 / 32) le_rfl
  obtain ⟨Y, hY, hY'⟩ := high_change H hy le_rfl (by norm_num)
  have hr := H.pos
  have he : (31 / 32 - 61 / 64) * radius z = radius z / 64 := by ring
  have hd : ‖(x : SeqB) - y‖ ≤ (31 / 32 - 61 / 64) * radius z := by
    have h := dist_triangle (x : SeqB) z (y : SeqB)
    rw [dist_comm (z : SeqB) (y : SeqB)] at h
    simp only [dist_eq_norm] at h
    linarith [hx.2, hy.2]
  obtain ⟨hc, hn⟩ := hX.input hY (by norm_num) hd
  obtain ⟨ho, hm⟩ := hX.output hY (by norm_num)
  rw [he] at hn hm
  refine ⟨_, _, hc, hn, ho, hm, ?_⟩
  filter_upwards [hX', hY', hn.eventually_lt_const (show radius z / 64 < radius z / 32 by
    linarith)] with a ha hb hc'
  apply local_inner H (hX.level a) (hY.level a) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha hb
  linarith [H.upper ((X a : SeqB) - Y a)]

/-- The only analytic inputs from the inner profile needed by the comparison. -/
structure InnerProfile (L : Seminorm ℝ SeqB) (g : ℕ → SeqB →ₗ[ℝ] ℝ)
    (d : ℕ → ℝ) (P : ℝ → SeqB → ℝ) : Prop where
  positive : ∀ k, 0 < d k
  small : ∀ k, d k ≤ 1
  lower : ∀ k v, (1 - (d k)^2) * ‖v‖ + d k * |g k v| ≤ L v
  coord : ∀ {ι : Type} {B : Filter ι} {f : ι → SeqB} {x : SeqB},
    Tendsto (fun i => coords (f i)) B (𝓝 (coords x)) →
    ∀ k, Tendsto (fun i => g k (f i)) B (𝓝 (g k x))
  profile : ∀ {ι : Type} {B : Filter ι} [B.NeBot] {f : ι → SeqB} {x : SeqB} {A : ℝ},
    Tendsto (fun i => coords (f i)) B (𝓝 (coords x)) →
    Tendsto (fun i => ‖f i‖) B (𝓝 A) → Tendsto (fun i => L (f i)) B (𝓝 (A + P A x))

theorem recovered (H : TailContext U C R M N L T F z)
    {g : ℕ → SeqB →ₗ[ℝ] ℝ} {d : ℕ → ℝ} {P : ℝ → SeqB → ℝ}
    (h : InnerProfile L g d P) {x y : coordHull C}
    (hx : NearBase C z x) (hy : NearBase C z y) (k : ℕ) :
    d k * |g k ((F x : SeqB) - F y)| ≤ (d k)^2 * (radius z / 64) +
      P (radius z / 64) ((x : SeqB) - y) := by
  obtain ⟨f, u, hc, hn, ho, hm, hne⟩ := second_families H hx hy
  have h₁ := h.profile hc hn
  have h₂ := (hm.const_mul (1 - (d k)^2)).add (((h.coord ho k).abs).const_mul (d k))
  have hd : 0 ≤ 1 - (d k)^2 := by nlinarith [h.positive k, h.small k]
  have he : (1 - (d k)^2) * (radius z / 64) + d k * |g k ((F x : SeqB) - F y)| ≤
      radius z / 64 + P (radius z / 64) ((x : SeqB) - y) := by
    refine le_of_tendsto_of_tendsto h₂ h₁ ?_
    unfold Filter.EventuallyLE
    filter_upwards [hne] with a ha
    have hb : |u a (H.j a)| ≤ ‖u a‖ := by
      rw [← Real.norm_eq_abs]
      exact (u a).norm_coe_le_norm _
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hb hd) _).trans
      ((h.lower k (u a)).trans ha)
  linarith

end FPPc0
end
