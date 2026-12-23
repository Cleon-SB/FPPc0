import FPPc0.Subdivision
import FPPc0.WeightedNorm
/-! # Lacunary weights and exact subdivision counts -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

def gapWeight (k : ℕ) : ℝ := 1 / 2^((k+1)^2)
def parts (k : ℕ) : ℕ := 2^(k*(k+1))

theorem gap_pos (k : ℕ) : 0 < gapWeight k := by unfold gapWeight; positivity

theorem gap_half (k : ℕ) : gapWeight k ≤ 1/2 := by
  unfold gapWeight
  apply one_div_le_one_div_of_le (by norm_num)
  simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 1 ≤ (k+1)^2 by exact Nat.one_le_pow _ _ (by omega)))

theorem exp_grows : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem gap_tends : Tendsto gapWeight atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop (exp_grows.comp (Filter.tendsto_atTop_mono
    (show ∀ k : ℕ, k ≤ (k+1)^2 by intro k; nlinarith) tendsto_id))

theorem isolate_gap {g : ℕ → SeqB →ₗ[ℝ] ℝ} (hg : ∀ j n, ∃ k ≥ n, g k = g j) :
    Isolates gapWeight g := by
  intro j A B ε hA hB he
  have hu (x : ℝ) : Tendsto (fun k : ℕ => x / 2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop exp_grows
  obtain ⟨n, hn⟩ := eventually_atTop.1
    (((hu A).eventually_lt_const he).and (((hu B).eventually_lt_const he).and
       (exp_grows.eventually (eventually_ge_atTop (B/A)))))
  obtain ⟨k, hk, hkj⟩ := hg j n
  obtain ⟨h₁, h₂, h₃⟩ := hn k hk
  have hp : (0:ℝ) < 2^k := by positivity
  refine ⟨k, parts k, hkj, by unfold parts; positivity, ?_, ?_, ?_⟩
  · unfold gapWeight parts
    push_cast
    rw [show (k+1)^2 = k*(k+1)+(k+1) by ring, pow_add]
    calc
      _ = A / 2^(k+1) := by field_simp
      _ ≤ A / 2^k := div_le_div_of_nonneg_left hA.le hp
        (pow_le_pow_right₀ (by norm_num) (by omega))
      _ ≤ _ := h₁.le
  · intro i hi
    have hpow : (2:ℝ)^((i+1)^2) ≤ 2^(k^2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hi 2)
    have hl : B ≤ (2:ℝ)^k * A := (div_le_iff₀ hA).mp h₃
    unfold gapWeight parts
    push_cast
    rw [show k*(k+1) = k^2 + k by ring, pow_add, one_div, le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ 2^((i+1)^2) * ((2:ℝ)^k * A) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ 2^(k^2) * ((2:ℝ)^k * A) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  intro i hi
  have hpow : (2:ℝ)^((k+1)^2) * 2^k ≤ 2^((i+1)^2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hb := (div_lt_iff₀ hp).mp h₂
  unfold gapWeight
  rw [one_div, one_div, inv_mul_eq_div, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hb.le (by positivity)).trans
    (by rw [mul_assoc, mul_comm ((2:ℝ)^k)]; exact mul_le_mul_of_nonneg_left hpow he.le)

end FPPc0
end
