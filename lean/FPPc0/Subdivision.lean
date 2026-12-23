import FPPc0.TailContext

/-! # Isolating one functional by integer subdivisions -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

/-- Separation of scales at infinitely many copies of each test. -/
def Isolates (d : ℕ → ℝ) (g : ℕ → SeqB →ₗ[ℝ] ℝ) : Prop :=
  ∀ (j : ℕ) (A B ε : ℝ), 0 < A → 0 ≤ B → 0 < ε →
    ∃ k m : ℕ, g k = g j ∧ 0 < m ∧
      d k * (m * A) ≤ ε ∧
      (∀ i < k, B ≤ d i * (m * A)) ∧
      ∀ i > k, d i * B ≤ d k * ε

structure RigidityTests (g : ℕ → SeqB →ₗ[ℝ] ℝ) (d : ℕ → ℝ) (P : ℝ → SeqB → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  bound : ∀ i v, |g i v| ≤ ‖v‖
  major : ∀ {A : ℝ} {v : SeqB} {b : ℝ}, 0 ≤ b →
    (∀ i, d i * (|g i v| - d i * A) ≤ b) → P A v ≤ b
  isolate : Isolates d g

variable {g : ℕ → SeqB →ₗ[ℝ] ℝ} {d : ℕ → ℝ} {P : ℝ → SeqB → ℝ}

/-- A single subinterval estimate without a separate homogeneity lemma for P. -/
theorem one_step (D : RigidityTests g d P) {h u v : SeqB}
    {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) {k m : ℕ} (hm : 0 < m)
    (hs : d k * (m * A) ≤ ε) (hb : ∀ i < k, ‖h‖ ≤ d i * (m * A))
    (ha : ∀ i > k, d i * ‖h‖ ≤ d k * ε)
    (hu : (m : ℝ) • u = h)
    (hv : d k * |g k v| ≤ (d k) ^ 2 * A + P A u) :
    (m : ℝ) * |g k v| ≤ |g k h| + 2*ε := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd := D.pos k
  have heq (i : ℕ) : (m : ℝ) * |g i u| = |g i h| := by
    rw [← hu, map_smul, smul_eq_mul, abs_mul, abs_of_pos hm']
  have hP : P A u ≤ d k * (|g k h| + ε) / m := by
    refine D.major (by positivity) ?_
    intro i
    rw [le_div_iff₀ hm']
    have hi := D.pos i
    have haux : d i * (|g i u| - d i * A) * m =
        d i * (|g i h| - d i * (m * A)) := by rw [← heq]; ring
    rw [haux]
    rcases lt_trichotomy i k with h | h | hij
    · exact (mul_nonpos_of_nonneg_of_nonpos hi.le
        (sub_nonpos.mpr ((D.bound i _).trans (hb i h)))).trans (by positivity)
    · subst i
      apply mul_le_mul_of_nonneg_left _ hd.le
      exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right he.le)
    · have hl := mul_le_mul_of_nonneg_left
        ((sub_le_self (|g i h|) (show 0 ≤ d i * (m * A) by positivity)).trans
          (D.bound i _)) hi.le
      exact hl.trans ((ha i hij).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (abs_nonneg _)) hd.le))
  apply le_of_mul_le_mul_left _ hd
  have hh := mul_le_mul_of_nonneg_left hs hd.le
  have hh' := (le_div_iff₀ hm').mp hP
  have hh'' := mul_le_mul_of_nonneg_right hv hm'.le
  linarith

/-- Telescoping in the range needs no continuity of the map. -/
theorem telescope_real (f : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (B : ℝ)
    (hs : ∀ i < m, (m : ℝ) * |f (i + 1) - f i| ≤ B) : |f m - f 0| ≤ B := by
  have he (i : ℕ) (hi : i ≤ m) : (m : ℝ) * |f i - f 0| ≤ i * B := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hl := abs_add_le (f (i + 1) - f i) (f i - f 0)
      rw [sub_add_sub_cancel] at hl
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((i:ℝ) * B)]
      refine (mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ m)).trans ?_
      rw [mul_add]
      exact add_le_add (hs i hi) (ih (by omega))
  exact le_of_mul_le_mul_left (he m le_rfl) (by positivity : (0 : ℝ) < m)

/-- Domination along one segment. alpha need not have any algebraic structure. -/
theorem dominate_segment (D : RigidityTests g d P) {α : Type}
    {E G : α → SeqB} {A : ℝ} (hA : 0 < A) {x y : α}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ p : α, E p = towards (E y) (E x) t)
    (hinj : Function.Injective E)
    (hineq : ∀ p q : α, ∀ k, d k * |g k (G p - G q)| ≤
      (d k) ^ 2 * A + P A (E p - E q)) (j : ℕ) :
    |g j (G x - G y)| ≤ |g j (E x - E y)| := by
  by_contra! h
  let ε := (|g j (G x - G y)| - |g j (E x - E y)|) / 3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨k, m, hk, hm, hs, hb, ha⟩ := D.isolate j A ‖E x - E y‖ ε hA (norm_nonneg _) he
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have sel (i : ℕ) : ∃ p, i ≤ m → E p = towards (E y) (E x) (i / (m : ℝ)) := by
    by_cases hi : i ≤ m
    · obtain ⟨p, hp⟩ := hseg (i / (m : ℝ)) (by positivity) ((div_le_one hm').2
        (by exact_mod_cast hi))
      exact ⟨p, fun _ => hp⟩
    exact ⟨x, fun hh => (hi hh).elim⟩
  choose p hp using sel
  have h0 : p 0 = y := hinj (by simpa [towards] using hp 0 (Nat.zero_le m))
  have h1 : p m = x := hinj (by simpa [towards, hm'.ne'] using hp m le_rfl)
  let f := fun i => g k (G (p i))
  have heach (i : ℕ) (hi : i < m) :
      (m : ℝ) * |f (i + 1) - f i| ≤ |g k (E x - E y)| + 2*ε := by
    unfold f
    rw [← map_sub]
    refine one_step D hA he hm hs hb ha ?_ (hineq (p (i + 1)) (p i) k)
    rw [hp _ hi, hp _ hi.le, towards, towards, add_sub_add_left_eq_sub,
      ← sub_smul, smul_smul, Nat.cast_succ, ← sub_div, add_sub_cancel_left,
      mul_one_div_cancel hm'.ne', one_smul]
  have ht := telescope_real f m hm _ heach
  unfold f at ht
  rw [h0, h1, ← map_sub, hk] at ht
  unfold ε at ht
  linarith

end FPPc0
end
