import FPPc0.MovingCoordinate

/-! # Transferring a distance estimate by a flat profile -/

open Filter
open scoped Topology
noncomputable section
namespace FPPc0

/-- Lemma 6.1. Instead of an output limit, it suffices to have a lower
estimate converging to the threshold. Only the profile at the two families
is used in this statement. -/
theorem flat_transfer {ι : Type} {B : Filter ι} [B.NeBot]
    {P Q : Seminorm ℝ SeqB} {f g : ι → SeqB} {x y : SeqB}
    {A κ : ℝ} {r : ι → ℝ}
    (hl : ∀ u, ‖u‖ ≤ P u)
    (hin : Tendsto (fun i => ‖f i‖) B (𝓝 A))
    (hx : Q x = κ * A)
    (hp : Tendsto (fun i => ‖f i‖) B (𝓝 A) →
      (Tendsto (fun i => P (f i)) B (𝓝 A) ↔ Q x ≤ κ * A))
    (hp' : Tendsto (fun i => ‖g i‖) B (𝓝 A) →
      (Tendsto (fun i => P (g i)) B (𝓝 A) ↔ Q y ≤ κ * A))
    (hne : ∀ i, P (g i) ≤ P (f i)) (hr : Tendsto r B (𝓝 A))
    (hbound : ∀ i, r i ≤ ‖g i‖) : Q y ≤ Q x := by
  have ht := (hp hin).2 hx.le
  have ho := tendsto_of_tendsto_of_tendsto_of_le_of_le hr ht hbound
    (fun i => (hl (g i)).trans (hne i))
  have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le ho ht
    (fun i => hl (g i)) hne
  exact ((hp' ho).1 hv).trans_eq hx.symm


structure TailContext (U : Ultrafilter ℕ) (C : Set SeqB) (R M : ℝ)
    (N L : Seminorm ℝ SeqB) (T : C → C) (F : coordHull C → coordHull C)
    (z : coordHull C) where
  extn : ExtensionData U C R M T F
  convex : Convex ℝ C
  convexK : Convex ℝ (coordHull C)
  null : C ⊆ nullSpace
  low : ∀ p, ‖p‖ ≤ N p
  inner : ∀ p, ‖p‖ ≤ L p
  upper : ∀ p, L p ≤ 2 * ‖p‖
  flat : FlatTest N L
  ne : ∀ x y, N ((F x : SeqB) - F y) ≤ N ((x : SeqB) - (y : SeqB))
  restr : ∀ x : C, (F ⟨x, subset_coordHull C x.property⟩ : SeqB) = T x
  fixed : F z = z
  pos : 0 < radius z
  s : CutIndex → C
  good : GoodFamily U R z s
  j : CutIndex → ℕ
  peak : Tendsto (fun a => |(z : SeqB) (j a)|) (tuples U : Filter _) (𝓝 (radius z))
  vanish : Tendsto (fun a => |(T (s a) : SeqB) (j a)|) (tuples U : Filter _) (𝓝 0)

variable {U : Ultrafilter ℕ} {C : Set SeqB} {R M : ℝ} {N L : Seminorm ℝ SeqB}
  {T : C → C} {F : coordHull C → coordHull C} {z : coordHull C}

def Level (C : Set SeqB) (z x : SeqB) (ρ : ℝ) := ∃ d ∈ C, x = along z d ρ

structure Changed (H : TailContext U C R M N L T F z) (x : coordHull C) (t : ℝ)
    (X : CutIndex → coordHull C) : Prop where
  level : ∀ a, Level C z (X a) t
  approx : Tendsto (fun a => (X a : SeqB) - (cutMean a x + t • ((z : SeqB) - cutMean a z)))
    (tuples U : Filter _) (𝓝 0)
  image : Tendsto (fun a => coords (F (X a))) (tuples U : Filter _) (𝓝 (coords (F x)))
  pin : Tendsto (fun a => |(F (X a) : SeqB) (H.j a) - t * (z : SeqB) (H.j a)|)
    (tuples U : Filter _) (𝓝 0)

theorem change_exists (H : TailContext U C R M N L T F z)
    {x : coordHull C} {ρ t : ℝ} (hx : Level C z x ρ) (hr : ρ ≤ 1)
    (ht : 0 < t) (htρ : t ≤ ρ) (ht1 : t < 1)
    (hb : L ((x : SeqB) - z) ≤ min t (1 - t) * radius z / 2) :
    ∃ X, Changed H x t X := by
  obtain ⟨d, hd, he⟩ := hx
  let X : CutIndex → coordHull C := fun a =>
    ⟨replaceTail z d (H.s a) ρ t, replace_mem H.convexK H.convex (subset_coordHull C)
      z.property hd (H.s a).property ht.le htρ hr⟩
  have ha : Tendsto (fun a => (X a : SeqB) - (cutMean a x + t • ((z : SeqB) - cutMean a z)))
      (tuples U : Filter _) (𝓝 0) := by
    rw [he]
    exact change_error H.extn.free H.good (H.null hd) ρ t
  refine ⟨X, fun a => replace_rep hd (H.s a).property H.convex htρ hr ht1, ha,
    change_image H.extn H.good (H.null hd) (ht.trans_le htρ) ht.le htρ he (fun _ => rfl), ?_⟩
  apply pin_coordinate H.flat H.inner H.extn.free H.good H.peak
    (v := fun a => T (H.s a)) H.vanish ht.le ht1.le hb ha (G := fun a => F (X a))
  · intro a
    rw [← H.restr (H.s a)]
    exact (H.low _).trans (H.ne _ _)
  intro a
  have h := H.ne (X a) z
  rw [H.fixed] at h
  exact (H.low _).trans h


variable {H : TailContext U C R M N L T F z} {x y : coordHull C} {t u : ℝ}
  {X Y : CutIndex → coordHull C}

theorem Changed.input (hx : Changed H x t X) (hy : Changed H y u Y)
    (ht : u ≤ t) (hb : ‖(x : SeqB) - y‖ ≤ (t - u) * radius z) :
    Tendsto (fun a => coords ((X a : SeqB) - Y a)) (tuples U : Filter _)
        (𝓝 (coords ((x : SeqB) - y))) ∧
    Tendsto (fun a => ‖(X a : SeqB) - Y a‖) (tuples U : Filter _) (𝓝 ((t - u) * radius z)) := by
  obtain ⟨hc, hn⟩ := mixed_tail_limit H.extn.free ((x : SeqB) - y) z (t - u)
  rw [abs_of_nonneg (sub_nonneg.mpr ht), max_eq_right hb] at hn
  refine transfer_limits ?_ hc hn
  have he (a : CutIndex) :
      ((X a : SeqB) - Y a) - (cutMean a ((x : SeqB) - y) + (t - u) • ((z : SeqB) - cutMean a z)) =
      ((X a : SeqB) - (cutMean a x + t • ((z : SeqB) - cutMean a z))) -
      ((Y a : SeqB) - (cutMean a y + u • ((z : SeqB) - cutMean a z))) := by
    rw [map_sub]
    module
  simp only [he]
  simpa only [sub_zero] using hx.approx.sub hy.approx

theorem Changed.output (hx : Changed H x t X) (hy : Changed H y u Y) (ht : u ≤ t) :
    Tendsto (fun a => coords ((F (X a) : SeqB) - F (Y a))) (tuples U : Filter _)
        (𝓝 (coords ((F x : SeqB) - F y))) ∧
    Tendsto (fun a => |((F (X a) : SeqB) - F (Y a)) (H.j a)|) (tuples U : Filter _)
      (𝓝 ((t - u) * radius z)) := by
  refine ⟨by simpa only [map_sub] using hx.image.sub hy.image, ?_⟩
  let f := fun a => (F (X a) : SeqB) (H.j a)
  let g := fun a => (F (Y a) : SeqB) (H.j a)
  let b := fun a => (z : SeqB) (H.j a)
  have hf : Tendsto (fun a => f a - t * b a) (tuples U : Filter _) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [sub_zero, Real.norm_eq_abs]
    exact hx.pin
  have hg : Tendsto (fun a => g a - u * b a) (tuples U : Filter _) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [sub_zero, Real.norm_eq_abs]
    exact hy.pin
  have hd : Tendsto (fun a => |f a - g a| - |(t - u)*b a|) (tuples U : Filter _) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun a => abs_abs_sub_abs_le_abs_sub _ _) ?_
    have he (a) : f a - g a - (t - u)*b a = (f a - t*b a) - (g a - u*b a) := by ring
    simp only [he]
    simpa only [sub_zero, abs_zero] using (hf.sub hg).abs
  have hb : Tendsto (fun a => |(t - u)*b a|) (tuples U : Filter _) (𝓝 ((t - u) * radius z)) := by
    simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht)]
    exact H.peak.const_mul _
  have he := hd.add hb
  simp only [sub_add_cancel, zero_add] at he
  exact he

theorem Changed.from_base (hx : Changed H x t X) (ht : t ≤ 1)
    (hb : ‖(x : SeqB) - z‖ ≤ (1 - t) * radius z) :
    Tendsto (fun a => ‖(X a : SeqB) - z‖) (tuples U : Filter _) (𝓝 ((1 - t) * radius z)) := by
  obtain ⟨hc, hn⟩ := mixed_tail_limit H.extn.free ((x : SeqB) - z) z (t-1)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht), max_eq_right hb] at hn
  refine (transfer_limits (f := fun a => (X a : SeqB) - z) ?_ hc hn).2
  have he (a : CutIndex) : ((X a : SeqB) - z) -
      (cutMean a ((x : SeqB) - z) + (t-1) • ((z : SeqB) - cutMean a z)) =
      (X a : SeqB) - (cutMean a x + t • ((z : SeqB) - cutMean a z)) := by
    rw [map_sub]
    module
  simp only [he]
  exact hx.approx


/-- First comparison. The inputs approach the threshold 2 L(x-y). -/
theorem local_inner (H : TailContext U C R M N L T F z)
    {ρ σ : ℝ} (hx : Level C z x ρ) (hy : Level C z y σ)
    (hρ : 5 / 8 ≤ ρ) (hρ' : ρ ≤ 1) (hσ : 5 / 8 ≤ σ) (hσ' : σ ≤ 1)
    (bx : L ((x : SeqB) - z) ≤ 3 * radius z / 16)
    (by' : L ((y : SeqB) - z) ≤ 3 * radius z / 16)
    (bxy : L ((x : SeqB) - y) ≤ radius z / 16) :
    L ((F x : SeqB) - F y) ≤ L ((x : SeqB) - y) := by
  let r := radius z
  let d := L ((x : SeqB) - y)
  let γ := 2*d / r
  let a := 1/2 + γ
  have hr : 0 < r := H.pos
  have hd : 0 ≤ d := (norm_nonneg _).trans (H.inner _)
  have hg : 0 ≤ γ := by unfold γ; positivity
  have hg' : γ ≤ 1/8 := (div_le_iff₀ hr).2 (by unfold r d; linarith)
  have ha : 1/2 ≤ a := le_add_of_nonneg_right hg
  have ha' : a ≤ 5 / 8 := by unfold a; linarith
  have he : (a-1/2) * r = 2*d := by
    unfold a γ
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hr.ne']
  have hs (v : ℝ) (hv : 1/2 ≤ v) (hv' : v ≤ 5 / 8) :
      3 * radius z / 16 ≤ min v (1-v) * radius z / 2 := by
    have hm : (3 : ℝ)/8 ≤ min v (1-v) := le_min (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_right hm H.pos.le]
  obtain ⟨X, hX⟩ := change_exists H hx hρ' (by linarith : 0 < a) (ha'.trans hρ)
    (by linarith) (bx.trans (hs a ha ha'))
  obtain ⟨Y, hY⟩ := change_exists H hy hσ' (by norm_num : (0 : ℝ) < 1/2)
    (by linarith) (by norm_num) (by'.trans (hs _ le_rfl (by norm_num)))
  have hb : ‖(x : SeqB) - y‖ ≤ (a-1/2) * radius z := by
    rw [show (a-1/2) * radius z = 2*d from he]
    exact (H.inner _).trans (by change d ≤ 2*d; linarith)
  obtain ⟨hc, hn⟩ := hX.input hY ha hb
  obtain ⟨hc', hm⟩ := hX.output hY ha
  refine flat_transfer (κ := 1/2) (f := fun i => (X i : SeqB) - Y i)
    (g := fun i => (F (X i) : SeqB) - F (Y i)) H.low hn ?_ ?_ ?_
    (fun i => H.ne (X i) (Y i)) hm ?_
  · change d = 1/2 * ((a-1/2) * r)
    rw [he]
    ring
  · intro hn'
    rw [show (1:ℝ)/2 * ((a-1/2) * radius z) = ((a-1/2) * radius z)/2 by ring]
    exact H.flat hc hn'
  · intro hn'
    rw [show (1:ℝ)/2 * ((a-1/2) * radius z) = ((a-1/2) * radius z)/2 by ring]
    exact H.flat hc' hn'
  intro i
  rw [← Real.norm_eq_abs]
  exact BoundedContinuousFunction.norm_coe_le_norm _ _

end FPPc0
end
