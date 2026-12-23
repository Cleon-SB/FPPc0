import FPPc0.MathImports
/-!
# Ordered cuts for the extension in Section 4

A tuple is represented by a length and a sequence of cuts. Only the indicated
prefix matters. We may therefore fill the unused entries with zero. The zero
length is negligible for a free ultrafilter and will be handled by a default
length of one in total functions.
-/

open Filter

namespace FPPc0

/-- Insert the first cut before the remaining arguments. -/
def prependCut (i : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => i
  | j + 1 => s j

/-- At fixed length the first cut is the outermost index. -/
def cuts (U : Ultrafilter ℕ) : ℕ → Ultrafilter (ℕ → ℕ)
  | 0 => pure (fun _ => 0)
  | n + 1 => U.bind fun i => (cuts U n).map (prependCut i)

/-- The last limit is over the length itself, with the same ultrafilter. -/
def tuples (U : Ultrafilter ℕ) : Ultrafilter (ℕ × (ℕ → ℕ)) :=
  U.bind fun n => (cuts U n).map (fun s => (n, s))

/-- Equation (4.2) at fixed length, in terms of eventual predicates. -/
theorem cuts_succ_iff (U : Ultrafilter ℕ) (n : ℕ) (p : (ℕ → ℕ) → Prop) :
    (∀ᶠ s in (cuts U (n + 1) : Filter (ℕ → ℕ)), p s) ↔
      ∀ᶠ i in (U : Filter ℕ), ∀ᶠ s in (cuts U n : Filter (ℕ → ℕ)), p (prependCut i s) := by
  rw [cuts]
  rfl

/-- The variable length filter tests eventual statements in the prescribed order. -/
theorem tuples_iff (U : Ultrafilter ℕ) (p : ℕ × (ℕ → ℕ) → Prop) :
    (∀ᶠ a in (tuples U : Filter (ℕ × (ℕ → ℕ))), p a) ↔
      ∀ᶠ n in (U : Filter ℕ), ∀ᶠ s in (cuts U n : Filter (ℕ → ℕ)), p (n, s) :=
  Iff.rfl

variable {U : Ultrafilter ℕ}

/-- Every cut eventually exceeds any prescribed lower bound. -/
theorem cuts_large (hU : (U : Filter ℕ) ≤ atTop) (n b : ℕ) :
    ∀ᶠ s in (cuts U n : Filter (ℕ → ℕ)), ∀ j < n, b ≤ s j := by
  induction n with
  | zero => exact Eventually.of_forall fun _ j hj => False.elim (Nat.not_lt_zero j hj)
  | succ n ih =>
    rw [cuts_succ_iff]
    filter_upwards [(eventually_ge_atTop b).filter_mono hU] with i hi
    filter_upwards [ih] with s hs
    rintro (_ | j) hj
    · exact hi
    · exact hs j (Nat.lt_of_succ_lt_succ hj)

/-- An arbitrary bound depending on an earlier cut can be imposed on every
later cut. There is no monotonicity assumption on m. -/
theorem cuts_separated (hU : (U : Filter ℕ) ≤ atTop) (n : ℕ) (m : ℕ → ℕ) :
    ∀ᶠ s in (cuts U n : Filter (ℕ → ℕ)),
      ∀ j k : ℕ, j < k → k < n → m (s j) < s k := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ k _ hk => False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rw [cuts_succ_iff]
    apply Eventually.of_forall
    intro i
    filter_upwards [ih, cuts_large hU n (m i + 1)] with s hs hb
    intro j k hjk hk
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hjk)
    | succ k =>
      cases j with
      | zero => exact hb k (Nat.lt_of_succ_lt_succ hk)
      | succ j => exact hs j k (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk)

/-- Length used for total maps, agreeing with the actual length for all n > 0. -/
def cutLength (a : ℕ × (ℕ → ℕ)) := max 1 a.1

/-- The extended length is positive even for the dummy zero-length index. -/
theorem cutLength_pos (a : ℕ × (ℕ → ℕ)) : 0 < cutLength a :=
  le_max_left 1 a.1

/-- The bound on all cuts holds at variable length as well. -/
theorem tuples_large (hU : (U : Filter ℕ) ≤ atTop) (b : ℕ) :
    ∀ᶠ a in (tuples U : Filter (ℕ × (ℕ → ℕ))), ∀ j < cutLength a, b ≤ a.2 j := by
  rw [tuples_iff]
  filter_upwards [(eventually_ge_atTop 1).filter_mono hU] with n hn
  simpa only [cutLength, max_eq_right hn] using cuts_large hU n b

end FPPc0
