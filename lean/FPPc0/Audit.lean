import FPPc0.Definitions
import FPPc0.ClosedLimits
import FPPc0.CoordinateExtension
import FPPc0.Composition
import FPPc0.MovingCoordinate
import FPPc0.TailContext
import FPPc0.ReturnToDomain
import FPPc0.OuterNorm
import FPPc0.MainTheorem

/-!
# Reproducible audit of the current development

MainStatement is a definition, not a proof. Each theorem below is
checked for axiom dependencies, including transitive dependencies.
-/

#print FPPc0.MainStatement
#print axioms FPPc0.mem_cZero_iff
#print axioms FPPc0.inclusion_norm
#print axioms FPPc0.NearSup.eq_zero_iff
#print axioms FPPc0.coordinatewise_limit_mem
#print axioms FPPc0.coordinatewise_limit_mem_closure
#print axioms FPPc0.coord_limit_bound
#print axioms FPPc0.extension_pair_bound
#print axioms FPPc0.averaged_norm_tendsto
#print axioms FPPc0.extension_from_approximants
#print axioms FPPc0.cuts_succ_iff
#print axioms FPPc0.tuples_iff
#print axioms FPPc0.cuts_large
#print axioms FPPc0.cuts_separated
#print axioms FPPc0.cutLength_pos
#print axioms FPPc0.tuples_large
#print axioms FPPc0.coords_injective
#print axioms FPPc0.meanAt_apply
#print axioms FPPc0.meanAt_mem
#print axioms FPPc0.cutMean_coords
#print axioms FPPc0.mean_error_bound
#print axioms FPPc0.cutMean_null
#print axioms FPPc0.head_tail_choices
#print axioms FPPc0.unique_exception
#print axioms FPPc0.approximation_lemma
#print axioms FPPc0.compact_coordHull
#print axioms FPPc0.subset_coordHull
#print axioms FPPc0.extension_on_coordHull
#print axioms FPPc0.cuts_select
#print axioms FPPc0.cuts_join
#print axioms FPPc0.doubleCuts_iff
#print axioms FPPc0.selection_law
#print axioms FPPc0.mark_mem
#print axioms FPPc0.mark_boundary
#print axioms FPPc0.boundary_le
#print axioms FPPc0.slot_lt
#print axioms FPPc0.slots_increasing
#print axioms FPPc0.mark_gap
#print axioms FPPc0.marked_law
#print axioms FPPc0.dropped_exists
#print axioms FPPc0.mean_dropped
#print axioms FPPc0.ratio_mem
#print axioms FPPc0.boundary_error
#print axioms FPPc0.dropped_marked
#print axioms FPPc0.ordered_pair
#print axioms FPPc0.sampled_bound
#print axioms FPPc0.cutMean_le
#print axioms FPPc0.cutMean_smul
#print axioms FPPc0.cutMean_absorb
#print axioms FPPc0.four_errors
#print axioms FPPc0.good_family
#print axioms FPPc0.hull_limit
#print axioms FPPc0.double_limit
#print axioms FPPc0.build_extension_data
#print axioms FPPc0.comparison_limit
#print axioms FPPc0.fixed_length_limit
#print axioms FPPc0.constant_comparison
#print axioms FPPc0.coordHull_bound
#print axioms FPPc0.uniform_estimate
#print axioms FPPc0.composition_identity
#print axioms FPPc0.towards_eq
#print axioms FPPc0.towards_norm
#print axioms FPPc0.towards_lower
#print axioms FPPc0.segment_descent
#print axioms FPPc0.radius_le
#print axioms FPPc0.radius_nonneg
#print axioms FPPc0.radius_eventually
#print axioms FPPc0.radius_zero_iff
#print axioms FPPc0.nullSpace_closed
#print axioms FPPc0.radius_smul
#print axioms FPPc0.splice_coordinates
#print axioms FPPc0.cutMean_mem_null
#print axioms FPPc0.splice_lower
#print axioms FPPc0.splice_upper
#print axioms FPPc0.splice_limit
#print axioms FPPc0.mixed_tail_limit
#print axioms FPPc0.small_coordinates
#print axioms FPPc0.transfer_limits
#print axioms FPPc0.cut_error
#print axioms FPPc0.distance_limits
#print axioms FPPc0.distance_to_set
#print axioms FPPc0.distance_in_norm
#print axioms FPPc0.intersection_null
#print axioms FPPc0.replace_rep
#print axioms FPPc0.replace_mem
#print axioms FPPc0.null_error
#print axioms FPPc0.change_error
#print axioms FPPc0.change_image
#print axioms FPPc0.radius_frequent
#print axioms FPPc0.moving_choice
#print axioms FPPc0.scalar_pin
#print axioms FPPc0.pin_limit
#print axioms FPPc0.small_splice
#print axioms FPPc0.pin_coordinate
#print axioms FPPc0.flat_transfer
#print axioms FPPc0.change_exists
#print axioms FPPc0.Changed.input
#print axioms FPPc0.Changed.output
#print axioms FPPc0.Changed.from_base
#print axioms FPPc0.local_inner
#print axioms FPPc0.high_change
#print axioms FPPc0.second_families
#print axioms FPPc0.recovered
#print axioms FPPc0.convex_hull_coords
#print axioms FPPc0.build_tail_context
#print axioms FPPc0.one_step
#print axioms FPPc0.telescope_real
#print axioms FPPc0.dominate_segment
#print axioms FPPc0.scalar_multiple
#print axioms FPPc0.segment_scalar
#print axioms FPPc0.near_step
#print axioms FPPc0.near_ray
#print axioms FPPc0.near_chord
#print axioms FPPc0.towards_mem
#print axioms FPPc0.chord_bound
#print axioms FPPc0.fix_towards
#print axioms FPPc0.fixed_closed
#print axioms FPPc0.return_to_domain
#print axioms FPPc0.Weights.value_le
#print axioms FPPc0.Weights.base_le
#print axioms FPPc0.Weights.term_le
#print axioms FPPc0.Weights.lower
#print axioms FPPc0.Weights.upper
#print axioms FPPc0.Weights.limit
#print axioms FPPc0.coord_lower
#print axioms FPPc0.ultra_norm
#print axioms FPPc0.Weights.mono
#print axioms FPPc0.Weights.sublevels
#print axioms FPPc0.Weights.trunc_limit
#print axioms FPPc0.gap_pos
#print axioms FPPc0.gap_half
#print axioms FPPc0.exp_grows
#print axioms FPPc0.gap_tends
#print axioms FPPc0.isolate_gap
#print axioms FPPc0.raw_bound
#print axioms FPPc0.test_bound
#print axioms FPPc0.test_coord
#print axioms FPPc0.tests_repeat
#print axioms FPPc0.tests_pairs
#print axioms FPPc0.inner_upper
#print axioms FPPc0.inner_profile
#print axioms FPPc0.rigidity_tests
#print axioms FPPc0.signed_bound
#print axioms FPPc0.signed_coord
#print axioms FPPc0.signed_norming
#print axioms FPPc0.budget_pos
#print axioms FPPc0.factor_bounds
#print axioms FPPc0.cost_bound
#print axioms FPPc0.outer_upper
#print axioms FPPc0.outer_flat
#print axioms FPPc0.finite_deficit
#print axioms FPPc0.diametral_net
#print axioms FPPc0.low_displacement
#print axioms FPPc0.normal_structure
#print axioms FPPc0.coord_inter
#print axioms FPPc0.minimal_domain
#print axioms FPPc0.centers_convex
#print axioms FPPc0.centers_compact
#print axioms FPPc0.invariant_centers
#print axioms FPPc0.compact_fixed
#print axioms FPPc0.compact_fixed_subtype
#print axioms FPPc0.null_domain_fpp
#print axioms FPPc0.renorm_bounds
#print axioms FPPc0.renorm_fpp
#print axioms FPPc0.main_theorem

#print FPPc0.NearSup
#print FPPc0.NonexpansiveOn
#print FPPc0.HasFPP
#print FPPc0.main_theorem

/- A direct restatement bypassing all the project's abbreviations and predicates. -/
example : ∀ η : ℝ, 0 < η →
    ∃ N : Seminorm ℝ (ZeroAtInftyContinuousMap ℕ ℝ),
      (∀ x, ‖x‖ ≤ N x ∧ N x ≤ (1 + η) * ‖x‖) ∧
      ∀ C : Set (ZeroAtInftyContinuousMap ℕ ℝ),
        C.Nonempty → Bornology.IsBounded C → IsClosed C → Convex ℝ C →
        ∀ T : C → C, (∀ x y : C, N ((T x).val - (T y).val) ≤ N (x.val - y.val)) →
          ∃ x : C, T x = x :=
  FPPc0.main_theorem
