import OddAxis
import OddAxisBarrier
import OddAxisDomain
import OddBifurcation
import OddCandidates
import OddCharts
import OddCycles
import OddDirection
import OddEquality
import OddFirstReturn
import OddFold
import OddFoldCurve
import OddGain
import OddGlobal
import OddIsolation
import OddJoin
import OddLowSign
import OddMain
import OddMax
import OddNegative
import OddOrbit
import OddOrders
import OddOrigin
import OddPeriodic
import OddPhase
import OddPrefix
import OddRealized
import OddRightOrder
import OddRoots
import OddRootsCases
import OddRootsChange
import OddRootsCount
import OddRootsHeight
import OddRootsLow
import OddRootsParity
import OddRootsPositive
import OddRootsTail
import OddRotateBase
import OddRotateEnd
import OddRotateFlow
import OddRotateSign
import OddSection
import OddTwo
import OddVariation

#print axioms Rotor.OddAxis.reverse_segment
#print axioms Rotor.OddAxis.inverse_flow
#print axioms Rotor.OddAxis.field_nonzero
#print axioms Rotor.OddAxis.forward_eq
#print axioms Rotor.OddAxis.return_eq
#print axioms Rotor.OddAxis.path_smooth
#print axioms Rotor.OddAxis.recover_diff
#print axioms Rotor.OddAxis.restoration
#print axioms Rotor.OddAxis.recover_time
#print axioms Rotor.OddAxis.tangent
#print axioms Rotor.OddAxis.tangent_ne
#print axioms Rotor.OddAxis.oriented
#print axioms Rotor.OddAxis.W_ne
#print axioms Rotor.OddAxis.W_init
#print axioms Rotor.OddAxis.W_pos
#print axioms Rotor.OddAxis.velocity_regular
#print axioms Rotor.OddAxis.slice
#print axioms Rotor.OddAxis.first_regular
#print axioms Rotor.OddAxis.regular
#print axioms Rotor.OddAxis.axis
#print axioms Rotor.OddBarrier.reverse_apply
#print axioms Rotor.OddBarrier.field_C1
#print axioms Rotor.OddBarrier.SolvesAt.vector
#print axioms Rotor.OddBarrier.solvesAt_of_vector
#print axioms Rotor.OddBarrier.SolvesAt.shift
#print axioms Rotor.OddBarrier.within_vector
#print axioms Rotor.OddBarrier.inverse_ordinate
#print axioms Rotor.OddBarrier.reverse_at
#print axioms Rotor.OddBarrier.Excursion.reverse
#print axioms Rotor.OddBarrier.Run.velocity
#print axioms Rotor.OddBarrier.Run.le_peak
#print axioms Rotor.OddBarrier.Excursion.le_peak
#print axioms Rotor.OddBarrier.Run.disjoint
#print axioms Rotor.OddBarrier.Excursion.barrier
#print axioms Rotor.OddBarrier.Run.falling
#print axioms Rotor.OddBarrier.Run.bounds
#print axioms Rotor.OddBarrier.negative_speed
#print axioms Rotor.OddBarrier.Run.restrict
#print axioms Rotor.OddBarrier.Run.deadline
#print axioms Rotor.OddBarrier.uniform_step
#print axioms Rotor.OddBarrier.joined
#print axioms Rotor.OddBarrier.run_of_no_arrival
#print axioms Rotor.OddBarrier.finite_arrival
#print axioms Rotor.OddBarrier.Excursion.higher_arrives
#print axioms Rotor.OddBarrier.Excursion.higher_both
#print axioms Rotor.OddOrbit.first_contact
#print axioms Rotor.OddOrbit.live_of_shots
#print axioms Rotor.OddOrbit.live.higher
#print axioms Rotor.OddOrbit.live_open
#print axioms Rotor.OddOrbit.live_interval
#print axioms Rotor.OddOrbit.live_axis
#print axioms Rotor.OddRotate.pair_and_exclusion
#print axioms Rotor.OddRotate.positive_fold
#print axioms Rotor.OddOrbit.candidate_open
#print axioms Rotor.OddOrbit.candidate_connected
#print axioms Rotor.OddOrbit.live.velocity_eq
#print axioms Rotor.OddOrbit.live.ratio_eq
#print axioms Rotor.OddOrbit.live.candidate_of_before
#print axioms Rotor.OddOrbit.live.candidate
#print axioms Rotor.OddOrbit.candidate.low
#print axioms Rotor.OddOrbit.candidate.prefix
#print axioms Rotor.OddOrbit.live.candidate_of_prefix
#print axioms Rotor.OddOrbit.candidate.prefix_deriv
#print axioms Rotor.OddOrbit.marks_live
#print axioms Rotor.OddOrbit.prefix_total
#print axioms Rotor.OddOrbit.Excursion.ordinate_anti
#print axioms Rotor.OddOrbit.reverseTime_eq
#print axioms Rotor.OddOrbit.graph_at
#print axioms Rotor.OddOrbit.ordinate_interior
#print axioms Rotor.OddOrbit.reverse_inside
#print axioms Rotor.OddOrbit.closed_time_graph
#print axioms Rotor.OddOrbit.TimeFamily.graph
#print axioms Rotor.OddOrbit.peak_ordinate
#print axioms Rotor.OddOrbit.height_at_peak
#print axioms Rotor.OddOrbit.TimeFamily.atPeak
#print axioms Rotor.OddOrbit.TimeFamily.peak
#print axioms Rotor.OddOrbit.TimeFamily.implicit_time
#print axioms Rotor.OddOrbit.TimeFamily.graph_smooth
#print axioms Rotor.OddOrbit.TimeFamily.chart
#print axioms Rotor.OddOrbit.continuous_selection
#print axioms Rotor.OddOrbit.side_equations
#print axioms Rotor.OddOrbit.levels_of_graph
#print axioms Rotor.OddOrbit.patch_time
#print axioms Rotor.OddOrbit.Excursion.monotone_parts
#print axioms Rotor.OddOrbit.Excursion.crossings
#print axioms Rotor.OddOrbit.monotone_selector
#print axioms Rotor.OddOrbit.Moving.times
#print axioms Rotor.OddOrbit.Moving.continuous
#print axioms Rotor.OddOrbit.Moving.endpoint
#print axioms Rotor.OddOrbit.Excursion.peak_positive
#print axioms Rotor.OddOrbit.Excursion.at_axis
#print axioms Rotor.OddOrbit.Moving.patches
#print axioms Rotor.OddOrbit.straddles_excursion
#print axioms Rotor.OddOrbit.Moving.family
#print axioms Rotor.OddOrbit.Moving.levels
#print axioms Rotor.OddOrbit.Moving.branches
#print axioms Rotor.OddOrbit.Orbit.section_spec
#print axioms Rotor.OddOrbit.Orbit.positive_order
#print axioms Rotor.OddOrbit.cycle_image
#print axioms Rotor.OddOrbit.cycle_count
#print axioms Rotor.OddOrbit.distinct_cycles
#print axioms Rotor.OddOrbit.Admissible.cycles
#print axioms Rotor.OddOrbit.Admissible.cycle_zero
#print axioms Rotor.OddOrbit.Admissible.no_cycles
#print axioms Rotor.OddOrbit.global_cycles
#print axioms Rotor.OddRotate.direction
#print axioms Rotor.OddRotate.max_graph
#print axioms Rotor.OddOrbit.before_second_valley
#print axioms Rotor.OddOrbit.candidate.nonpositive_crest
#print axioms Rotor.OddOrbit.candidate.nonpositive_crest_deriv
#print axioms Rotor.OddOrbit.nonpositive_crest_bound
#print axioms Rotor.OddOrbit.nonpositive_crest_cycles
#print axioms Rotor.OddOrbit.equality_case
#print axioms Rotor.OddOrbit.starts_open
#print axioms Rotor.OddOrbit.returnDomain_open
#print axioms Rotor.OddOrbit.Right.at_zero
#print axioms Rotor.OddOrbit.solution_C1
#print axioms Rotor.OddOrbit.join_solutions
#print axioms Rotor.OddOrbit.return_path
#print axioms Rotor.OddOrbit.right_until
#print axioms Rotor.OddOrbit.FirstReturn.actual
#print axioms Rotor.OddOrbit.first_return_iff
#print axioms Rotor.OddOrbit.FirstReturn.not_later
#print axioms Rotor.OddOrbit.FirstReturn.unique
#print axioms Rotor.OddOrbit.FirstReturn.displacement
#print axioms Rotor.OddOrbit.first_return_germ
#print axioms Rotor.OddOrbit.physical_order
#print axioms Rotor.OddRotate.W_sign
#print axioms Rotor.OddRotate.transverse
#print axioms Rotor.OddRotate.monotone
#print axioms Rotor.OddRotate.joint
#print axioms Rotor.OddRotate.local_graph
#print axioms Rotor.OddRotate.nondegenerate
#print axioms Rotor.OddRotate.implicit_second
#print axioms Rotor.OddRotate.graph_second
#print axioms Rotor.OddRotate.quadratic_fold
#print axioms Rotor.OddRotate.exists_quadratic_fold
#print axioms Rotor.OddGain.phi_cont
#print axioms Rotor.OddGain.phi_zero
#print axioms Rotor.OddGain.gain
#print axioms Rotor.OddGain.descending
#print axioms Rotor.OddGain.ascending
#print axioms Rotor.OddGain.initial
#print axioms Rotor.OddGain.gain_of_before
#print axioms Rotor.OddGain.integrable
#print axioms Rotor.OddGain.single_valley
#print axioms Rotor.OddGain.low
#print axioms Rotor.OddGain.one
#print axioms Rotor.OddOrbit.cap_le
#print axioms Rotor.OddOrbit.admissible_cons
#print axioms Rotor.OddOrbit.Admissible.energy_bound
#print axioms Rotor.OddOrbit.Admissible.peak_count
#print axioms Rotor.OddOrbit.Admissible.return_count
#print axioms Rotor.OddOrbit.Admissible.order_at_cycle
#print axioms Rotor.OddOrbit.global_return
#print axioms Rotor.OddOrbit.degree_eleven
#print axioms Rotor.OddOrbit.Orbit.compact
#print axioms Rotor.OddOrbit.Admissible.finite_orbits
#print axioms Rotor.OddOrbit.Admissible.limit_cycle
#print axioms Rotor.OddOrbit.glue
#print axioms Rotor.OddOrbit.live.variation
#print axioms Rotor.OddOrbit.k₂_continuous
#print axioms Rotor.OddOrbit.live.transport_of_germ
#print axioms Rotor.OddLowSign.product_deriv
#print axioms Rotor.OddLowSign.log_transfer
#print axioms Rotor.OddLowSign.terminal
#print axioms Rotor.OddLowSign.truncated
#print axioms Rotor.OddLowSign.low_positive
#print axioms Rotor.OddLowSign.two_pairs_positive
#print axioms Rotor.OddOrbit.transformed_eq
#print axioms Rotor.OddOrbit.shape_eq
#print axioms Rotor.OddOrbit.original
#print axioms Rotor.OddOrbit.original_orbit
#print axioms Rotor.OddOrbit.physical_multiplicity
#print axioms Rotor.OddOrbit.main
#print axioms Rotor.OddRotate.max_pairs
#print axioms Rotor.OddOrbit.three_regime
#print axioms Rotor.OddOrbit.negative_bound
#print axioms Rotor.OddOrbit.force_smooth
#print axioms Rotor.OddOrbit.force_zero
#print axioms Rotor.OddOrbit.phi_smooth
#print axioms Rotor.OddOrbit.phi_derivative
#print axioms Rotor.OddOrbit.k_derivative
#print axioms Rotor.OddOrbit.k₁_derivative
#print axioms Rotor.OddOrbit.phi_at_right
#print axioms Rotor.OddOrbit.y_strict_derivative
#print axioms Rotor.OddOrbit.arc_derivative
#print axioms Rotor.OddOrbit.arc_second
#print axioms Rotor.OddOrbit.peak_second
#print axioms Rotor.OddOrbit.peak_shape
#print axioms Rotor.OddOrbit.no_upward_return
#print axioms Rotor.OddOrbit.peak_signs
#print axioms Rotor.OddOrbit.continuous_inverse_on_compact
#print axioms Rotor.OddOrbit.closed_graph
#print axioms Rotor.OddOrbit.ClosedGraph.unique_peak
#print axioms Rotor.OddOrbit.weight_bound
#print axioms Rotor.OddOrbit.order_step
#print axioms Rotor.OddOrbit.order_weight
#print axioms Rotor.OddOrbit.orders_eq_marks
#print axioms Rotor.OddOrbit.orders_le
#print axioms Rotor.OddRoots.eval_analytic
#print axioms Rotor.OddRoots.tail_order
#print axioms Rotor.OddRoots.tail_order_lower
#print axioms Rotor.OddRoots.derivatives_at_zero
#print axioms Rotor.OddRoots.origin_order
#print axioms Rotor.OddOrbit.force_factored
#print axioms Rotor.OddOrbit.field_C1
#print axioms Rotor.OddOrbit.high_odd
#print axioms Rotor.OddOrbit.force_odd
#print axioms Rotor.OddOrbit.SolvesAt.central
#print axioms Rotor.OddOrbit.SolvesAt.vector
#print axioms Rotor.OddOrbit.solvesAt_of_vector
#print axioms Rotor.OddOrbit.local_unique
#print axioms Rotor.OddOrbit.global_unique
#print axioms Rotor.OddOrbit.time_shift
#print axioms Rotor.OddOrbit.aligned
#print axioms Rotor.OddOrbit.same_image
#print axioms Rotor.OddOrbit.Orbit.common
#print axioms Rotor.OddOrbit.next_zero
#print axioms Rotor.OddOrbit.adjacent
#print axioms Rotor.OddOrbit.force_match
#print axioms Rotor.OddOrbit.Orbit.crossing
#print axioms Rotor.OddOrbit.alternate_anti
#print axioms Rotor.OddOrbit.alternate_on
#print axioms Rotor.OddOrbit.SolvesAt.anti_shift
#print axioms Rotor.OddOrbit.solves_periodic
#print axioms Rotor.OddOrbit.within_vector
#print axioms Rotor.OddOrbit.solve_at_join
#print axioms Rotor.OddOrbit.extended_solution
#print axioms Rotor.OddOrbit.alternate_zero_iff
#print axioms Rotor.OddOrbit.Right.close_details
#print axioms Rotor.OddOrbit.Right.close_section
#print axioms Rotor.OddOrbit.Right.close
#print axioms Rotor.OddOrbit.Right.top
#print axioms Rotor.OddOrbit.Right.bottom
#print axioms Rotor.OddOrbit.zero_iff_matched
#print axioms Rotor.OddOrbit.Orbit.hits
#print axioms Rotor.OddOrbit.orbit_bijection
#print axioms Rotor.OddOrbit.orbit_card
#print axioms Rotor.OddOrbit.live.near
#print axioms Rotor.OddOrbit.live.hits
#print axioms Rotor.OddOrbit.live.path
#print axioms Rotor.OddOrbit.live.ode
#print axioms Rotor.OddOrbit.live.smooth
#print axioms Rotor.OddOrbit.live.excursion
#print axioms Rotor.OddOrbit.live.moving
#print axioms Rotor.OddOrbit.phi_zero
#print axioms Rotor.OddOrbit.live.axis
#print axioms Rotor.OddOrbit.live.levels
#print axioms Rotor.OddOrbit.live.branches
#print axioms Rotor.OddPrefix.gain
#print axioms Rotor.OddPrefix.product
#print axioms Rotor.OddPrefix.negative
#print axioms Rotor.OddPrefix.positive_side
#print axioms Rotor.OddPrefix.split
#print axioms Rotor.OddPrefix.positive
#print axioms Rotor.OddOrbit.SolvesAt.shift
#print axioms Rotor.OddOrbit.initial_peak
#print axioms Rotor.OddOrbit.contacts
#print axioms Rotor.OddOrbit.Excursion.contacts
#print axioms Rotor.OddOrbit.Excursion.realized
#print axioms Rotor.OddOrbit.Excursion.times
#print axioms Rotor.OddOrbit.Excursion.path
#print axioms Rotor.OddOrbit.Excursion.energy_zero
#print axioms Rotor.OddOrbit.Right.iff_live
#print axioms Rotor.OddOrbit.live.α_pos
#print axioms Rotor.OddOrbit.live.β_pos
#print axioms Rotor.OddOrbit.live.α_analytic
#print axioms Rotor.OddOrbit.live.β_analytic
#print axioms Rotor.OddOrbit.live.α_deriv
#print axioms Rotor.OddOrbit.live.β_deriv
#print axioms Rotor.OddOrbit.strict_of_live
#print axioms Rotor.OddOrbit.α_strict
#print axioms Rotor.OddOrbit.β_strict
#print axioms Rotor.OddOrbit.live.right
#print axioms Rotor.OddOrbit.Right.ordered
#print axioms Rotor.OddOrbit.Right.unique
#print axioms Rotor.OddOrbit.right_next
#print axioms Rotor.OddOrbit.next_strict
#print axioms Rotor.OddOrbit.live.next
#print axioms Rotor.OddOrbit.live.start
#print axioms Rotor.OddOrbit.starts_eq_range
#print axioms Rotor.OddRoots.eval_poly
#print axioms Rotor.OddRoots.eval_two
#print axioms Rotor.OddRoots.low_coeff
#print axioms Rotor.OddRoots.degree
#print axioms Rotor.OddRoots.leading_witness
#print axioms Rotor.OddRoots.at_zero
#print axioms Rotor.OddRoots.two_degree
#print axioms Rotor.OddRoots.strictly
#print axioms Rotor.OddRoots.q_large
#print axioms Rotor.OddRoots.grow
#print axioms Rotor.OddRoots.profile
#print axioms Rotor.OddRoots.cross
#print axioms Rotor.OddRoots.roll
#print axioms Rotor.OddRoots.up
#print axioms Rotor.OddRoots.down
#print axioms Rotor.OddRoots.same_sign
#print axioms Rotor.OddRoots.Profile.before
#print axioms Rotor.OddRoots.Profile.after
#print axioms Rotor.OddRoots.Profile.valley
#print axioms Rotor.OddRoots.Profile.three
#print axioms Rotor.OddRoots.Profile.one
#print axioms Rotor.OddRoots.Profile.two
#print axioms Rotor.OddRoots.Profile.classify
#print axioms Rotor.OddRoots.classify_tail
#print axioms Rotor.OddRoots.square_order
#print axioms Rotor.OddRoots.origin_square_order
#print axioms Rotor.OddRoots.twice_order
#print axioms Rotor.OddRoots.force_order_scaled
#print axioms Rotor.OddRoots.force_order
#print axioms Rotor.OddRoots.force_origin_order
#print axioms Rotor.OddRoots.k_order
#print axioms Rotor.OddRoots.height_order
#print axioms Rotor.OddRoots.fifth_coordinates
#print axioms Rotor.OddOrbit.loss
#print axioms Rotor.OddOrbit.loss_open
#print axioms Rotor.OddOrbit.loss_connected
#print axioms Rotor.OddOrbit.live.loss_of_zero
#print axioms Rotor.OddOrbit.hasLoss.up
#print axioms Rotor.OddOrbit.two_by_loss
#print axioms Rotor.OddOrbit.nonnegative_bound
#print axioms Rotor.OddRoots.height_down
#print axioms Rotor.OddRoots.height_up
#print axioms Rotor.OddRoots.height_tail
#print axioms Rotor.OddRoots.rise_join
#print axioms Rotor.OddRoots.fall_join
#print axioms Rotor.OddRoots.Three.intervals
#print axioms Rotor.OddRoots.negative_intervals
#print axioms Rotor.OddRoots.Pair.upper_derivative
#print axioms Rotor.OddRoots.positive_intervals
#print axioms Rotor.OddRoots.Valley.prefix_negative
#print axioms Rotor.OddRoots.FourIntervals.prefix_negative
#print axioms Rotor.OddRoots.negative_dispatch
#print axioms Rotor.OddRoots.reversed_terminal
#print axioms Rotor.OddRoots.negative_weight
#print axioms Rotor.OddRoots.lower_panel
#print axioms Rotor.OddRoots.before_turn
#print axioms Rotor.OddRoots.after_turn
#print axioms Rotor.OddRoots.analytic_T
#print axioms Rotor.OddRoots.analytic_P
#print axioms Rotor.OddRoots.One.odd_order
#print axioms Rotor.OddRoots.One.flat_order
#print axioms Rotor.OddRoots.simple_order
#print axioms Rotor.OddRoots.contact_order
#print axioms Rotor.OddRoots.flat_crossing
#print axioms Rotor.OddRoots.fifth_identity
#print axioms Rotor.OddRoots.fifth_example
#print axioms Rotor.OddRoots.PositiveProfile.first_slope
#print axioms Rotor.OddRoots.PositiveProfile.rise
#print axioms Rotor.OddRoots.PositiveProfile.middle
#print axioms Rotor.OddRoots.PositiveProfile.pair
#print axioms Rotor.OddRoots.PositiveProfile.after
#print axioms Rotor.OddRoots.PositiveProfile.single
#print axioms Rotor.OddRoots.PositiveProfile.classify
#print axioms Rotor.OddRoots.classify_nonneg
#print axioms Rotor.OddRoots.all_cases
#print axioms Rotor.OddRoots.high_eq
#print axioms Rotor.OddRoots.vanishing
#print axioms Rotor.OddRoots.start
#print axioms Rotor.OddRoots.start_pos
#print axioms Rotor.OddRoots.tail_signs
#print axioms Rotor.OddRoots.top_positive
#print axioms Rotor.OddRoots.below_degree
#print axioms Rotor.OddRoots.leading_positive
#print axioms Rotor.OddOrbit.orthant_empty
#print axioms Rotor.OddRotate.analytic_data
#print axioms Rotor.OddRotate.end_ordinate
#print axioms Rotor.OddRotate.end_gap
#print axioms Rotor.OddRotate.solves
#print axioms Rotor.OddRotate.local_family
#print axioms Rotor.OddRotate.dforce
#print axioms Rotor.OddRotate.varies
#print axioms Rotor.OddRotate.variation
#print axioms Rotor.OddRotate.determinant
#print axioms Rotor.OddRotate.W_turn
#print axioms Rotor.OddRotate.split_sign
#print axioms Rotor.OddOrbit.live.energy_analytic
#print axioms Rotor.OddOrbit.live.gap_analytic
#print axioms Rotor.OddOrbit.live.germ
#print axioms Rotor.OddOrbit.live.hit_analytic
#print axioms Rotor.OddOrbit.next_analytic
#print axioms Rotor.OddOrbit.return_analytic
#print axioms Rotor.OddOrbit.live.zero
#print axioms Rotor.OddOrbit.to_regular
#print axioms Rotor.OddOrbit.live.return_test
#print axioms Rotor.OddOrbit.live.return_weight
#print axioms Rotor.OddOrbit.matched
#print axioms Rotor.OddOrbit.mark_image
#print axioms Rotor.OddOrbit.mark_count
#print axioms Rotor.OddOrbit.live.return_order
#print axioms Rotor.OddOrbit.order_count
#print axioms Rotor.OddOrbit.pair_exhausts
#print axioms Rotor.OddOrbit.bound_two
#print axioms Rotor.OddOrbit.live.return_zero_of_energy
#print axioms Rotor.OddOrbit.zeroth_mark
#print axioms Rotor.OddOrbit.two_cycles
#print axioms Rotor.OddOrbit.energy_cycle
#print axioms Rotor.OddOrbit.single_double
#print axioms Rotor.OddOrbit.stationary_unique_peak
#print axioms Rotor.OddOrbit.stationary_nondegenerate
#print axioms Rotor.OddVariation.scalar_jet
#print axioms Rotor.OddVariation.pull
#print axioms Rotor.OddVariation.upper_laws
#print axioms Rotor.OddVariation.lower_of_panel
#print axioms Rotor.OddVariation.side_of_branch
#print axioms Rotor.OddVariation.trace_at
#print axioms Rotor.OddVariation.upper_regular
#print axioms Rotor.OddVariation.weighted_pair
#print axioms Rotor.OddVariation.upper_data
