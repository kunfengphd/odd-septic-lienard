import AnalyticPicard
import AnalyticAxis
import AnalyticSeptic
import AnalyticEnergy
import SchwarzIntegral
import SchwarzGlobal
import SchwarzLow
import SchwarzJet
import OddJet
import Enclosure
import EnclosureJet
import EnclosureBox
import EnclosureWitness
import EnclosureSeries
import RotorCapture
import RotorFlight
import RotorLow
import RotorHigh

#print axioms Rotor.AnalyticFlow.high_read
#print axioms Rotor.AnalyticFlow.smooth_high
#print axioms Rotor.AnalyticFlow.smooth_highT
#print axioms Rotor.AnalyticFlow.field_C1
#print axioms Rotor.AnalyticFlow.smooth_residual
#print axioms Rotor.AnalyticFlow.small_paths
#print axioms Rotor.AnalyticFlow.value_smooth
#print axioms Rotor.AnalyticFlow.increment_deriv
#print axioms Rotor.AnalyticFlow.Equation.value_eq
#print axioms Rotor.AnalyticFlow.Equation.start
#print axioms Rotor.AnalyticFlow.Equation.deriv
#print axioms Rotor.AnalyticFlow.Equation.scale
#print axioms Rotor.AnalyticFlow.Equation.agree
#print axioms Rotor.AnalyticFlow.Equation.physical
#print axioms Rotor.AnalyticFlow.local_flow
#print axioms Rotor.AnalyticFlow.Segment.unique
#print axioms Rotor.AnalyticFlow.Segment.eval
#print axioms Rotor.AnalyticFlow.Segment.restrict
#print axioms Rotor.AnalyticFlow.along_within
#print axioms Rotor.AnalyticFlow.splice_eq
#print axioms Rotor.AnalyticFlow.Segment.extend
#print axioms Rotor.AnalyticFlow.uniform_box
#print axioms Rotor.AnalyticFlow.zero_segment
#print axioms Rotor.AnalyticFlow.state_zero
#print axioms Rotor.AnalyticFlow.ready_zero
#print axioms Rotor.AnalyticFlow.Good.ready
#print axioms Rotor.AnalyticFlow.shifted
#print axioms Rotor.AnalyticFlow.Ready.advance
#print axioms Rotor.AnalyticFlow.Segment.smooth
#print axioms Rotor.AnalyticFlow.state_analytic
#print axioms Rotor.AnalyticFlow.isOpen_available
#print axioms Rotor.AnalyticFlow.high_zero
#print axioms Rotor.AnalyticFlow.Segment.axis

#print axioms Rotor.AnalyticFlow.Segment.frozen
#print axioms Rotor.AnalyticFlow.Segment.planar
#print axioms Rotor.AnalyticFlow.scaled_mem
#print axioms Rotor.AnalyticFlow.First.persist
#print axioms Rotor.AnalyticFlow.peak_smooth
#print axioms Rotor.AnalyticFlow.first_ordinate
#print axioms Rotor.AnalyticFlow.peak_displacement
#print axioms Rotor.AnalyticFlow.physical_iff
#print axioms Rotor.AnalyticFlow.First.unique
#print axioms Rotor.AnalyticFlow.Graph.unique
#print axioms Rotor.AnalyticFlow.graph_iff
#print axioms Rotor.AnalyticFlow.regular
#print axioms Rotor.AnalyticFlow.domain_open
#print axioms Rotor.AnalyticFlow.displacement_analytic

#print axioms Rotor.AnalyticFlow.Seventh.friction_eq
#print axioms Rotor.AnalyticFlow.Seventh.from_realized
#print axioms Rotor.AnalyticFlow.Seventh.unpack
#print axioms Rotor.AnalyticFlow.Seventh.to_realized
#print axioms Rotor.AnalyticFlow.Seventh.domain_iff
#print axioms Rotor.AnalyticFlow.Seventh.displacement_eq
#print axioms Rotor.AnalyticFlow.Seventh.heightDomain_eq
#print axioms Rotor.AnalyticFlow.Seventh.heightDomain_open
#print axioms Rotor.AnalyticFlow.Seventh.difference_analytic

#print axioms Rotor.AnalyticFlow.PhysicalHit.orientation
#print axioms Rotor.AnalyticFlow.duration_eq
#print axioms Rotor.AnalyticFlow.endpoint_eq
#print axioms Rotor.AnalyticFlow.endpoint_regular
#print axioms Rotor.AnalyticFlow.endpoints
#print axioms Rotor.AnalyticFlow.endpoints_analytic
#print axioms Rotor.AnalyticFlow.energy_eq
#print axioms Rotor.AnalyticFlow.factor_positive
#print axioms Rotor.AnalyticFlow.factor_analytic
#print axioms Rotor.AnalyticFlow.energy_factor
#print axioms Rotor.AnalyticFlow.energy_analytic
#print axioms Rotor.AnalyticFlow.energy_zero_iff
#print axioms Rotor.AnalyticFlow.energy_pos_iff
#print axioms Rotor.AnalyticFlow.energy_neg_iff
#print axioms Rotor.AnalyticFlow.energy_order
#print axioms Rotor.AnalyticFlow.energy_height_order

#print axioms T35.SchwarzIntegral.compare
#print axioms T35.SchwarzIntegral.lower
#print axioms T35.SchwarzIntegral.upper_point
#print axioms T35.SchwarzIntegral.upper
#print axioms T35.SchwarzIntegral.finish
#print axioms T35.SchwarzIntegral.nonneg
#print axioms T35.SchwarzIntegral.extend
#print axioms T35.SchwarzIntegral.lower_point
#print axioms T35.SchwarzIntegral.Branch.integrable
#print axioms T35.SchwarzIntegral.Branch.continuous
#print axioms T35.SchwarzIntegral.Branch.monotone
#print axioms T35.SchwarzIntegral.restrict
#print axioms T35.SchwarzIntegral.Cut.left_q
#print axioms T35.SchwarzIntegral.Cut.right_q
#print axioms T35.SchwarzIntegral.Pair.integrable
#print axioms T35.SchwarzIntegral.Pair.left
#print axioms T35.SchwarzIntegral.Pair.right
#print axioms T35.SchwarzIntegral.Pair.slope
#print axioms T35.SchwarzIntegral.Pair.weighted
#print axioms T35.SchwarzIntegral.Pair.stationary

#print axioms T35.SchwarzGlobal.Profile.cut
#print axioms T35.SchwarzGlobal.profile_of_jet
#print axioms T35.SchwarzGlobal.Section.early
#print axioms T35.SchwarzGlobal.Axis.transfer
#print axioms T35.SchwarzGlobal.Axis.positive
#print axioms T35.SchwarzGlobal.Axis.no_four
#print axioms T35.SchwarzGlobal.marked_root
#print axioms T35.SchwarzGlobal.marked_pair
#print axioms T35.SchwarzGlobal.marked_three
#print axioms T35.SchwarzGlobal.marked_four
#print axioms T35.SchwarzGlobal.choose_marks
#print axioms T35.SchwarzGlobal.Axis.total
#print axioms T35.SchwarzGlobal.total_of_jet

#print axioms T35.SchwarzLow.substitute
#print axioms T35.SchwarzLow.separated
#print axioms T35.SchwarzLow.down_up
#print axioms T35.SchwarzLow.summand_lt
#print axioms T35.SchwarzLow.Side.increase
#print axioms T35.SchwarzLow.positive
#print axioms T35.SchwarzLow.integrable_k

#print axioms T35.SchwarzJet.low_signs
#print axioms T35.SchwarzJet.low_profile
#print axioms T35.SchwarzJet.total

#print axioms Rotor.OddJet.high_derivative
#print axioms Rotor.OddJet.friction_derivative
#print axioms Rotor.OddJet.smooth_T
#print axioms Rotor.OddJet.profile_jet
#print axioms Rotor.OddJet.mixed_T
#print axioms Rotor.OddJet.mixed_third
#print axioms Rotor.OddJet.example_jet
#print axioms Rotor.OddJet.height_derivative
#print axioms Rotor.OddJet.height_continuous
#print axioms Rotor.OddJet.height_zero
#print axioms Rotor.OddJet.total_three

#print axioms Rotor.Enclosure.increment
#print axioms Rotor.Enclosure.tube
#print axioms Rotor.Enclosure.corner_range
#print axioms Rotor.Enclosure.corner_tube
#print axioms Rotor.Enclosure.first_step
#print axioms Rotor.Enclosure.sum_at_target
#print axioms Rotor.Enclosure.sum_continuous
#print axioms Rotor.Enclosure.sum_deriv
#print axioms Rotor.Enclosure.taylor
#print axioms Rotor.Enclosure.corner_quadratic
#print axioms Rotor.Enclosure.corner_endpoint

#print axioms Rotor.Enclosure.Expr.continuous
#print axioms Rotor.Enclosure.Expr.differentiate
#print axioms Rotor.Enclosure.Expr.expansion
#print axioms Rotor.Enclosure.Expr.enclose
#print axioms Rotor.Enclosure.Expr.model_eval
#print axioms Rotor.Enclosure.Expr.horner_eq
#print axioms Rotor.Enclosure.Expr.horner_step
#print axioms Rotor.Enclosure.Expr.corner_order15

#print axioms Rotor.Enclosure.Box.add_ok
#print axioms Rotor.Enclosure.Box.neg_ok
#print axioms Rotor.Enclosure.Box.floor_bounds
#print axioms Rotor.Enclosure.Box.quotient_raw
#print axioms Rotor.Enclosure.Box.quotient_ok
#print axioms Rotor.Enclosure.Box.rational_ok
#print axioms Rotor.Enclosure.Box.hull_left
#print axioms Rotor.Enclosure.Box.hull_right
#print axioms Rotor.Enclosure.Box.segment
#print axioms Rotor.Enclosure.Box.corner_pair
#print axioms Rotor.Enclosure.Box.mul_ok
#print axioms Rotor.Enclosure.Box.accumulate_ok
#print axioms Rotor.Enclosure.Box.convolution_ok
#print axioms Rotor.Enclosure.Box.forcing_input
#print axioms Rotor.Enclosure.Box.horner_ok
#print axioms Rotor.Enclosure.Box.point_ok
#print axioms Rotor.Enclosure.Box.poly_ok
#print axioms Rotor.Enclosure.Box.open_window
#print axioms Rotor.Enclosure.Box.close_window
#print axioms Rotor.Enclosure.Box.strict_ok
#print axioms Rotor.Enclosure.Box.guard
#print axioms Rotor.Enclosure.Box.step_ok

#print axioms Rotor.Enclosure.Witness.values
#print axioms Rotor.Enclosure.Witness.rest_ok
#print axioms Rotor.Enclosure.Witness.endpoint

#print axioms Rotor.Enclosure.Expr.weighted_sum
#print axioms Rotor.Enclosure.Expr.coeff_lie
#print axioms Rotor.Enclosure.Expr.coeff_sub
#print axioms Rotor.Enclosure.Expr.coeff_zero
#print axioms Rotor.Enclosure.Expr.coeff_const
#print axioms Rotor.Enclosure.Expr.coeff_mul
#print axioms Rotor.Enclosure.Expr.coeff_scale
#print axioms Rotor.Enclosure.Expr.transport
#print axioms Rotor.Enclosure.Expr.jet_eq
#print axioms Rotor.Enclosure.Expr.jet_mul
#print axioms Rotor.Enclosure.Expr.jet_step
#print axioms Rotor.Enclosure.Expr.jet_pos
#print axioms Rotor.Enclosure.Expr.jet_vel
#print axioms Rotor.Enclosure.Expr.jet_box
#print axioms Rotor.Enclosure.Expr.series_ok
#print axioms Rotor.Enclosure.Expr.table_ok

#print axioms Rotor.Trap.bounds
#print axioms Rotor.Trap.state_bounds
#print axioms Rotor.Trap.band
#print axioms Rotor.Trap.cross_budget
#print axioms Rotor.Trap.cross
#print axioms Rotor.Trap.shell_polynomial
#print axioms Rotor.Trap.decay
#print axioms Rotor.Trap.passage
#print axioms Rotor.Trap.energy_ac
#print axioms Rotor.Trap.energy_deriv
#print axioms Rotor.Trap.capture

#print axioms Rotor.Trap.papers_boxes
#print axioms Rotor.Trap.displacement
#print axioms Rotor.Trap.clock_bound
#print axioms Rotor.Trap.clock_poly
#print axioms Rotor.Trap.clock_ac
#print axioms Rotor.Trap.clock_rate
#print axioms Rotor.Trap.flight

#print axioms Rotor.Trap.damping_uniform
#print axioms Rotor.Trap.aux_decay
#print axioms Rotor.Trap.aux_ac
#print axioms Rotor.Trap.aux_deriv
#print axioms Rotor.Trap.aux_trap
#print axioms Rotor.Trap.feed_bound
#print axioms Rotor.Trap.feedback
#print axioms Rotor.Trap.System.restrict
#print axioms Rotor.Trap.System.energy
#print axioms Rotor.Trap.System.scalar
#print axioms Rotor.Trap.System.captured
#print axioms Rotor.Trap.Strip.bounds
#print axioms Rotor.Trap.Strip.state_bounds
#print axioms Rotor.Trap.Strip.band
#print axioms Rotor.Trap.Strip.cross_budget
#print axioms Rotor.Trap.Strip.cross
#print axioms Rotor.Trap.Strip.shell_polynomial
#print axioms Rotor.Trap.Strip.decay
#print axioms Rotor.Trap.Strip.barrier
#print axioms Rotor.Trap.Strip.controlled
#print axioms Rotor.Trap.Strip.never_exit
#print axioms Rotor.Trap.Strip.confined
#print axioms Rotor.Trap.Strip.final_turn
#print axioms Rotor.Trap.Leg.duration
#print axioms Rotor.Trap.Ended.mono
#print axioms Rotor.Trap.route_step
#print axioms Rotor.Trap.low_route
#print axioms Rotor.Trap.low_A
#print axioms Rotor.Trap.low_B

#print axioms Rotor.Trap.travel
#print axioms Rotor.Trap.Leg.gap
#print axioms Rotor.Trap.Large.mono
#print axioms Rotor.Trap.separated
#print axioms Rotor.Trap.lower_step
#print axioms Rotor.Trap.large_window
#print axioms Rotor.Trap.high_A
