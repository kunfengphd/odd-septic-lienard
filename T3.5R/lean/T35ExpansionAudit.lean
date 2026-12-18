import D2Moments
import D3Branch
import D3Expansion
import D3Global
import D3Next
import D3Threshold
import DivideAnalytic
import DivideSlot
import DoubleChart
import DoubleUnique
import DriftEquation
import DriftEstimate
import DriftLaw
import DriftLimit
import DriftPath
import EdgeData
import EdgeDerivative
import EdgeHolder
import EdgeNine
import EdgeNineCore
import EdgeNineLaw
import EdgeNineResult
import EdgeOptimal
import EdgeTheorem
import JointDet
import JointEven
import JointFold
import JointHessian
import JointJet
import JointModel
import JointPositive
import JointSaddle
import JointUniform
import MBranchChart
import MBranchExpansion
import MBranchSensitivity
import MBranchSeries
import MCorrection
import MCorrectionCompact
import MCorrectionPhysical
import MCorrectionRay
import MCorrectionTilt
import MCorrectionTrack
import MCorrectionValues
import MGradBase
import MGradBeam
import MGradFormula
import MGradHeight
import MGradPositive
import MGradWeight
import MMean
import MMoment
import MMomentBranch
import MMomentContinuation
import MMomentCritical
import MMomentForms
import MMomentInterp
import MMomentLead
import MMomentLocal
import MMomentRayleigh
import MMomentThree
import MMomentWeighted
import MScale
import MScaleAlgebra
import MScaleJet
import MScaleSize
import MomentChart
import SepticSaddle
import TurnApproach
import TurnBalance
import TurnBounds
import TurnChain
import TurnCompare
import TurnConvex
import TurnEndpoint
import TurnFamily
import TurnFold
import TurnNormalize
import TurnPassage
import TurnResponse
import TurnSample
import TurnScale
import TurnTail
import TurnTest
import TurnTheorem
import TurnUniversal
import TurnWall
import VarAxis
import VarBridge
import VarEnergy
import VarPicard
import WLeadABC
import WLeadAppendix
import WLeadAsymptotics
import WLeadBoundary
import WLeadBranches
import WLeadChart
import WLeadCompact
import WLeadCompactLaw
import WLeadCubic
import WLeadCycle
import WLeadDecreasing
import WLeadDrift
import WLeadDriftBranches
import WLeadDriftFive
import WLeadEven
import WLeadJoint
import WLeadLam
import WLeadLimit
import WLeadOrbit
import WLeadParam
import WLeadParity
import WLeadPatch
import WLeadPolar
import WLeadPolarIntegral
import WLeadPolarRadial
import WLeadQuadratic
import WLeadScale
import WLeadSmooth
import WLeadStationary
import WLeadTail
import WLeadTest
import WLeadTilt
import WLeadWork
import WNormalize

#print axioms Rotor.MGrad.Germ.tendsto
#print axioms Rotor.MGrad.Germ.unique
#print axioms Rotor.MGrad.constraints
#print axioms Rotor.MGrad.appendix_D2
#print axioms Rotor.WLead.origin_args
#print axioms Rotor.WLead.weak_lead
#print axioms Rotor.WLead.origin_regular
#print axioms Rotor.WLead.scaled_stationary
#print axioms Rotor.WLead.continuation
#print axioms Rotor.WLead.two_terms
#print axioms Rotor.WLead.slope_derivative
#print axioms Rotor.WLead.refined_D3
#print axioms Rotor.WLead.Profile.edge
#print axioms Rotor.WLead.edge_data
#print axioms Rotor.WLead.appendix_D3
#print axioms Rotor.WLead.add_term
#print axioms Rotor.WLead.power_zero
#print axioms Rotor.WLead.tail_derivative
#print axioms Rotor.WLead.weakSection_derivative
#print axioms Rotor.WLead.Profile.correction_eq
#print axioms Rotor.WLead.Bstar_spec
#print axioms Rotor.WLead.Bstar_right
#print axioms Rotor.WLead.identify
#print axioms Rotor.WLead.scaled_frontier
#print axioms Rotor.Divide.factor
#print axioms Rotor.Divide.analytic
#print axioms Rotor.Divide.cut_le
#print axioms Rotor.Divide.slot_le
#print axioms Rotor.Divide.step_sub
#print axioms Rotor.Divide.telescope
#print axioms Rotor.Divide.positive
#print axioms Rotor.DoubleChart.slope_smooth
#print axioms Rotor.DoubleChart.solve
#print axioms Rotor.DoubleChart.envelope
#print axioms Rotor.DoubleChart.implicit_slope
#print axioms Rotor.DoubleChart.branch
#print axioms Rotor.DoubleChart.local_unique
#print axioms Rotor.Drift.Law.identity
#print axioms Rotor.Drift.Law.rate
#print axioms Rotor.Drift.Law.residual_rate
#print axioms Rotor.Drift.Law.initial
#print axioms Rotor.Drift.small_error
#print axioms Rotor.Drift.convergence
#print axioms Rotor.Drift.Law.one_side
#print axioms Rotor.Drift.Law.limit
#print axioms Rotor.Drift.Shape.eq_force
#print axioms Rotor.Drift.Shape.admissible
#print axioms Rotor.Drift.Shape.nearby
#print axioms Rotor.Drift.Shape.time_cont
#print axioms Rotor.Drift.Shape.path_cont
#print axioms Rotor.Drift.Shape.ode
#print axioms Rotor.Drift.Shape.at_zero
#print axioms Rotor.Drift.Shape.at_one
#print axioms Rotor.Edge.coordinate_cont
#print axioms Rotor.Edge.coordinate_off
#print axioms Rotor.Edge.coordinate_on
#print axioms Rotor.Edge.coordinate_inv
#print axioms Rotor.Edge.axis_inv
#print axioms Rotor.Edge.coordinate_limit
#print axioms Rotor.Edge.axis_limit
#print axioms Rotor.Edge.Data.zero
#print axioms Rotor.Edge.Data.local_model
#print axioms Rotor.Edge.Data.local_slope
#print axioms Rotor.Edge.Data.deriv_zero
#print axioms Rotor.Edge.axis_deriv
#print axioms Rotor.Edge.coordinate_deriv
#print axioms Rotor.Edge.model_deriv
#print axioms Rotor.Edge.inside_identity
#print axioms Rotor.Edge.Data.deriv_near
#print axioms Rotor.Edge.Data.response_near
#print axioms Rotor.Edge.Data.response_left
#print axioms Rotor.Edge.Data.slope_analytic
#print axioms Rotor.Edge.Data.response_analytic
#print axioms Rotor.Edge.Data.contDiff
#print axioms Rotor.Edge.power_gap
#print axioms Rotor.Edge.coordinate_holder
#print axioms Rotor.Edge.Data.holder
#print axioms Rotor.Edge.analytic_estimate
#print axioms Rotor.Edge.Data.expansion
#print axioms Rotor.Edge.Data.value_expansion
#print axioms Rotor.Ninth.third
#print axioms Rotor.Ninth.coefficients
#print axioms Rotor.Ninth.polynomial
#print axioms Rotor.Ninth.cubic
#print axioms Rotor.Ninth.cubed
#print axioms Rotor.Ninth.point_sq
#print axioms Rotor.Ninth.ceiling_eq
#print axioms Rotor.Ninth.factor_cubic
#print axioms Rotor.Ninth.minimum
#print axioms Rotor.Ninth.frontier_bound
#print axioms Rotor.Ninth.explicit_bound
#print axioms Rotor.Ninth.threshold_spec
#print axioms Rotor.Ninth.threshold_bound
#print axioms Rotor.Ninth.constant_bounds
#print axioms Rotor.Ninth.from_profile
#print axioms Rotor.Ninth.inactive_universal
#print axioms Rotor.Ninth.active_universal
#print axioms Rotor.Ninth.root_limit
#print axioms Rotor.Ninth.value_limit
#print axioms Rotor.Ninth.derivative_limit
#print axioms Rotor.Ninth.ray_classification
#print axioms Rotor.Ninth.kappa_four
#print axioms Rotor.Ninth.classification
#print axioms Rotor.Ninth.two_rays
#print axioms Rotor.Edge.Data.slope_negative
#print axioms Rotor.Edge.Data.no_point_bound
#print axioms Rotor.Edge.Data.optimal
#print axioms Rotor.Edge.Data.no_second
#print axioms Rotor.Edge.Data.regularity
#print axioms Rotor.Joint.Germ.rest_cont
#print axioms Rotor.Joint.det_algebra
#print axioms Rotor.Joint.Germ.determinant
#print axioms Rotor.Joint.Germ.det_neg
#print axioms Rotor.Joint.Germ.entries
#print axioms Rotor.Joint.even_term
#print axioms Rotor.Joint.fourth
#print axioms Rotor.DoubleChart.joint
#print axioms Rotor.Joint.curve_cont
#print axioms Rotor.Joint.germ_line
#print axioms Rotor.Joint.Germ.expand
#print axioms Rotor.Joint.Germ.mean_window
#print axioms Rotor.Joint.Germ.A_window
#print axioms Rotor.Joint.line_zero
#print axioms Rotor.Joint.line_derivative
#print axioms Rotor.Joint.along
#print axioms Rotor.Joint.second_eq
#print axioms Rotor.Joint.second_cont
#print axioms Rotor.Joint.quadratic
#print axioms Rotor.Joint.split_second
#print axioms Rotor.Joint.symmetry
#print axioms Rotor.Joint.exists_germ
#print axioms Rotor.Joint.Window.positive
#print axioms Rotor.Joint.chart_diagram
#print axioms Rotor.Joint.Scale.change_model
#print axioms Rotor.Joint.Window.transfer
#print axioms Rotor.Joint.weak_saddle
#print axioms Rotor.Joint.near_valid
#print axioms Rotor.Joint.uniform_window
#print axioms Rotor.MBranch.curvature
#print axioms Rotor.MBranch.chart
#print axioms Rotor.MBranch.fullPair
#print axioms Rotor.MBranch.estimate
#print axioms Rotor.MBranch.square_root
#print axioms Rotor.MBranch.simple
#print axioms Rotor.MBranch.simple_pair
#print axioms Rotor.MBranch.first
#print axioms Rotor.MBranch.second
#print axioms Rotor.MBranch.morse
#print axioms Rotor.MBranch.inverse
#print axioms Rotor.Correction.shift
#print axioms Rotor.Drift.Compact.fixedC
#print axioms Rotor.Drift.Compact.exactC
#print axioms Rotor.Drift.Compact.correctedC
#print axioms Rotor.Drift.Seventh.physicalB
#print axioms Rotor.Drift.Seventh.weak_domain
#print axioms Rotor.Drift.Seventh.physicalC
#print axioms Rotor.Correction.even2
#print axioms Rotor.Correction.directional
#print axioms Rotor.Correction.ray
#print axioms Rotor.Drift.Tilt.fixedC
#print axioms Rotor.Drift.Tilt.shiftC
#print axioms Rotor.Drift.Tilt.exactC
#print axioms Rotor.Drift.Tilt.correctedC
#print axioms Rotor.Drift.Tilt.negative_second
#print axioms Rotor.Drift.Tilt.det_coefficient
#print axioms Rotor.Drift.Tilt.det_negative
#print axioms Rotor.Drift.Tilt.det_expansion
#print axioms Rotor.Drift.expansion
#print axioms Rotor.Drift.Expansion.bigO
#print axioms Rotor.Drift.Expansion.strength
#print axioms Rotor.Drift.Expansion.negative
#print axioms Rotor.Drift.law_limit
#print axioms Rotor.Drift.Seventh.fixedC
#print axioms Rotor.Drift.Seventh.coefficient_negative
#print axioms Rotor.Drift.Seventh.correctedC
#print axioms Rotor.Drift.Seventh.fixedB
#print axioms Rotor.Drift.Seventh.correctedB
#print axioms Rotor.Drift.Fifth.fixedC
#print axioms Rotor.Drift.Fifth.correctedC
#print axioms Rotor.MGrad.varies
#print axioms Rotor.MGrad.Family.variation
#print axioms Rotor.MGrad.Family.law
#print axioms Rotor.MGrad.Family.endpoint
#print axioms Rotor.MGrad.Family.gap
#print axioms Rotor.MGrad.friction_base
#print axioms Rotor.MGrad.initial_ray
#print axioms Rotor.MGrad.beam_base
#print axioms Rotor.MGrad.beam_ode
#print axioms Rotor.MGrad.ray_smooth
#print axioms Rotor.MGrad.beam_family
#print axioms Rotor.MGrad.beam_durations
#print axioms Rotor.MGrad.beam_derivative
#print axioms Rotor.MGrad.beam_integral
#print axioms Rotor.MGrad.height_family
#print axioms Rotor.MGrad.durations
#print axioms Rotor.MGrad.factor_end
#print axioms Rotor.MGrad.stationary_integral
#print axioms Rotor.MGrad.c_integral
#print axioms Rotor.MGrad.beam_turn
#print axioms Rotor.MGrad.beam_transverse
#print axioms Rotor.MGrad.span
#print axioms Rotor.MGrad.Z_cont
#print axioms Rotor.MGrad.Z_bounds
#print axioms Rotor.MGrad.drift_cont
#print axioms Rotor.MGrad.factor_cont
#print axioms Rotor.MGrad.weight_cont
#print axioms Rotor.MGrad.weight_pos
#print axioms Rotor.MGrad.factor_deriv
#print axioms Rotor.MGrad.integral_law
#print axioms Rotor.Joint.mean_first
#print axioms Rotor.Joint.mean_peak
#print axioms Rotor.Joint.mean
#print axioms Rotor.MMoment.as_matrix
#print axioms Rotor.MMoment.Positive.conclusions
#print axioms Rotor.MMoment.from_integrals
#print axioms Rotor.MMoment.extend_integrals
#print axioms Rotor.WLead.origin_domain
#print axioms Rotor.WLead.branch_lift
#print axioms Rotor.WLead.branch_combine
#print axioms Rotor.WLead.abc_smooth
#print axioms Rotor.WLead.abc_limit
#print axioms Rotor.WLead.abc_factor
#print axioms Rotor.WLead.abc_branches
#print axioms Rotor.WLead.analytic_three
#print axioms Rotor.WLead.scalePower_pos
#print axioms Rotor.WLead.zStar_pos
#print axioms Rotor.WLead.zStar_pow
#print axioms Rotor.WLead.kappa_pos
#print axioms Rotor.WLead.lead_d
#print axioms Rotor.WLead.leadZ_d
#print axioms Rotor.WLead.lead_critical
#print axioms Rotor.WLead.zStar_three
#print axioms Rotor.WLead.kappa_three
#print axioms Rotor.WLead.zStar_four
#print axioms Rotor.WLead.kappa_four
#print axioms Rotor.MMoment.form_posDef
#print axioms Rotor.MMoment.form_power
#print axioms Rotor.MMoment.form_scale
#print axioms Rotor.MMoment.form_slack
#print axioms Rotor.MMoment.value_some
#print axioms Rotor.MMoment.integral_positive
#print axioms Rotor.MMoment.form_integral
#print axioms Rotor.WLead.first_step
#print axioms Rotor.WLead.first_nonneg
#print axioms Rotor.WLead.first_pos
#print axioms Rotor.WLead.second_nonneg
#print axioms Rotor.WLead.second_pos
#print axioms Rotor.WLead.second_dominates
#print axioms Rotor.WLead.remainder_nonneg
#print axioms Rotor.WLead.remainder_pos
#print axioms Rotor.WLead.factor_remainder
#print axioms Rotor.WLead.quadratic_at_nodes
#print axioms Rotor.WLead.quadratic_unique
#print axioms Rotor.WLead.quadratic_zero_pos
#print axioms Rotor.WLead.remainder_diff
#print axioms Rotor.WLead.nodes_d
#print axioms Rotor.WLead.node_derivative
#print axioms Rotor.WLead.F_z
#print axioms Rotor.WLead.F_zz
#print axioms Rotor.WLead.F_beta
#print axioms Rotor.WLead.derivatives
#print axioms Rotor.WLead.nondegenerate
#print axioms Rotor.MMoment.uniform_single
#print axioms Rotor.MMoment.uniform_slack
#print axioms Rotor.MMoment.local_form
#print axioms Rotor.MMoment.single_pos
#print axioms Rotor.MMoment.single_slack_pos
#print axioms Rotor.MMoment.form_smul
#print axioms Rotor.MMoment.ratio_smul
#print axioms Rotor.MMoment.Positive.ratio_lt
#print axioms Rotor.MMoment.unit_vec
#print axioms Rotor.MMoment.sphere_ne
#print axioms Rotor.MMoment.Positive.greatest
#print axioms Rotor.MMoment.Positive.max_lt
#print axioms Rotor.MMoment.extend_ne
#print axioms Rotor.MMoment.form_extend
#print axioms Rotor.MMoment.Positive.max_mono
#print axioms Rotor.MMoment.Positive.entry_pos
#print axioms Rotor.MMoment.Positive.last
#print axioms Rotor.WLead.abc_signs
#print axioms Rotor.WLead.abc_eq
#print axioms Rotor.WLead.abc_roots
#print axioms Rotor.WLead.abc_node_derivative
#print axioms Rotor.WLead.abc_at_nodes
#print axioms Rotor.WLead.abc_simple
#print axioms Rotor.MMoment.ArcData.mass
#print axioms Rotor.MMoment.ArcData.weighted
#print axioms Rotor.MMoment.data_integral
#print axioms Rotor.MMoment.ArcData.slack_integral
#print axioms Rotor.MMoment.ArcData.positive
#print axioms Rotor.Joint.scale_of_domain
#print axioms Rotor.Joint.active_domain
#print axioms Rotor.Joint.compact_scale
#print axioms Rotor.Joint.physical
#print axioms Rotor.Joint.Scale.physical
#print axioms Rotor.Joint.positive_critical
#print axioms Rotor.Joint.averaged_minimum
#print axioms Rotor.Joint.normalized_coordinates
#print axioms Rotor.Joint.analytic_lift
#print axioms Rotor.Joint.lift_second
#print axioms Rotor.Joint.lift_strength
#print axioms Rotor.Joint.conversion
#print axioms Rotor.Joint.lower
#print axioms Rotor.Joint.size
#print axioms Rotor.Joint.effective
#print axioms Rotor.MGrad.beam_zero
#print axioms Rotor.MGrad.beam_live
#print axioms Rotor.MGrad.zero_height
#print axioms Rotor.MGrad.zero_linear
#print axioms Rotor.MGrad.arc
#print axioms Rotor.MGrad.germ_slope
#print axioms Rotor.Joint.PhysicalGraph.canonical
#print axioms Rotor.Joint.theorem_seven
#print axioms Rotor.Joint.Signs.near
#print axioms Rotor.Joint.open_saddle
#print axioms Rotor.Turn.entry_bound
#print axioms Rotor.Turn.Exit.bound
#print axioms Rotor.Turn.displacement
#print axioms Rotor.Turn.inversion
#print axioms Rotor.Turn.leading
#print axioms Rotor.Turn.barrier
#print axioms Rotor.Turn.decrease
#print axioms Rotor.Turn.Arc.Bpos
#print axioms Rotor.Turn.Arc.rpos
#print axioms Rotor.Turn.Arc.left_bound
#print axioms Rotor.Turn.Arc.zero_bound
#print axioms Rotor.Turn.Neutral.chain
#print axioms Rotor.Turn.Arc.difference
#print axioms Rotor.Turn.Arc.compare
#print axioms Rotor.Turn.reciprocal
#print axioms Rotor.Turn.Sweep.convex
#print axioms Rotor.Turn.secants
#print axioms Rotor.Turn.Transit.profile
#print axioms Rotor.Turn.Transit.error
#print axioms Rotor.Turn.Transit.expansion
#print axioms Rotor.Turn.endpoint
#print axioms Rotor.Turn.scale_pos
#print axioms Rotor.Turn.scale_cube
#print axioms Rotor.Turn.lengths
#print axioms Rotor.Turn.Profile.grow
#print axioms Rotor.Turn.Profile.approx
#print axioms Rotor.Turn.Profile.arcs
#print axioms Rotor.Turn.Configuration.partial_limit
#print axioms Rotor.Turn.Configuration.derivative
#print axioms Rotor.Turn.Configuration.joint
#print axioms Rotor.Turn.joint_expansion
#print axioms Rotor.Turn.Local.normalize
#print axioms Rotor.Turn.Passage.prepare
#print axioms Rotor.Turn.Passage.exit
#print axioms Rotor.Turn.Passage.primitive_eq
#print axioms Rotor.Turn.Passage.exit_lower
#print axioms Rotor.Turn.convex_trace
#print axioms Rotor.Turn.d_trace
#print axioms Rotor.Turn.Response.pointwise
#print axioms Rotor.Turn.Response.derivative
#print axioms Rotor.Turn.Sample.third
#print axioms Rotor.Turn.Sample.polynomial
#print axioms Rotor.Turn.Sample.upper
#print axioms Rotor.Turn.Sample.negative
#print axioms Rotor.Turn.Sample.cycles
#print axioms Rotor.Turn.mean
#print axioms Rotor.Turn.rescale_closed
#print axioms Rotor.Turn.rescale_open
#print axioms Rotor.Turn.Local.sample
#print axioms Rotor.Turn.Local.slope_loss
#print axioms Rotor.Turn.Arc.excess_cont
#print axioms Rotor.Turn.Arc.excess_d
#print axioms Rotor.Turn.Arc.increases
#print axioms Rotor.Turn.Arc.lower
#print axioms Rotor.Turn.Arc.quad
#print axioms Rotor.Turn.Arc.tail
#print axioms Rotor.Turn.arrive_at_negative
#print axioms Rotor.Turn.sign_change_live
#print axioms Rotor.Turn.wall_error
#print axioms Rotor.Turn.strong_test
#print axioms Rotor.Turn.Profile.identity
#print axioms Rotor.Turn.Profile.limit
#print axioms Rotor.Turn.local_lemma
#print axioms Rotor.Turn.Family.Bpos
#print axioms Rotor.Turn.Family.pair
#print axioms Rotor.Turn.Family.limit
#print axioms Rotor.Turn.Family.same
#print axioms Rotor.Turn.universal
#print axioms Rotor.Turn.graph_wall
#print axioms Rotor.Turn.wall
#print axioms Rotor.Turn.wall_exists
#print axioms Rotor.VarFlow.Segment.frozen
#print axioms Rotor.VarFlow.Segment.planar
#print axioms Rotor.VarFlow.scaled_mem
#print axioms Rotor.VarFlow.First.persist
#print axioms Rotor.VarFlow.peak_smooth
#print axioms Rotor.VarFlow.first_ordinate
#print axioms Rotor.VarFlow.peak_displacement
#print axioms Rotor.VarFlow.physical_iff
#print axioms Rotor.VarFlow.First.unique
#print axioms Rotor.VarFlow.Graph.unique
#print axioms Rotor.VarFlow.graph_iff
#print axioms Rotor.VarFlow.regular
#print axioms Rotor.VarFlow.domain_open
#print axioms Rotor.VarFlow.displacement_analytic
#print axioms Rotor.VarFlow.static_eq
#print axioms Rotor.VarFlow.friction_beam
#print axioms Rotor.VarFlow.friction_fix
#print axioms Rotor.VarFlow.same_hit
#print axioms Rotor.VarFlow.same_domain
#print axioms Rotor.VarFlow.same_energy
#print axioms Rotor.VarFlow.same_first
#print axioms Rotor.VarFlow.same_duration
#print axioms Rotor.VarFlow.same_state
#print axioms Rotor.VarFlow.PhysicalHit.orientation
#print axioms Rotor.VarFlow.duration_eq
#print axioms Rotor.VarFlow.endpoint_eq
#print axioms Rotor.VarFlow.endpoint_regular
#print axioms Rotor.VarFlow.endpoints
#print axioms Rotor.VarFlow.endpoints_analytic
#print axioms Rotor.VarFlow.energy_eq
#print axioms Rotor.VarFlow.factor_positive
#print axioms Rotor.VarFlow.factor_analytic
#print axioms Rotor.VarFlow.energy_factor
#print axioms Rotor.VarFlow.energy_analytic
#print axioms Rotor.VarFlow.energy_zero_iff
#print axioms Rotor.VarFlow.energy_pos_iff
#print axioms Rotor.VarFlow.energy_neg_iff
#print axioms Rotor.VarFlow.energy_order
#print axioms Rotor.VarFlow.energy_height_order
#print axioms Rotor.VarFlow.high_read
#print axioms Rotor.VarFlow.smooth_high
#print axioms Rotor.VarFlow.smooth_highT
#print axioms Rotor.VarFlow.smooth_friction
#print axioms Rotor.VarFlow.field_C1
#print axioms Rotor.VarFlow.smooth_residual
#print axioms Rotor.VarFlow.small_paths
#print axioms Rotor.VarFlow.value_smooth
#print axioms Rotor.VarFlow.increment_deriv
#print axioms Rotor.VarFlow.Equation.value_eq
#print axioms Rotor.VarFlow.Equation.start
#print axioms Rotor.VarFlow.Equation.deriv
#print axioms Rotor.VarFlow.Equation.scale
#print axioms Rotor.VarFlow.Equation.agree
#print axioms Rotor.VarFlow.Equation.physical
#print axioms Rotor.VarFlow.local_flow
#print axioms Rotor.VarFlow.Segment.unique
#print axioms Rotor.VarFlow.Segment.eval
#print axioms Rotor.VarFlow.Segment.restrict
#print axioms Rotor.VarFlow.along_within
#print axioms Rotor.VarFlow.splice_eq
#print axioms Rotor.VarFlow.Segment.extend
#print axioms Rotor.VarFlow.uniform_box
#print axioms Rotor.VarFlow.zero_segment
#print axioms Rotor.VarFlow.state_zero
#print axioms Rotor.VarFlow.ready_zero
#print axioms Rotor.VarFlow.Good.ready
#print axioms Rotor.VarFlow.shifted
#print axioms Rotor.VarFlow.Ready.advance
#print axioms Rotor.VarFlow.Segment.smooth
#print axioms Rotor.VarFlow.state_analytic
#print axioms Rotor.VarFlow.isOpen_available
#print axioms Rotor.VarFlow.high_zero
#print axioms Rotor.VarFlow.Segment.axis
#print axioms Rotor.WLead.energy_lead_abc
#print axioms Rotor.WLead.appendix_B
#print axioms Rotor.WLead.Center.quadratic
#print axioms Rotor.WLead.first_formula
#print axioms Rotor.WLead.second_formula
#print axioms Rotor.WLead.third_formula
#print axioms Rotor.WLead.septic_force
#print axioms Rotor.WLead.Stationary.physical
#print axioms Rotor.WLead.septic_coeff
#print axioms Rotor.WLead.boundary_one
#print axioms Rotor.WLead.boundary_two
#print axioms Rotor.WLead.boundary_three
#print axioms Rotor.WLead.Center.args_smooth
#print axioms Rotor.WLead.Center.regular
#print axioms Rotor.WLead.Center.identify
#print axioms Rotor.WLead.Center.at_zero
#print axioms Rotor.WLead.Center.domain_near
#print axioms Rotor.WLead.Center.branch
#print axioms Rotor.WLead.first_center
#print axioms Rotor.WLead.second_center
#print axioms Rotor.WLead.third_center
#print axioms Rotor.WLead.normal_zero
#print axioms Rotor.WLead.normal_smooth
#print axioms Rotor.WLead.normal_factor
#print axioms Rotor.WLead.normal_even
#print axioms Rotor.WLead.normal_derivative
#print axioms Rotor.WLead.normal_stationary
#print axioms Rotor.Drift.Compact.averaged
#print axioms Rotor.Drift.Compact.curvature
#print axioms Rotor.Drift.Compact.centerC
#print axioms Rotor.Drift.Compact.branchC
#print axioms Rotor.Drift.Compact.slopeC
#print axioms Rotor.Drift.Compact.cubic_extension
#print axioms Rotor.Drift.Compact.quintic_end
#print axioms Rotor.Drift.Compact.endpoint_value
#print axioms Rotor.Drift.Compact.negative
#print axioms Rotor.Drift.Compact.deriv_P
#print axioms Rotor.Drift.Compact.deriv_Q
#print axioms Rotor.Drift.Compact.deriv_S
#print axioms Rotor.Drift.Compact.direct
#print axioms Rotor.Drift.Compact.law
#print axioms Rotor.WLead.energy_cubic
#print axioms Rotor.WLead.cubic_d
#print axioms Rotor.WLead.cubic_dd
#print axioms Rotor.WLead.first_double
#print axioms Rotor.WLead.vary_c
#print axioms Rotor.WLead.second_double
#print axioms Rotor.WLead.third_double
#print axioms Rotor.WLead.cos_cycle
#print axioms Rotor.WLead.lam_cycle
#print axioms Rotor.Joint.Germ.strength_smooth
#print axioms Rotor.Joint.Germ.strength_exact
#print axioms Rotor.Joint.Germ.strength_bound
#print axioms Rotor.Joint.Germ.decreasing
#print axioms Rotor.Drift.Seventh.deriv_P
#print axioms Rotor.Drift.Seventh.deriv_Q
#print axioms Rotor.Drift.Seventh.deriv_S
#print axioms Rotor.Drift.Seventh.direct
#print axioms Rotor.Drift.Seventh.law
#print axioms Rotor.Drift.mirrored
#print axioms Rotor.Drift.partial_c
#print axioms Rotor.Drift.partial_b
#print axioms Rotor.Drift.Seventh.averaged
#print axioms Rotor.Drift.Seventh.centerC
#print axioms Rotor.Drift.Seventh.centerB
#print axioms Rotor.Drift.Seventh.branchC
#print axioms Rotor.Drift.Seventh.branchB
#print axioms Rotor.Drift.Seventh.slopeC
#print axioms Rotor.Drift.Seventh.slopeB
#print axioms Rotor.Drift.Seventh.correctionB
#print axioms Rotor.Drift.Fifth.centerC
#print axioms Rotor.Drift.Fifth.branchC
#print axioms Rotor.Drift.Fifth.slopeC
#print axioms Rotor.Drift.Fifth.correction
#print axioms Rotor.Drift.Fifth.deriv_P
#print axioms Rotor.Drift.Fifth.deriv_Q
#print axioms Rotor.Drift.Fifth.deriv_S
#print axioms Rotor.Drift.Fifth.direct
#print axioms Rotor.Drift.Fifth.law
#print axioms Rotor.WLead.Center.symmetry
#print axioms Rotor.WLead.Center.track_even
#print axioms Rotor.WLead.even_slope
#print axioms Rotor.Joint.tilted_zero
#print axioms Rotor.Joint.intercept_zero
#print axioms Rotor.Joint.Germ.tilt_window
#print axioms Rotor.Joint.compare_coefficients
#print axioms Rotor.Joint.LocalCoefficient.identify
#print axioms Rotor.Joint.Germ.tilt_joint
#print axioms Rotor.Joint.Germ.tilt_near
#print axioms Rotor.Joint.Germ.tilt
#print axioms Rotor.Joint.Germ.tilt_second
#print axioms Rotor.Joint.Germ.tilt_second_near
#print axioms Rotor.Joint.Germ.centered
#print axioms Rotor.WLead.lam_formula
#print axioms Rotor.WLead.lam_pos
#print axioms Rotor.WLead.lam_zero
#print axioms Rotor.WLead.lam_one
#print axioms Rotor.WLead.lam_two
#print axioms Rotor.WLead.lam_three
#print axioms Rotor.WLead.lam_four
#print axioms Rotor.WLead.cos_even
#print axioms Rotor.WLead.harmonic_moment
#print axioms Rotor.WLead.harmonic_lead
#print axioms Rotor.WLead.cost_zero
#print axioms Rotor.WLead.work_zero
#print axioms Rotor.WLead.energy_derivative
#print axioms Rotor.WLead.energy_lead
#print axioms Rotor.WLead.harmonic_initial
#print axioms Rotor.WLead.harmonic_derivative
#print axioms Rotor.WLead.harmonic_segment
#print axioms Rotor.WLead.harmonic_state
#print axioms Rotor.WLead.harmonic_positive
#print axioms Rotor.WLead.harmonic_hits
#print axioms Rotor.WLead.domain_zero
#print axioms Rotor.WLead.energy_zero
#print axioms Rotor.WLead.times_zero
#print axioms Rotor.WLead.parametric_unit
#print axioms Rotor.WLead.reversed_hit
#print axioms Rotor.WLead.energy_odd
#print axioms Rotor.WLead.quotient_even
#print axioms Rotor.Joint.patch
#print axioms Rotor.Joint.patch_exists
#print axioms Rotor.Drift.Polar.deriv_D
#print axioms Rotor.Drift.Polar.deriv_P
#print axioms Rotor.Drift.Polar.deriv_Q
#print axioms Rotor.Drift.Polar.deriv_S
#print axioms Rotor.Drift.Polar.deriv_damping
#print axioms Rotor.Drift.Polar.first
#print axioms Rotor.Drift.Polar.second
#print axioms Rotor.Drift.Polar.origin
#print axioms Rotor.Drift.Polar.third
#print axioms Rotor.Drift.Polar.derivative
#print axioms Rotor.Drift.Polar.full_period
#print axioms Rotor.Drift.Polar.velocity
#print axioms Rotor.Drift.Polar.damping_shift
#print axioms Rotor.Drift.Polar.damping_expansion
#print axioms Rotor.Drift.Polar.residual
#print axioms Rotor.Drift.Polar.radial
#print axioms Rotor.WLead.analytic_expansion
#print axioms Rotor.WLead.quadratic_expansion
#print axioms Rotor.WLead.transfer_hit
#print axioms Rotor.WLead.transfer_energy
#print axioms Rotor.WLead.scale_energy
#print axioms Rotor.WLead.scaledLive.near
#print axioms Rotor.WLead.scaledLive.regular
#print axioms Rotor.WLead.scale_stationary
#print axioms Rotor.WLead.quadratic_second
#print axioms Rotor.WLead.second_agree
#print axioms Rotor.WLead.threshold_second
#print axioms Rotor.Joint.Germ.stationary
#print axioms Rotor.Joint.AtFold.averaged
#print axioms Rotor.WLead.high_scaled_origin
#print axioms Rotor.WLead.high_scaled_zero
#print axioms Rotor.WLead.high_scaled
#print axioms Rotor.WLead.scale_force
#print axioms Rotor.Joint.lowerB_zero
#print axioms Rotor.Joint.endpoint_positive
#print axioms Rotor.Joint.Germ.test
#print axioms Rotor.Drift.Law.dilate
#print axioms Rotor.Drift.Tilt.law
#print axioms Rotor.Drift.Tilt.averaged
#print axioms Rotor.Drift.Tilt.curvature
#print axioms Rotor.Drift.Tilt.centerC
#print axioms Rotor.Drift.Tilt.branchC
#print axioms Rotor.Drift.Tilt.slopeC
#print axioms Rotor.Drift.Tilt.C_zero
#print axioms Rotor.Drift.Tilt.C_deriv
#print axioms Rotor.Drift.Tilt.C_second
#print axioms Rotor.WLead.flight
#print axioms Rotor.WLead.flights
#print axioms Rotor.WLead.loss_continuous
#print axioms Rotor.WLead.Flight.continuous
#print axioms Rotor.WLead.Flight.integrable
#print axioms Rotor.WLead.work_continuous
#print axioms Rotor.WLead.Flight.energy
#print axioms Rotor.WLead.energy_work
#print axioms Rotor.WLead.H_analytic
#print axioms Rotor.WLead.H_zero
#print axioms Rotor.WLead.H_factor
