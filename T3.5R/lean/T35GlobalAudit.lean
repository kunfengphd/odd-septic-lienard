import SharpOddLive
import SharpOddSigns
import DShape
import DShield
import DClosed
import DSweep
import DCompact
import DOrder
import DCut
import DParameter
import DCoercive
import SharpOddB
import DFamily
import SharpOddStability
import SharpOddStabilityIter
import SharpOddSemi
import DClassification
import SharpOddTests
import SharpOddAttain
import DTheorem

#print axioms Rotor.OddBarrier.angular_bound
#print axioms Rotor.OddBarrier.Run.angle
#print axioms Rotor.OddBarrier.small_arrival
#print axioms Rotor.OddOrbit.R_continuous
#print axioms Rotor.OddOrbit.R_zero
#print axioms Rotor.OddOrbit.live_focus
#print axioms Rotor.OddOrbit.live_of_small
#print axioms Rotor.OddOrbit.live_of_zero
#print axioms Rotor.OddSharp.persist
#print axioms Rotor.OddSharp.signed_energy
#print axioms Rotor.OddSharp.factored
#print axioms Rotor.OddSharp.profile
#print axioms Rotor.OddSharp.small_test
#print axioms Rotor.OddSharp.positive_start
#print axioms Rotor.OddSharp.negative_a
#print axioms Rotor.OddSharp.positive_b
#print axioms Rotor.OddSharp.negative_c
#print axioms Rotor.DGlobal.coeff.adm
#print axioms Rotor.DGlobal.evalB
#print axioms Rotor.DGlobal.small_deg
#print axioms Rotor.DGlobal.polyB_cont
#print axioms Rotor.DGlobal.coeff.profileB
#print axioms Rotor.DGlobal.cross
#print axioms Rotor.DGlobal.coeff.profileC
#print axioms Rotor.DGlobal.energy_down
#print axioms Rotor.DGlobal.ascending
#print axioms Rotor.DGlobal.shield
#print axioms Rotor.DGlobal.arrive
#print axioms Rotor.DGlobal.shield_state
#print axioms Rotor.DGlobal.shield_limit
#print axioms Rotor.DGlobal.live_of_separated
#print axioms Rotor.DGlobal.frequent_live
#print axioms Rotor.DGlobal.Sweep.data_cont
#print axioms Rotor.DGlobal.Sweep.en_eq
#print axioms Rotor.DGlobal.Sweep.open_at
#print axioms Rotor.DGlobal.Sweep.neg_open
#print axioms Rotor.DGlobal.Sweep.live_limit
#print axioms Rotor.DGlobal.Sweep.closed_at
#print axioms Rotor.DGlobal.Sweep.closed_on
#print axioms Rotor.DGlobal.peak_upper
#print axioms Rotor.DGlobal.lower_bound
#print axioms Rotor.DGlobal.Sweep.loss_at
#print axioms Rotor.DGlobal.Sweep.box
#print axioms Rotor.DGlobal.Sweep.compact
#print axioms Rotor.DGlobal.signs
#print axioms Rotor.DGlobal.Sweep.below
#print axioms Rotor.DGlobal.Sweep.descend
#print axioms Rotor.DGlobal.Sweep.slice_compact
#print axioms Rotor.DGlobal.neg_at
#print axioms Rotor.DGlobal.left_test
#print axioms Rotor.DGlobal.right_test
#print axioms Rotor.DGlobal.Sweep.pair
#print axioms Rotor.DGlobal.Sweep.no_neg_max
#print axioms Rotor.DGlobal.Sweep.top
#print axioms Rotor.DGlobal.none_of_excluded
#print axioms Rotor.DGlobal.Fold.low
#print axioms Rotor.DGlobal.Sweep.fold_iff
#print axioms Rotor.DGlobal.Sweep.no_fold
#print axioms Rotor.DGlobal.Sweep.at_fold
#print axioms Rotor.DGlobal.Sweep.fold_min
#print axioms Rotor.DGlobal.Sweep.neg_iff
#print axioms Rotor.DGlobal.Sweep.bound
#print axioms Rotor.DGlobal.Sweep.unique
#print axioms Rotor.DGlobal.Sweep.above
#print axioms Rotor.DGlobal.Sweep.under
#print axioms Rotor.DGlobal.Profile.minimizer
#print axioms Rotor.DGlobal.Profile.limit
#print axioms Rotor.DGlobal.Profile.force_floor
#print axioms Rotor.DGlobal.Profile.sweep
#print axioms Rotor.DGlobal.Profile.strict
#print axioms Rotor.DBeam.analytic_data
#print axioms Rotor.DBeam.local_family
#print axioms Rotor.DBeam.dforce
#print axioms Rotor.DBeam.varies
#print axioms Rotor.DBeam.variation
#print axioms Rotor.DBeam.determinant
#print axioms Rotor.DBeam.W_turn
#print axioms Rotor.DBeam.end_ordinate
#print axioms Rotor.DBeam.end_gap
#print axioms Rotor.DBeam.W_sign
#print axioms Rotor.DBeam.transverseB
#print axioms Rotor.DGlobal.coeff.row
#print axioms Rotor.DGlobal.formC
#print axioms Rotor.DGlobal.formB
#print axioms Rotor.DGlobal.coeff.cSweep
#print axioms Rotor.DGlobal.coeff.bSweep
#print axioms Rotor.DGlobal.negative_b
#print axioms Rotor.DGlobal.negative_a
#print axioms Rotor.DGlobal.orthant
#print axioms Rotor.OddOrbit.live.return_data
#print axioms Rotor.OddOrbit.live.energy_slope
#print axioms Rotor.OddOrbit.live.multiplier
#print axioms Rotor.OddOrbit.live.step_bounds
#print axioms Rotor.OddOrbit.live.attracting
#print axioms Rotor.OddOrbit.live.repelling
#print axioms Rotor.OddOrbit.step_strict
#print axioms Rotor.OddOrbit.step_cont
#print axioms Rotor.OddOrbit.live.fold_step
#print axioms Rotor.OddOrbit.bounded_descent
#print axioms Rotor.OddOrbit.live.semistable
#print axioms Rotor.DGlobal.pair.stability
#print axioms Rotor.DGlobal.Sweep.diagram
#print axioms Rotor.OddSharp.varying_a
#print axioms Rotor.OddSharp.varying_b
#print axioms Rotor.OddSharp.varying_c
#print axioms Rotor.OddSharp.three_tests
#print axioms Rotor.OddSharp.four_tests
#print axioms Rotor.OddSharp.crossing
#print axioms Rotor.OddSharp.three_zeros
#print axioms Rotor.OddSharp.saturated
#print axioms Rotor.OddSharp.realize_of_three
#print axioms Rotor.OddSharp.attain
#print axioms Rotor.OddSharp.sharp_three
#print axioms Rotor.DGlobal.coeff.criterion
#print axioms Rotor.DGlobal.coeff.frontier
#print axioms Rotor.DGlobal.domain.unique
#print axioms Rotor.DGlobal.coeff.exists_frontier
#print axioms Rotor.DGlobal.global_diagram
