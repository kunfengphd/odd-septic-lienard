import BasinUp
import BasinUpGlobal
import BasinClosed
import BasinHalf
import BasinTube
import BasinUpLimit
import BasinUpHit
import BasinTimes
import BasinUpCycle
import BasinSplit
import BasinUpFades
import BasinEntry
import BasinPairSigns
import BasinLimit
import BasinUpRay
import BasinGlobal
import BasinUpPlaneData
import BasinBoundary
import BasinUpScore
import BasinBarrier
import BasinUpGeometry
import BasinCurve
import BasinInvariant
import BasinRight
import BasinUpPlane
import BasinUpPaths
import BasinUpComponents
import BasinNesting
import BasinTheorem

#print axioms Rotor.DGlobal.alpha_atTop
#print axioms Rotor.DGlobal.starts_mono
#print axioms Rotor.DGlobal.starts_up
#print axioms Rotor.DGlobal.damping_floor
#print axioms Rotor.DGlobal.planar_norm
#print axioms Rotor.DGlobal.forward_estimate
#print axioms Rotor.DGlobal.odd_forward
#print axioms Rotor.DGlobal.bound_shield
#print axioms Rotor.DGlobal.bound_state
#print axioms Rotor.DGlobal.small_out
#print axioms Rotor.DGlobal.positive_peak_limit
#print axioms Rotor.DGlobal.visits_succ
#print axioms Rotor.DGlobal.visits_split
#print axioms Rotor.DGlobal.pos_start
#print axioms Rotor.DGlobal.fixed_limit
#print axioms Rotor.DGlobal.decreasing_closed
#print axioms Rotor.DGlobal.falling
#print axioms Rotor.DGlobal.rising
#print axioms Rotor.DGlobal.launch_segment
#print axioms Rotor.DGlobal.shot_eq
#print axioms Rotor.DGlobal.shot_cont
#print axioms Rotor.DGlobal.uniform_launch
#print axioms Rotor.DGlobal.flight_close
#print axioms Rotor.DGlobal.no_start_right
#print axioms Rotor.DGlobal.ray_limit
#print axioms Rotor.DGlobal.derivative_limit_zero
#print axioms Rotor.DGlobal.right_limits
#print axioms Rotor.DGlobal.no_start_zero
#print axioms Rotor.DGlobal.axis_path
#print axioms Rotor.DGlobal.odd_unique
#print axioms Rotor.DGlobal.axis_reflect
#print axioms Rotor.DGlobal.actual_hit
#print axioms Rotor.DGlobal.actual_visits
#print axioms Rotor.DGlobal.ends_zero
#print axioms Rotor.DGlobal.next_time
#print axioms Rotor.DGlobal.unbounded_times
#print axioms Rotor.DGlobal.times_from_zero
#print axioms Rotor.DGlobal.times
#print axioms Rotor.DGlobal.cycle_window
#print axioms Rotor.DGlobal.self_keeps
#print axioms Rotor.DGlobal.fades_of_decrease
#print axioms Rotor.DGlobal.down_to_fixed
#print axioms Rotor.DGlobal.two_basins
#print axioms Rotor.DGlobal.positive_closes
#print axioms Rotor.DGlobal.down_outside
#print axioms Rotor.DGlobal.empty_basin
#print axioms Rotor.DGlobal.double_basin
#print axioms Rotor.DGlobal.local_dissipation
#print axioms Rotor.DGlobal.local_confinement
#print axioms Rotor.DGlobal.keeps_zero
#print axioms Rotor.DGlobal.fades_zero
#print axioms Rotor.DGlobal.half_plane_zero
#print axioms Rotor.DGlobal.avoids_axis
#print axioms Rotor.DGlobal.zero_orbit
#print axioms Rotor.DGlobal.equilibrium
#print axioms Rotor.DGlobal.axis_transverse
#print axioms Rotor.DGlobal.first_axis
#print axioms Rotor.DGlobal.positive_from_left
#print axioms Rotor.DGlobal.positive_from_right
#print axioms Rotor.DGlobal.between_live
#print axioms Rotor.DGlobal.sign_next
#print axioms Rotor.DGlobal.pair_signs
#print axioms Rotor.DGlobal.partition_time
#print axioms Rotor.DGlobal.keeps_cycle
#print axioms Rotor.DGlobal.from_hit_cycle
#print axioms Rotor.DGlobal.from_hit_zero
#print axioms Rotor.DGlobal.starts_ray
#print axioms Rotor.DGlobal.edge_decays
#print axioms Rotor.DGlobal.all_rest
#print axioms Rotor.DGlobal.zero_from_rest
#print axioms Rotor.DGlobal.AxisRule.destinations
#print axioms Rotor.DGlobal.two_rules
#print axioms Rotor.DGlobal.fold_rule
#print axioms Rotor.DGlobal.existence_unique
#print axioms Rotor.DGlobal.PlaneTransfer.domain
#print axioms Rotor.DGlobal.near_common
#print axioms Rotor.DGlobal.ToCycle.ne_origin
#print axioms Rotor.DGlobal.ToCycle.unique
#print axioms Rotor.DGlobal.stays_on
#print axioms Rotor.DGlobal.partition_rule
#print axioms Rotor.DGlobal.plane_cont
#print axioms Rotor.DGlobal.plane_reflect
#print axioms Rotor.DGlobal.right_score
#print axioms Rotor.DGlobal.rim_cont
#print axioms Rotor.DGlobal.rim_core
#print axioms Rotor.DGlobal.rim_sign
#print axioms Rotor.DGlobal.Barrier.sign
#print axioms Rotor.DGlobal.Barrier.origin
#print axioms Rotor.DGlobal.Barrier.wall
#print axioms Rotor.DGlobal.Barrier.width
#print axioms Rotor.DGlobal.Barrier.box
#print axioms Rotor.DGlobal.exists_barrier
#print axioms Rotor.DGlobal.reverse_path
#print axioms Rotor.DGlobal.orbit_invariant
#print axioms Rotor.DGlobal.constant_side
#print axioms Rotor.DGlobal.Barrier.side
#print axioms Rotor.DGlobal.right_until_entry
#print axioms Rotor.DGlobal.Barrier.transfer
#print axioms Rotor.DGlobal.Barrier.positive_side
#print axioms Rotor.DGlobal.Barrier.plane
#print axioms Rotor.DGlobal.Barrier.domain
#print axioms Rotor.DGlobal.plane_domain
#print axioms Rotor.DGlobal.horizontal
#print axioms Rotor.DGlobal.vertical
#print axioms Rotor.DGlobal.Barrier.axis_inside
#print axioms Rotor.DGlobal.Barrier.inside_path
#print axioms Rotor.DGlobal.Barrier.above
#print axioms Rotor.DGlobal.Barrier.outside_path
#print axioms Rotor.DGlobal.negative_component
#print axioms Rotor.DGlobal.Barrier.components
#print axioms Rotor.DGlobal.plane_separation
#print axioms Rotor.DGlobal.Barrier.separate
#print axioms Rotor.DGlobal.Barrier.graph_lt
#print axioms Rotor.DGlobal.Barrier.nested
#print axioms Rotor.DGlobal.Barrier.compact
#print axioms Rotor.DGlobal.Barrier.uniform_inside
#print axioms Rotor.DGlobal.rest_of_empty
#print axioms Rotor.DGlobal.partition_plane
#print axioms Rotor.DGlobal.diagram_plane
#print axioms Rotor.DGlobal.coeff.phase
#print axioms Rotor.DGlobal.physical_frontier
