import CertCore
import CertFast
import CertJets
import CertLog
import CertSound
import CertDecode
import TaylorTable
import CertJetBasic
import CertRecurrence
import CertBlock01
import CertBlock02
import CertBlock03
import CertBlock04
import CertBlock05
import CertBlock06
import CertBlock07
import CertBlock08
import CertBlock09
import CertBlock10
import CertAll
import CertFacts
import CertReal
import TaylorJet
import TaylorWindow
import CertEvents
import TaylorArc
import CertWindow
import TaylorRefineSpec
import CertJetProof
import CertWin01
import CertWin02
import CertWin03
import CertWin04
import CertWin05
import CertWin06
import CertWin07
import CertWin08
import CertWin09
import CertWin10
import CertAllWin
import TaylorEvents
import TaylorBounds
import TaylorRefine
import CertEndpoints

#print axioms Rotor.Cert.Fast.scale
#print axioms Rotor.Cert.Fast.den_pos
#print axioms Rotor.Cert.Fast.raw_good
#print axioms Rotor.Cert.Fast.raw_eq
#print axioms Rotor.Cert.Fast.plus_good
#print axioms Rotor.Cert.Fast.plus_eq
#print axioms Rotor.Cert.Fast.minus_good
#print axioms Rotor.Cert.Fast.minus_eq
#print axioms Rotor.Cert.Fast.prod_bound
#print axioms Rotor.Cert.Fast.prod_eq
#print axioms Rotor.Cert.Fast.low_eq
#print axioms Rotor.Cert.Fast.high_eq
#print axioms Rotor.Cert.Fast.rounded_bound
#print axioms Rotor.Cert.Fast.times_good
#print axioms Rotor.Cert.Fast.rounded
#print axioms Rotor.Cert.Fast.times_eq
#print axioms Rotor.Cert.Fast.Encodes.plus
#print axioms Rotor.Cert.Fast.Encodes.minus
#print axioms Rotor.Cert.Fast.Encodes.times
#print axioms Rotor.Cert.Fast.Encodes.strict
#print axioms Rotor.Cert.Fast.Encodes.equal
#print axioms Rotor.Cert.Fast.enc_ok
#print axioms Rotor.Cert.Fast.field_ok
#print axioms Rotor.Cert.Fast.pair_ok
#print axioms Rotor.Cert.Fast.guard_ok
#print axioms Rotor.Cert.Fast.neg_ok
#print axioms Rotor.Cert.Fast.pos_ok
#print axioms Rotor.Cert.Fast.inside_ok
#print axioms Rotor.Cert.Fast.same
#print axioms Rotor.Cert.Fast.divide_good
#print axioms Rotor.Cert.Fast.divide_eq
#print axioms Rotor.Cert.Fast.cc_ok
#print axioms Rotor.Cert.Fast.sum_ok
#print axioms Rotor.Cert.Fast.cv_ok
#print axioms Rotor.Cert.Fast.push_ok
#print axioms Rotor.Cert.Fast.advance_ok
#print axioms Rotor.Cert.Fast.jets_ok
#print axioms Rotor.Cert.Fast.horner_ok
#print axioms Rotor.Cert.Fast.cv_agree
#print axioms Rotor.Cert.Fast.push_at
#print axioms Rotor.Cert.Fast.push_lt
#print axioms Rotor.Cert.Fast.current
#print axioms Rotor.Cert.Fast.stay
#print axioms Rotor.Cert.Fast.laws
#print axioms Rotor.Cert.Fast.recurrence
#print axioms Rotor.Cert.Log.checked_outerA_01
#print axioms Rotor.Cert.Log.checked_lowerA_01
#print axioms Rotor.Cert.Log.checked_lowerA_02
#print axioms Rotor.Cert.Log.checked_lowerA_03
#print axioms Rotor.Cert.Log.checked_lowerA_04
#print axioms Rotor.Cert.Log.checked_lowerA_05
#print axioms Rotor.Cert.Log.checked_lowerA_06
#print axioms Rotor.Cert.Log.checked_lowerA_07
#print axioms Rotor.Cert.Log.checked_lowerA_08
#print axioms Rotor.Cert.Log.checked_lowerA_09
#print axioms Rotor.Cert.Log.checked_lowerA_10
#print axioms Rotor.Cert.Log.checked_lowerA_11
#print axioms Rotor.Cert.Log.checked_lowerA_12
#print axioms Rotor.Cert.Log.checked_lowerA_13
#print axioms Rotor.Cert.Log.checked_lowerA_14
#print axioms Rotor.Cert.Log.checked_lowerA_15
#print axioms Rotor.Cert.Log.checked_smallA_01
#print axioms Rotor.Cert.Log.checked_smallA_02
#print axioms Rotor.Cert.Log.checked_smallA_03
#print axioms Rotor.Cert.Log.checked_smallA_04
#print axioms Rotor.Cert.Log.checked_smallA_05
#print axioms Rotor.Cert.Log.checked_smallA_06
#print axioms Rotor.Cert.Log.checked_smallA_07
#print axioms Rotor.Cert.Log.checked_smallA_08
#print axioms Rotor.Cert.Log.checked_smallA_09
#print axioms Rotor.Cert.Log.checked_smallA_10
#print axioms Rotor.Cert.Log.checked_smallA_11
#print axioms Rotor.Cert.Log.checked_smallA_12
#print axioms Rotor.Cert.Log.checked_smallA_13
#print axioms Rotor.Cert.Log.checked_smallA_14
#print axioms Rotor.Cert.Log.checked_smallA_15
#print axioms Rotor.Cert.Log.checked_smallA_16
#print axioms Rotor.Cert.Log.checked_smallA_17
#print axioms Rotor.Cert.Log.checked_smallA_18
#print axioms Rotor.Cert.Log.checked_smallA_19
#print axioms Rotor.Cert.Log.checked_smallA_20
#print axioms Rotor.Cert.Log.checked_smallA_21
#print axioms Rotor.Cert.Log.checked_smallA_22
#print axioms Rotor.Cert.Log.checked_smallA_23
#print axioms Rotor.Cert.Log.checked_smallA_24
#print axioms Rotor.Cert.Log.checked_smallA_25
#print axioms Rotor.Cert.Log.checked_smallA_26
#print axioms Rotor.Cert.Log.checked_smallA_27
#print axioms Rotor.Cert.Log.checked_smallA_28
#print axioms Rotor.Cert.Log.checked_smallA_29
#print axioms Rotor.Cert.Log.checked_smallA_30
#print axioms Rotor.Cert.Log.checked_smallA_31
#print axioms Rotor.Cert.Log.checked_smallA_32
#print axioms Rotor.Cert.Log.checked_smallA_33
#print axioms Rotor.Cert.Log.checked_smallA_34
#print axioms Rotor.Cert.Log.checked_smallA_35
#print axioms Rotor.Cert.Log.checked_smallB_01
#print axioms Rotor.Cert.Log.checked_smallB_02
#print axioms Rotor.Cert.Log.checked_smallB_03
#print axioms Rotor.Cert.Log.checked_smallB_04
#print axioms Rotor.Cert.Log.checked_smallB_05
#print axioms Rotor.Cert.Log.checked_smallB_06
#print axioms Rotor.Cert.Log.checked_smallB_07
#print axioms Rotor.Cert.Log.checked_smallB_08
#print axioms Rotor.Cert.Log.checked_smallB_09
#print axioms Rotor.Cert.Log.checked_smallB_10
#print axioms Rotor.Cert.Log.checked_smallB_11
#print axioms Rotor.Cert.Log.checked_smallB_12
#print axioms Rotor.Cert.Log.checked_smallB_13
#print axioms Rotor.Cert.Log.checked_smallB_14
#print axioms Rotor.Cert.Log.checked_smallB_15
#print axioms Rotor.Cert.Log.checked_smallB_16
#print axioms Rotor.Cert.Log.checked_smallB_17
#print axioms Rotor.Cert.Log.checked_smallB_18
#print axioms Rotor.Cert.Log.checked_smallB_19
#print axioms Rotor.Cert.Log.checked_smallB_20
#print axioms Rotor.Cert.Log.checked_smallB_21
#print axioms Rotor.Cert.Log.checked_smallB_22
#print axioms Rotor.Cert.Log.checked_smallB_23
#print axioms Rotor.Cert.Log.checked_smallB_24
#print axioms Rotor.Cert.Log.checked_smallB_25
#print axioms Rotor.Cert.Log.prepend
#print axioms Rotor.Cert.Log.all_checked
#print axioms Rotor.Cert.Fast.length_chain
#print axioms Rotor.Cert.Fast.get_chain
#print axioms Rotor.Cert.Fast.axis_ok
#print axioms Rotor.Cert.Fast.turn_ok
#print axioms Rotor.Cert.Fast.trace
#print axioms Rotor.Cert.Fast.physical_rows
#print axioms Rotor.Cert.Spos
#print axioms Rotor.Cert.Spos'
#print axioms Rotor.Cert.rational
#print axioms Rotor.Cert.I.covers.add
#print axioms Rotor.Cert.I.covers.sub
#print axioms Rotor.Cert.mul_box
#print axioms Rotor.Cert.I.covers.mul
#print axioms Rotor.Cert.I.covers.neg
#print axioms Rotor.Cert.I.covers.pos
#print axioms Rotor.Cert.I.covers.cap
#print axioms Rotor.Cert.acceleration
#print axioms Rotor.Cert.unit_time
#print axioms Rotor.Cert.actual_tube
#print axioms Rotor.Cert.Taylor.coeff_right
#print axioms Rotor.Cert.Taylor.sum_ok
#print axioms Rotor.Cert.Taylor.Jets.const
#print axioms Rotor.Cert.Taylor.Jets.sub
#print axioms Rotor.Cert.Taylor.Jets.left
#print axioms Rotor.Cert.Taylor.Jets.right
#print axioms Rotor.Cert.Taylor.Jets.conv
#print axioms Rotor.Cert.Taylor.Jets.change
#print axioms Rotor.Cert.Taylor.quotient
#print axioms Rotor.Cert.Taylor.expr_eval
#print axioms Rotor.Cert.Taylor.constants
#print axioms Rotor.Cert.Taylor.Recurrence.accel
#print axioms Rotor.Cert.Taylor.Recurrence.sound
#print axioms Rotor.Cert.Taylor.horner_ok
#print axioms Rotor.Cert.Taylor.polynomial
#print axioms Rotor.Cert.Taylor.window
#print axioms Rotor.Cert.Taylor.Step.local
#print axioms Rotor.Cert.cut_zero
#print axioms Rotor.Cert.cut_strict
#print axioms Rotor.Cert.cut_pos
#print axioms Rotor.Cert.cut_nonneg
#print axioms Rotor.Cert.locate
#print axioms Rotor.Cert.sub_cell
#print axioms Rotor.Cert.sub_interior
#print axioms Rotor.Cert.Enclosed.dv
#print axioms Rotor.Cert.Enclosed.inc
#print axioms Rotor.Cert.Enclosed.dec
#print axioms Rotor.Cert.Enclosed.descent
#print axioms Rotor.Cert.Enclosed.events
#print axioms Rotor.Cert.all_events
#print axioms Rotor.Cert.Taylor.cut_succ
#print axioms Rotor.Cert.Taylor.arc_shift
#print axioms Rotor.Cert.Taylor.Step.cell
#print axioms Rotor.Cert.Taylor.propagate
#print axioms Rotor.Cert.Taylor.AtStep.toStep
#print axioms Rotor.Cert.Fast.certify_ok
#print axioms Rotor.Cert.Fast.steps_ok
#print axioms Rotor.Cert.Fast.Encodes.ltzero
#print axioms Rotor.Cert.Fast.Encodes.gtzero
#print axioms Rotor.Cert.Fast.valid_ok
#print axioms Rotor.Cert.Fast.refined_ok
#print axioms Rotor.Cert.Log.event_outerA_01
#print axioms Rotor.Cert.Log.event_lowerA_01
#print axioms Rotor.Cert.Log.event_lowerA_02
#print axioms Rotor.Cert.Log.event_lowerA_03
#print axioms Rotor.Cert.Log.event_lowerA_04
#print axioms Rotor.Cert.Log.event_lowerA_05
#print axioms Rotor.Cert.Log.event_lowerA_06
#print axioms Rotor.Cert.Log.event_lowerA_07
#print axioms Rotor.Cert.Log.event_lowerA_08
#print axioms Rotor.Cert.Log.event_lowerA_09
#print axioms Rotor.Cert.Log.event_lowerA_10
#print axioms Rotor.Cert.Log.event_lowerA_11
#print axioms Rotor.Cert.Log.event_lowerA_12
#print axioms Rotor.Cert.Log.event_lowerA_13
#print axioms Rotor.Cert.Log.event_lowerA_14
#print axioms Rotor.Cert.Log.event_lowerA_15
#print axioms Rotor.Cert.Log.event_smallA_01
#print axioms Rotor.Cert.Log.event_smallA_02
#print axioms Rotor.Cert.Log.event_smallA_03
#print axioms Rotor.Cert.Log.event_smallA_04
#print axioms Rotor.Cert.Log.event_smallA_05
#print axioms Rotor.Cert.Log.event_smallA_06
#print axioms Rotor.Cert.Log.event_smallA_07
#print axioms Rotor.Cert.Log.event_smallA_08
#print axioms Rotor.Cert.Log.event_smallA_09
#print axioms Rotor.Cert.Log.event_smallA_10
#print axioms Rotor.Cert.Log.event_smallA_11
#print axioms Rotor.Cert.Log.event_smallA_12
#print axioms Rotor.Cert.Log.event_smallA_13
#print axioms Rotor.Cert.Log.event_smallA_14
#print axioms Rotor.Cert.Log.event_smallA_15
#print axioms Rotor.Cert.Log.event_smallA_16
#print axioms Rotor.Cert.Log.event_smallA_17
#print axioms Rotor.Cert.Log.event_smallA_18
#print axioms Rotor.Cert.Log.event_smallA_19
#print axioms Rotor.Cert.Log.event_smallA_20
#print axioms Rotor.Cert.Log.event_smallA_21
#print axioms Rotor.Cert.Log.event_smallA_22
#print axioms Rotor.Cert.Log.event_smallA_23
#print axioms Rotor.Cert.Log.event_smallA_24
#print axioms Rotor.Cert.Log.event_smallA_25
#print axioms Rotor.Cert.Log.event_smallA_26
#print axioms Rotor.Cert.Log.event_smallA_27
#print axioms Rotor.Cert.Log.event_smallA_28
#print axioms Rotor.Cert.Log.event_smallA_29
#print axioms Rotor.Cert.Log.event_smallA_30
#print axioms Rotor.Cert.Log.event_smallA_31
#print axioms Rotor.Cert.Log.event_smallA_32
#print axioms Rotor.Cert.Log.event_smallA_33
#print axioms Rotor.Cert.Log.event_smallA_34
#print axioms Rotor.Cert.Log.event_smallA_35
#print axioms Rotor.Cert.Log.event_smallB_01
#print axioms Rotor.Cert.Log.event_smallB_02
#print axioms Rotor.Cert.Log.event_smallB_03
#print axioms Rotor.Cert.Log.event_smallB_04
#print axioms Rotor.Cert.Log.event_smallB_05
#print axioms Rotor.Cert.Log.event_smallB_06
#print axioms Rotor.Cert.Log.event_smallB_07
#print axioms Rotor.Cert.Log.event_smallB_08
#print axioms Rotor.Cert.Log.event_smallB_09
#print axioms Rotor.Cert.Log.event_smallB_10
#print axioms Rotor.Cert.Log.event_smallB_11
#print axioms Rotor.Cert.Log.event_smallB_12
#print axioms Rotor.Cert.Log.event_smallB_13
#print axioms Rotor.Cert.Log.event_smallB_14
#print axioms Rotor.Cert.Log.event_smallB_15
#print axioms Rotor.Cert.Log.event_smallB_16
#print axioms Rotor.Cert.Log.event_smallB_17
#print axioms Rotor.Cert.Log.event_smallB_18
#print axioms Rotor.Cert.Log.event_smallB_19
#print axioms Rotor.Cert.Log.event_smallB_20
#print axioms Rotor.Cert.Log.event_smallB_21
#print axioms Rotor.Cert.Log.event_smallB_22
#print axioms Rotor.Cert.Log.event_smallB_23
#print axioms Rotor.Cert.Log.event_smallB_24
#print axioms Rotor.Cert.Log.event_smallB_25
#print axioms Rotor.Cert.Log.prepend_event
#print axioms Rotor.Cert.Log.all_event_jets
#print axioms Rotor.Cert.Taylor.box_start
#print axioms Rotor.Cert.Taylor.starts_eq
#print axioms Rotor.Cert.Taylor.launch
#print axioms Rotor.Cert.Taylor.Steps.enclosed
#print axioms Rotor.Cert.Taylor.Steps.events
#print axioms Rotor.Cert.Taylor.trajectory_events
#print axioms Rotor.Cert.Taylor.ticks_exact
#print axioms Rotor.Cert.Taylor.point_ticks
#print axioms Rotor.Cert.Taylor.ticks_in
#print axioms Rotor.Cert.Taylor.within
#print axioms Rotor.Cert.Taylor.WithinStep.left
#print axioms Rotor.Cert.Taylor.WithinStep.right
#print axioms Rotor.Cert.Taylor.cell_local
#print axioms Rotor.Cert.Taylor.local_cell
#print axioms Rotor.Cert.Taylor.bound_time
#print axioms Rotor.Cert.Taylor.absolute
#print axioms Rotor.Cert.Taylor.reflect
#print axioms Rotor.Cert.Taylor.cell_directions
#print axioms Rotor.Cert.Taylor.sample
#print axioms Rotor.Cert.Taylor.Refines.precise
#print axioms Rotor.Cert.Taylor.Refines.events
#print axioms Rotor.Cert.event_refinements
#print axioms Rotor.Cert.fill_events
#print axioms Rotor.Cert.resolve_steps
#print axioms Rotor.Cert.certified_events
#print axioms Rotor.Cert.resolve_path
