import Lean.Util.CollectAxioms
import Lean.Elab.BuiltinCommand

import PaperGlobal
import PaperAnalysis
import PaperImpact
import PaperRelease
import RotorAdd
import MomentExtraAudit
import NonicExtraAudit
import ReleaseExtraAudit
import PeakExtraAudit
import JointExtra
import EndExtraAudit
import ReleaseExtraImpact
import FoldExtraAudit
import SyncExampleAudit
import SyncExampleFree
import SkewExtraAudit
import T35ClosurePathAudit
import DTheorem
import BasinTheorem
import D2Moments
import D3Global
import D3Expansion
import MMomentContinuation
import SepticSaddle
import JoinAll

/-! Types and axiom dependencies of the results and selected supporting facts. -/

#check Rotor.OddOrbit.main
#print axioms Rotor.OddOrbit.main
#check Rotor.OddOrbit.original_orbit
#print axioms Rotor.OddOrbit.original_orbit
#check Rotor.OddOrbit.physical_multiplicity
#print axioms Rotor.OddOrbit.physical_multiplicity
#check Rotor.OddOrbit.SolvesAt.mechanical
#print axioms Rotor.OddOrbit.SolvesAt.mechanical
#check Rotor.PaperAnalysis.mixed_examples
#print axioms Rotor.PaperAnalysis.mixed_examples
#check Rotor.DGlobal.global_diagram
#print axioms Rotor.DGlobal.global_diagram
#check Rotor.DGlobal.sharp_two
#print axioms Rotor.DGlobal.sharp_two
#check Rotor.DGlobal.physical_frontier
#print axioms Rotor.DGlobal.physical_frontier
#check Rotor.DGlobal.peak_theorem
#print axioms Rotor.DGlobal.peak_theorem
#check Rotor.FoldChart.positive
#print axioms Rotor.FoldChart.positive
#check Rotor.FoldChart.negative
#print axioms Rotor.FoldChart.negative
#check Rotor.DGlobal.zero_attractor
#print axioms Rotor.DGlobal.zero_attractor
#check Rotor.DGlobal.Bstar_slope
#print axioms Rotor.DGlobal.Bstar_slope
#check Rotor.DGlobal.Sweep.positive_tail
#print axioms Rotor.DGlobal.Sweep.positive_tail
#check Rotor.DGlobal.Partition.hidden
#print axioms Rotor.DGlobal.Partition.hidden
#check Rotor.DGlobal.coeff.stable_rest
#print axioms Rotor.DGlobal.coeff.stable_rest
#check Rotor.DGlobal.coeff.global_rest
#print axioms Rotor.DGlobal.coeff.global_rest
#check Rotor.DGlobal.coeff.destination
#print axioms Rotor.DGlobal.coeff.destination
#check Rotor.DGlobal.coeff.forward_bounded
#print axioms Rotor.DGlobal.coeff.forward_bounded
#check Rotor.EndTrace.shooting
#print axioms Rotor.EndTrace.shooting
#check Rotor.MGrad.section_five_complete
#print axioms Rotor.MGrad.section_five_complete
#check Rotor.MGrad.beam_integral
#print axioms Rotor.MGrad.beam_integral
#check Rotor.MGrad.factor_end
#print axioms Rotor.MGrad.factor_end
#check Rotor.MGrad.Germ.unique
#print axioms Rotor.MGrad.Germ.unique
#check Rotor.PaperAnalysis.fold_slopes
#print axioms Rotor.PaperAnalysis.fold_slopes
#check Rotor.PaperAnalysis.constant_shift
#print axioms Rotor.PaperAnalysis.constant_shift
#check Rotor.PaperAnalysis.identify_direction
#print axioms Rotor.PaperAnalysis.identify_direction
#check Rotor.WLead.section_six
#print axioms Rotor.WLead.section_six
#check Rotor.WLead.refined_D3
#print axioms Rotor.WLead.refined_D3
#check Rotor.PaperAnalysis.all_monomials
#print axioms Rotor.PaperAnalysis.all_monomials
#check Rotor.WLead.lam_formula
#print axioms Rotor.WLead.lam_formula
#check Rotor.WLead.harmonic_moment
#print axioms Rotor.WLead.harmonic_moment
#check Rotor.WLead.second_formula
#print axioms Rotor.WLead.second_formula
#check Rotor.WLead.third_formula
#print axioms Rotor.WLead.third_formula
#check Rotor.Ninth.classification
#print axioms Rotor.Ninth.classification
#check Rotor.Ninth.two_rays
#print axioms Rotor.Ninth.two_rays
#check Rotor.WLead.analytic_three
#print axioms Rotor.WLead.analytic_three
#check Rotor.Joint.theorem_seven
#print axioms Rotor.Joint.theorem_seven
#check Rotor.Joint.open_saddle
#print axioms Rotor.Joint.open_saddle
#check Rotor.PaperAnalysis.septic_scaling
#print axioms Rotor.PaperAnalysis.septic_scaling
#check Rotor.Drift.Seventh.physicalB
#print axioms Rotor.Drift.Seventh.physicalB
#check Rotor.PaperAnalysis.septic_drift
#print axioms Rotor.PaperAnalysis.septic_drift
#check Rotor.Drift.Tilt.correctedC
#print axioms Rotor.Drift.Tilt.correctedC
#check Rotor.Drift.Tilt.det_coefficient
#print axioms Rotor.Drift.Tilt.det_coefficient
#check Rotor.Ninth.uniform_correction
#print axioms Rotor.Ninth.uniform_correction
#check Rotor.Ninth.critical_ray
#print axioms Rotor.Ninth.critical_ray
#check Rotor.Ninth.classified_rays
#print axioms Rotor.Ninth.classified_rays
#check Rotor.Release.theorem_eight
#print axioms Rotor.Release.theorem_eight
#check Rotor.Release.physical_test
#print axioms Rotor.Release.physical_test
#check Rotor.Release.speed_strict
#print axioms Rotor.Release.speed_strict
#check Rotor.Release.high_release
#print axioms Rotor.Release.high_release
#check Rotor.Release.fixed_strength_det
#print axioms Rotor.Release.fixed_strength_det
#check Rotor.Release.septic_active_limit
#print axioms Rotor.Release.septic_active_limit
#check Rotor.ReleaseJet.det3_limit
#print axioms Rotor.ReleaseJet.det3_limit
#check Rotor.Release.two_tests
#print axioms Rotor.Release.two_tests
#check Rotor.OddOrbit.live.branchSum_deriv
#print axioms Rotor.OddOrbit.live.branchSum_deriv
#check Rotor.OddOrbit.live.strict_sum
#print axioms Rotor.OddOrbit.live.strict_sum
#check Rotor.OddOrbit.live.axis_gt_turn
#print axioms Rotor.OddOrbit.live.axis_gt_turn
#check Rotor.Release.impact_gt_release
#print axioms Rotor.Release.impact_gt_release
#check Rotor.Release.mechanical_iff
#print axioms Rotor.Release.mechanical_iff
#check Rotor.Release.mechanical_evolution
#print axioms Rotor.Release.mechanical_evolution
#check Rotor.Release.mechanical_tests
#print axioms Rotor.Release.mechanical_tests
#check Rotor.Supplement.forward
#print axioms Rotor.Supplement.forward
#check Rotor.Join.all_verified
#print axioms Rotor.Join.all_verified
#check Rotor.Supplement.nominal_contrast
#print axioms Rotor.Supplement.nominal_contrast
#check Rotor.Supplement.row_totals
#print axioms Rotor.Supplement.row_totals
#check Rotor.Supplement.stop_margin
#print axioms Rotor.Supplement.stop_margin
#check Rotor.Skew.arbitrary_initial
#print axioms Rotor.Skew.arbitrary_initial
#check Rotor.Supplement.harmonic_loads
#print axioms Rotor.Supplement.harmonic_loads
#check Rotor.Supplement.damping_data
#print axioms Rotor.Supplement.damping_data
#check Rotor.Supplement.aux_bound
#print axioms Rotor.Supplement.aux_bound
#check Rotor.Supplement.second_speed
#print axioms Rotor.Supplement.second_speed
#check Rotor.Supplement.smallA_example
#print axioms Rotor.Supplement.smallA_example
#check Rotor.Supplement.rest_friction
#print axioms Rotor.Supplement.rest_friction
#check Rotor.Supplement.first_energy
#print axioms Rotor.Supplement.first_energy
#check Rotor.Supplement.difference_law
#print axioms Rotor.Supplement.difference_law
#check Rotor.Supplement.strip_polynomials
#print axioms Rotor.Supplement.strip_polynomials
#check Rotor.Supplement.positive_strip
#print axioms Rotor.Supplement.positive_strip
#check Rotor.Supplement.clock_small
#print axioms Rotor.Supplement.clock_small
#check Rotor.Supplement.clock_large
#print axioms Rotor.Supplement.clock_large
#check Rotor.Supplement.B_strict
#print axioms Rotor.Supplement.B_strict
#check Rotor.Supplement.decay_estimate
#print axioms Rotor.Supplement.decay_estimate
#check Rotor.Supplement.sample_attained
#print axioms Rotor.Supplement.sample_attained
#check Rotor.Supplement.modal_travel
#print axioms Rotor.Supplement.modal_travel
#check Rotor.Supplement.sample_bounds
#print axioms Rotor.Supplement.sample_bounds
#check Rotor.Supplement.sample_low
#print axioms Rotor.Supplement.sample_low
#check Rotor.Supplement.sample_high
#print axioms Rotor.Supplement.sample_high
#check Rotor.Supplement.sample_rows
#print axioms Rotor.Supplement.sample_rows
#check Rotor.Supplement.forward_sync
#print axioms Rotor.Supplement.forward_sync
#check Rotor.Sync.verified
#print axioms Rotor.Sync.verified
#check Rotor.Sync.example_8000
#print axioms Rotor.Sync.example_8000
#check Rotor.Sync.independent
#print axioms Rotor.Sync.independent
#check Rotor.Supplement.scales
#print axioms Rotor.Supplement.scales
#check Rotor.Supplement.sample_sync
#print axioms Rotor.Supplement.sample_sync
#check Rotor.Supplement.first_projection_nm
#print axioms Rotor.Supplement.first_projection_nm
#check Rotor.Supplement.translated
#print axioms Rotor.Supplement.translated
#check Rotor.Supplement.first_variation
#print axioms Rotor.Supplement.first_variation

/-! Predicates appearing in the types above. -/
#print Rotor.DGlobal.Frontier
#print Rotor.DGlobal.Diagram
#print Rotor.DGlobal.PhaseFrontier
#print Rotor.DGlobal.PhaseDiagram
#print Rotor.OddSharp.Realizes
#print Rotor.MGrad.Germ
#print Rotor.MMoment.Represents
#print Rotor.MMoment.Conclusions
#print Rotor.MMoment.BothBounds
#print Rotor.WLead.BoundaryAndSharpness
#print Rotor.Edge.Regularity
#print Rotor.Drift.Expansion
#print Rotor.WLead.Track
#print Rotor.Joint.PhysicalGraph
#print Rotor.Joint.Signs
#print Rotor.Joint.Scale
#print Rotor.Release.Chart
#print Rotor.ReleaseJet.Regular
#print Rotor.Release.ReleaseTest
#print Rotor.Release.ImpactTest
#print Rotor.Release.MechanicalAt
#print Rotor.Release.ordinate
#print Rotor.Release.toMechanical
#print Rotor.Release.ThreeOutcomes
#print Rotor.Release.MechanicalTests
#print Rotor.Trap.Load
#print Rotor.Trap.Physical
#print Rotor.Sync.Outcome
#print Rotor.Trap.Calibration
#print Rotor.Trap.Shock
#print Rotor.Trap.Response
#print Rotor.Join.Mechanical
#print Rotor.Supplement.Sampling
#print Rotor.Supplement.sampledPeak
#print Rotor.Supplement.Readout

/-! Inventory the five paper modules separately. -/
open Lean
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let expected := "PaperGlobal PaperAnalysis PaperImpact PaperRelease RotorAdd".splitOn " "
  for s in expected do
    let some i := env.getModuleIdx? s.toName | throwError "Missing module {s}"
    let ds := env.header.moduleData[i.toNat]!
    IO.println s!"module {s} {ds.constants.size}"
    for ci in ds.constants do
      if let .axiomInfo .. := ci then throwError "New axiom {ci.name}"
      unless env.contains ci.name do throwError "Missing declaration {ci.name}"
      let kind := match ci with
        | .thmInfo .. => "theorem"
        | .opaqueInfo .. => "opaque"
        | .inductInfo .. => "inductive"
        | .ctorInfo .. => "constructor"
        | .recInfo .. => "recursor"
        | .defnInfo .. => "definition"
        | _ => "other"
      let safety := if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial" else "safe"
      let deps ← collectAxioms ci.name
      let list := String.intercalate "," (deps.toList.map toString)
      IO.println s!"constant\t{s}\t{kind}\t{ci.name}\t{list}\t{safety}"
  IO.println s!"all {expected.length} modules loaded"
