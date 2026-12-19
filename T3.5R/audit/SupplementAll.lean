import T35GlobalAudit
import T35BasinsAudit
import T35EngAudit
import T35NumbersAudit
import T35JoinAudit
import CertRecheck
import JoinVerified
import JoinAll
import FrontierStatements
import T35ExpansionAudit
import T35ExpansionStatements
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
import Septic
import T35Audit
import T35BridgeAudit
import T35ExtensionAudit
import T35OddAudit
import T3Audit
import Lean.Util.CollectAxioms
import Lean.Elab.BuiltinCommand

/-! Confirm that all project modules load together and inventory the
axioms of every declaration in the imported project module data. -/

open Lean
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let expected := "Inverse Physical Uniqueness PicardTime AnalyticPicard AnalyticAxis AnalyticEnergy Shape SchwarzIntegral T2 SchwarzGlobal OddAxis SchwarzLow SchwarzJet OddJet Profile Transport BranchFlow LevelBranch OddOrbit OddAxisBarrier OddCharts OddPhase OddAxisDomain OddRealized OddRightOrder Return OddPeriodic SchwarzBridge OddVariation Pairing OddLowSign OddGain OddRoots OddRootsCases OddRootsPositive OddRootsHeight OddPrefix OddCandidates OddOrders HalfMap OddSection OddFirstReturn OddRootsLow OddJoin OddNegative Crossing Assemble OrbitBound Closing Correspondence Eligibility SectionOrder OrbitZero EndpointChart ShotDomain NaturalDomain AxisEscape AxisExit Heights SmallCount OddRootsCount OddGlobal OddRootsTail OddOrigin OddCycles OddIsolation OddRotateBase OddRotateEnd OddRotateFlow OddRotateSign OddFold OddEquality OddRootsParity OddRootsChange OddMain SharpOddLive SharpOddSigns DShape OddTwo OddFoldCurve OddMax OddDirection OddBifurcation DShield DClosed DSweep DCompact DOrder DCut DParameter DCoercive SharpOddB DFamily SharpOddStability SharpOddStabilityIter SharpOddSemi DClassification SharpOddTests SharpOddAttain DTheorem T35GlobalAudit BasinUp CapturePicard CaptureExtend BasinUpGlobal BasinClosed BasinHalf BasinTube BasinUpLimit BasinUpHit BasinTimes BasinUpCycle BasinSplit BasinUpFades BasinEntry BasinPairSigns BasinLimit BasinUpRay BasinGlobal BasinUpPlaneData BasinBoundary BasinUpScore BasinBarrier BasinUpGeometry BasinCurve BasinInvariant BasinRight BasinUpPlane BasinUpPaths BasinUpComponents BasinNesting BasinTheorem T35BasinsAudit RotorCapture RotorFlight Chains RotorLow RotorHigh RotorWindow CaptureEnergy CaptureLoad CaptureGlobal CaptureCompare CaptureScalar CaptureBound CaptureConfinement CaptureRest CaptureEvent CaptureReference CaptureTransport CapturePhysical CaptureTheorem CaptureUnique Enclosure CapturePlane CertCore CertFast CertLog CertSound CertDecode CertBlock01 CertBlock02 CertBlock03 CertBlock04 CertBlock05 CertBlock06 CertBlock07 CertBlock08 CertBlock09 CertBlock10 CertAll CertFacts EnclosureJet EnclosureBox EnclosureSeries CertReal CertEvents CaptureArc T35EngAudit CertJets TaylorTable CertJetBasic CertRecurrence TaylorJet TaylorWindow TaylorArc CertWindow TaylorRefineSpec CertJetProof CertWin01 CertWin02 CertWin03 CertWin04 CertWin05 CertWin06 CertWin07 CertWin08 CertWin09 CertWin10 CertAllWin TaylorEvents TaylorBounds TaylorRefine CertEndpoints T35NumbersAudit JoinGraph JoinFlight JoinRows JoinTable JoinComplete CertPath01 CertPath02 CertPath17 CertPath52 JoinInitial T35JoinAudit TaylorStatic TaylorStaticEq CertPath03 CertPath04 CertPath05 CertPath06 CertPath07 CertPath08 CertPath09 CertPath10 CertPath11 CertPath12 CertPath13 CertPath14 CertPath15 CertPath16 CertPath18 CertPath19 CertPath20 CertPath21 CertPath22 CertPath23 CertPath24 CertPath25 CertPath26 CertPath27 CertPath28 CertPath29 CertPath30 CertPath31 CertPath32 CertPath33 CertPath34 CertPath35 CertPath36 CertPath37 CertPath38 CertPath39 CertPath40 CertPath41 CertPath42 CertPath43 CertPath44 CertPath45 CertPath46 CertPath47 CertPath48 CertPath49 CertPath50 CertPath51 CertPath53 CertPath54 CertPath55 CertPath56 CertPath57 CertPath58 CertPath59 CertPath60 CertPath61 CertPath62 CertPath63 CertPath64 CertPath65 CertPath66 CertPath67 CertPath68 CertPath69 CertPath70 CertPath71 CertPath72 CertPath73 CertPath74 CertPath75 CertPath76 CertFull CertRecheck JoinVerified JoinAll FrontierStatements VarPicard VarAxis VarEnergy DoubleChart DoubleUnique MGradBase MGradWeight MGradHeight VarBridge MGradBeam MGradFormula MMomentForms MMomentLocal MMomentWeighted MomentChart MMomentRayleigh MMoment D2Moments DivideSlot DivideAnalytic WLeadOrbit WNormalize WLeadParam WLeadWork WLeadLam WLeadLimit MMomentCritical MMomentLead WLeadTail WLeadScale D3Threshold D3Branch EdgeData EdgeDerivative EdgeHolder EdgeOptimal EdgeTheorem D3Global WLeadABC D3Next WLeadQuadratic D3Expansion DriftLaw DriftEquation DriftEstimate WLeadParity WLeadBoundary WLeadCubic WLeadChart DriftPath DriftLimit EdgeNine EdgeNineLaw EdgeNineCore EdgeNineResult JointFold WLeadBranches WLeadEven JointEven JointModel JointJet WLeadAsymptotics WLeadSmooth MBranchSeries MCorrectionRay MCorrection WLeadDrift WLeadDriftFive WLeadDriftBranches MCorrectionTrack MCorrectionValues WLeadCompactLaw WLeadCompact MCorrectionCompact WLeadTilt MCorrectionTilt WLeadJoint MMean JointHessian JointDet WLeadDecreasing WLeadStationary WLeadTest JointUniform MScaleAlgebra MScaleSize MCorrectionPhysical MScale JointPositive MScaleJet JointSaddle MBranchChart MBranchExpansion MGradPositive MBranchSensitivity MMomentInterp MMomentThree MMomentBranch MMomentContinuation WLeadPatch SepticSaddle TurnBounds TurnApproach TurnScale TurnPassage TurnTail TurnCompare TurnUniversal TurnNormalize TurnFamily TurnTheorem TurnEndpoint TurnBalance TurnChain TurnConvex TurnResponse TurnFold TurnWall TurnTest TurnSample WLeadAppendix WLeadCycle WLeadPolar WLeadPolarIntegral WLeadPolarRadial T35ExpansionAudit T35ExpansionStatements MomentExtraRayleigh MomentExtraArc MomentExtraLimit MomentExtraTheorem MomentExtraMeasure MomentExtraComplete MomentExtraAudit NonicExtraLaw NonicExtraFlight NonicExtraChart NonicExtraResult NonicExtraAudit ReleaseExtraAccess ReleaseJetFactor ReleaseExtraChart ReleaseExtraInf ReleaseExtraLaw ReleaseJetSmooth ReleaseJetTrace ReleaseJetRegular ReleaseExtraTheorem ReleaseExtraGlobal ReleaseExtraAudit PeakExtraGlobal PeakExtraComplete PeakExtraAudit JointExtra EndExtraTrace EndExtraShield EndExtraContinuous EndExtraVariation EndExtraSign EndExtraOrder EndExtraResult EndExtraAudit ReleaseExtraImpact FoldExtraLow FoldExtraResult FoldExtraAudit SyncExample SyncExampleResult SyncExampleAudit SyncExampleFree Skew SkewExtraLyapunov SkewExtraResult SkewExtraAudit T35ClosurePathAudit SignCases LowProfile IntegralProfile ArcLink ArcSource FlowChain FlowBundle Multiplicity PhysicalBound TwoSides CrossTime TimeGraph Joining MainBound ScaleOrbit FirstReturn SharpTests WeakArc Corrected Attainment Septic Access Boundary Budget Excursion LimitSet T35Audit AnalyticSeptic EnclosureWitness T35BridgeAudit T35ExtensionAudit T35OddAudit OrbitThreshold Curvature Maxwell StrongC2 GaussSwitch PhysicalScale ScaledGauss ZeroCount FoldLimit Sector Grid Residual T3Audit".splitOn " "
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
