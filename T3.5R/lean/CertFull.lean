import CertEndpoints
import CertPath01
import CertPath02
import CertPath03
import CertPath04
import CertPath05
import CertPath06
import CertPath07
import CertPath08
import CertPath09
import CertPath10
import CertPath11
import CertPath12
import CertPath13
import CertPath14
import CertPath15
import CertPath16
import CertPath17
import CertPath18
import CertPath19
import CertPath20
import CertPath21
import CertPath22
import CertPath23
import CertPath24
import CertPath25
import CertPath26
import CertPath27
import CertPath28
import CertPath29
import CertPath30
import CertPath31
import CertPath32
import CertPath33
import CertPath34
import CertPath35
import CertPath36
import CertPath37
import CertPath38
import CertPath39
import CertPath40
import CertPath41
import CertPath42
import CertPath43
import CertPath44
import CertPath45
import CertPath46
import CertPath47
import CertPath48
import CertPath49
import CertPath50
import CertPath51
import CertPath52
import CertPath53
import CertPath54
import CertPath55
import CertPath56
import CertPath57
import CertPath58
import CertPath59
import CertPath60
import CertPath61
import CertPath62
import CertPath63
import CertPath64
import CertPath65
import CertPath66
import CertPath67
import CertPath68
import CertPath69
import CertPath70
import CertPath71
import CertPath72
import CertPath73
import CertPath74
import CertPath75
import CertPath76

namespace Rotor.Cert
open Log

theorem prependFull {s : Summary} {r : List Nat} {as : List (Summary × List Nat)}
    (h : Resolves s) (hs : ∀ a ∈ as, Resolves a.1) :
    ∀ a ∈ (s,r)::as, Resolves a.1 := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · exact h
  · exact hs _ hm

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000
theorem resolvedFull_outerA_01 : Resolves s_outerA_01 :=
  resolve_path checked_outerA_01 event_outerA_01 path_outerA_01
theorem resolvedFull_lowerA_01 : Resolves s_lowerA_01 :=
  resolve_path checked_lowerA_01 event_lowerA_01 path_lowerA_01
theorem resolvedFull_lowerA_02 : Resolves s_lowerA_02 :=
  resolve_path checked_lowerA_02 event_lowerA_02 path_lowerA_02
theorem resolvedFull_lowerA_03 : Resolves s_lowerA_03 :=
  resolve_path checked_lowerA_03 event_lowerA_03 path_lowerA_03
theorem resolvedFull_lowerA_04 : Resolves s_lowerA_04 :=
  resolve_path checked_lowerA_04 event_lowerA_04 path_lowerA_04
theorem resolvedFull_lowerA_05 : Resolves s_lowerA_05 :=
  resolve_path checked_lowerA_05 event_lowerA_05 path_lowerA_05
theorem resolvedFull_lowerA_06 : Resolves s_lowerA_06 :=
  resolve_path checked_lowerA_06 event_lowerA_06 path_lowerA_06
theorem resolvedFull_lowerA_07 : Resolves s_lowerA_07 :=
  resolve_path checked_lowerA_07 event_lowerA_07 path_lowerA_07
theorem resolvedFull_lowerA_08 : Resolves s_lowerA_08 :=
  resolve_path checked_lowerA_08 event_lowerA_08 path_lowerA_08
theorem resolvedFull_lowerA_09 : Resolves s_lowerA_09 :=
  resolve_path checked_lowerA_09 event_lowerA_09 path_lowerA_09
theorem resolvedFull_lowerA_10 : Resolves s_lowerA_10 :=
  resolve_path checked_lowerA_10 event_lowerA_10 path_lowerA_10
theorem resolvedFull_lowerA_11 : Resolves s_lowerA_11 :=
  resolve_path checked_lowerA_11 event_lowerA_11 path_lowerA_11
theorem resolvedFull_lowerA_12 : Resolves s_lowerA_12 :=
  resolve_path checked_lowerA_12 event_lowerA_12 path_lowerA_12
theorem resolvedFull_lowerA_13 : Resolves s_lowerA_13 :=
  resolve_path checked_lowerA_13 event_lowerA_13 path_lowerA_13
theorem resolvedFull_lowerA_14 : Resolves s_lowerA_14 :=
  resolve_path checked_lowerA_14 event_lowerA_14 path_lowerA_14
theorem resolvedFull_lowerA_15 : Resolves s_lowerA_15 :=
  resolve_path checked_lowerA_15 event_lowerA_15 path_lowerA_15
theorem resolvedFull_smallA_01 : Resolves s_smallA_01 :=
  resolve_path checked_smallA_01 event_smallA_01 path_smallA_01
theorem resolvedFull_smallA_02 : Resolves s_smallA_02 :=
  resolve_path checked_smallA_02 event_smallA_02 path_smallA_02
theorem resolvedFull_smallA_03 : Resolves s_smallA_03 :=
  resolve_path checked_smallA_03 event_smallA_03 path_smallA_03
theorem resolvedFull_smallA_04 : Resolves s_smallA_04 :=
  resolve_path checked_smallA_04 event_smallA_04 path_smallA_04
theorem resolvedFull_smallA_05 : Resolves s_smallA_05 :=
  resolve_path checked_smallA_05 event_smallA_05 path_smallA_05
theorem resolvedFull_smallA_06 : Resolves s_smallA_06 :=
  resolve_path checked_smallA_06 event_smallA_06 path_smallA_06
theorem resolvedFull_smallA_07 : Resolves s_smallA_07 :=
  resolve_path checked_smallA_07 event_smallA_07 path_smallA_07
theorem resolvedFull_smallA_08 : Resolves s_smallA_08 :=
  resolve_path checked_smallA_08 event_smallA_08 path_smallA_08
theorem resolvedFull_smallA_09 : Resolves s_smallA_09 :=
  resolve_path checked_smallA_09 event_smallA_09 path_smallA_09
theorem resolvedFull_smallA_10 : Resolves s_smallA_10 :=
  resolve_path checked_smallA_10 event_smallA_10 path_smallA_10
theorem resolvedFull_smallA_11 : Resolves s_smallA_11 :=
  resolve_path checked_smallA_11 event_smallA_11 path_smallA_11
theorem resolvedFull_smallA_12 : Resolves s_smallA_12 :=
  resolve_path checked_smallA_12 event_smallA_12 path_smallA_12
theorem resolvedFull_smallA_13 : Resolves s_smallA_13 :=
  resolve_path checked_smallA_13 event_smallA_13 path_smallA_13
theorem resolvedFull_smallA_14 : Resolves s_smallA_14 :=
  resolve_path checked_smallA_14 event_smallA_14 path_smallA_14
theorem resolvedFull_smallA_15 : Resolves s_smallA_15 :=
  resolve_path checked_smallA_15 event_smallA_15 path_smallA_15
theorem resolvedFull_smallA_16 : Resolves s_smallA_16 :=
  resolve_path checked_smallA_16 event_smallA_16 path_smallA_16
theorem resolvedFull_smallA_17 : Resolves s_smallA_17 :=
  resolve_path checked_smallA_17 event_smallA_17 path_smallA_17
theorem resolvedFull_smallA_18 : Resolves s_smallA_18 :=
  resolve_path checked_smallA_18 event_smallA_18 path_smallA_18
theorem resolvedFull_smallA_19 : Resolves s_smallA_19 :=
  resolve_path checked_smallA_19 event_smallA_19 path_smallA_19
theorem resolvedFull_smallA_20 : Resolves s_smallA_20 :=
  resolve_path checked_smallA_20 event_smallA_20 path_smallA_20
theorem resolvedFull_smallA_21 : Resolves s_smallA_21 :=
  resolve_path checked_smallA_21 event_smallA_21 path_smallA_21
theorem resolvedFull_smallA_22 : Resolves s_smallA_22 :=
  resolve_path checked_smallA_22 event_smallA_22 path_smallA_22
theorem resolvedFull_smallA_23 : Resolves s_smallA_23 :=
  resolve_path checked_smallA_23 event_smallA_23 path_smallA_23
theorem resolvedFull_smallA_24 : Resolves s_smallA_24 :=
  resolve_path checked_smallA_24 event_smallA_24 path_smallA_24
theorem resolvedFull_smallA_25 : Resolves s_smallA_25 :=
  resolve_path checked_smallA_25 event_smallA_25 path_smallA_25
theorem resolvedFull_smallA_26 : Resolves s_smallA_26 :=
  resolve_path checked_smallA_26 event_smallA_26 path_smallA_26
theorem resolvedFull_smallA_27 : Resolves s_smallA_27 :=
  resolve_path checked_smallA_27 event_smallA_27 path_smallA_27
theorem resolvedFull_smallA_28 : Resolves s_smallA_28 :=
  resolve_path checked_smallA_28 event_smallA_28 path_smallA_28
theorem resolvedFull_smallA_29 : Resolves s_smallA_29 :=
  resolve_path checked_smallA_29 event_smallA_29 path_smallA_29
theorem resolvedFull_smallA_30 : Resolves s_smallA_30 :=
  resolve_path checked_smallA_30 event_smallA_30 path_smallA_30
theorem resolvedFull_smallA_31 : Resolves s_smallA_31 :=
  resolve_path checked_smallA_31 event_smallA_31 path_smallA_31
theorem resolvedFull_smallA_32 : Resolves s_smallA_32 :=
  resolve_path checked_smallA_32 event_smallA_32 path_smallA_32
theorem resolvedFull_smallA_33 : Resolves s_smallA_33 :=
  resolve_path checked_smallA_33 event_smallA_33 path_smallA_33
theorem resolvedFull_smallA_34 : Resolves s_smallA_34 :=
  resolve_path checked_smallA_34 event_smallA_34 path_smallA_34
theorem resolvedFull_smallA_35 : Resolves s_smallA_35 :=
  resolve_path checked_smallA_35 event_smallA_35 path_smallA_35
theorem resolvedFull_smallB_01 : Resolves s_smallB_01 :=
  resolve_path checked_smallB_01 event_smallB_01 path_smallB_01
theorem resolvedFull_smallB_02 : Resolves s_smallB_02 :=
  resolve_path checked_smallB_02 event_smallB_02 path_smallB_02
theorem resolvedFull_smallB_03 : Resolves s_smallB_03 :=
  resolve_path checked_smallB_03 event_smallB_03 path_smallB_03
theorem resolvedFull_smallB_04 : Resolves s_smallB_04 :=
  resolve_path checked_smallB_04 event_smallB_04 path_smallB_04
theorem resolvedFull_smallB_05 : Resolves s_smallB_05 :=
  resolve_path checked_smallB_05 event_smallB_05 path_smallB_05
theorem resolvedFull_smallB_06 : Resolves s_smallB_06 :=
  resolve_path checked_smallB_06 event_smallB_06 path_smallB_06
theorem resolvedFull_smallB_07 : Resolves s_smallB_07 :=
  resolve_path checked_smallB_07 event_smallB_07 path_smallB_07
theorem resolvedFull_smallB_08 : Resolves s_smallB_08 :=
  resolve_path checked_smallB_08 event_smallB_08 path_smallB_08
theorem resolvedFull_smallB_09 : Resolves s_smallB_09 :=
  resolve_path checked_smallB_09 event_smallB_09 path_smallB_09
theorem resolvedFull_smallB_10 : Resolves s_smallB_10 :=
  resolve_path checked_smallB_10 event_smallB_10 path_smallB_10
theorem resolvedFull_smallB_11 : Resolves s_smallB_11 :=
  resolve_path checked_smallB_11 event_smallB_11 path_smallB_11
theorem resolvedFull_smallB_12 : Resolves s_smallB_12 :=
  resolve_path checked_smallB_12 event_smallB_12 path_smallB_12
theorem resolvedFull_smallB_13 : Resolves s_smallB_13 :=
  resolve_path checked_smallB_13 event_smallB_13 path_smallB_13
theorem resolvedFull_smallB_14 : Resolves s_smallB_14 :=
  resolve_path checked_smallB_14 event_smallB_14 path_smallB_14
theorem resolvedFull_smallB_15 : Resolves s_smallB_15 :=
  resolve_path checked_smallB_15 event_smallB_15 path_smallB_15
theorem resolvedFull_smallB_16 : Resolves s_smallB_16 :=
  resolve_path checked_smallB_16 event_smallB_16 path_smallB_16
theorem resolvedFull_smallB_17 : Resolves s_smallB_17 :=
  resolve_path checked_smallB_17 event_smallB_17 path_smallB_17
theorem resolvedFull_smallB_18 : Resolves s_smallB_18 :=
  resolve_path checked_smallB_18 event_smallB_18 path_smallB_18
theorem resolvedFull_smallB_19 : Resolves s_smallB_19 :=
  resolve_path checked_smallB_19 event_smallB_19 path_smallB_19
theorem resolvedFull_smallB_20 : Resolves s_smallB_20 :=
  resolve_path checked_smallB_20 event_smallB_20 path_smallB_20
theorem resolvedFull_smallB_21 : Resolves s_smallB_21 :=
  resolve_path checked_smallB_21 event_smallB_21 path_smallB_21
theorem resolvedFull_smallB_22 : Resolves s_smallB_22 :=
  resolve_path checked_smallB_22 event_smallB_22 path_smallB_22
theorem resolvedFull_smallB_23 : Resolves s_smallB_23 :=
  resolve_path checked_smallB_23 event_smallB_23 path_smallB_23
theorem resolvedFull_smallB_24 : Resolves s_smallB_24 :=
  resolve_path checked_smallB_24 event_smallB_24 path_smallB_24
theorem resolvedFull_smallB_25 : Resolves s_smallB_25 :=
  resolve_path checked_smallB_25 event_smallB_25 path_smallB_25

theorem full_records : ∀ a ∈ Log.records, Resolves a.1 := by
  unfold Log.records
  refine prependFull resolvedFull_outerA_01 ?_
  refine prependFull resolvedFull_lowerA_01 ?_
  refine prependFull resolvedFull_lowerA_02 ?_
  refine prependFull resolvedFull_lowerA_03 ?_
  refine prependFull resolvedFull_lowerA_04 ?_
  refine prependFull resolvedFull_lowerA_05 ?_
  refine prependFull resolvedFull_lowerA_06 ?_
  refine prependFull resolvedFull_lowerA_07 ?_
  refine prependFull resolvedFull_lowerA_08 ?_
  refine prependFull resolvedFull_lowerA_09 ?_
  refine prependFull resolvedFull_lowerA_10 ?_
  refine prependFull resolvedFull_lowerA_11 ?_
  refine prependFull resolvedFull_lowerA_12 ?_
  refine prependFull resolvedFull_lowerA_13 ?_
  refine prependFull resolvedFull_lowerA_14 ?_
  refine prependFull resolvedFull_lowerA_15 ?_
  refine prependFull resolvedFull_smallA_01 ?_
  refine prependFull resolvedFull_smallA_02 ?_
  refine prependFull resolvedFull_smallA_03 ?_
  refine prependFull resolvedFull_smallA_04 ?_
  refine prependFull resolvedFull_smallA_05 ?_
  refine prependFull resolvedFull_smallA_06 ?_
  refine prependFull resolvedFull_smallA_07 ?_
  refine prependFull resolvedFull_smallA_08 ?_
  refine prependFull resolvedFull_smallA_09 ?_
  refine prependFull resolvedFull_smallA_10 ?_
  refine prependFull resolvedFull_smallA_11 ?_
  refine prependFull resolvedFull_smallA_12 ?_
  refine prependFull resolvedFull_smallA_13 ?_
  refine prependFull resolvedFull_smallA_14 ?_
  refine prependFull resolvedFull_smallA_15 ?_
  refine prependFull resolvedFull_smallA_16 ?_
  refine prependFull resolvedFull_smallA_17 ?_
  refine prependFull resolvedFull_smallA_18 ?_
  refine prependFull resolvedFull_smallA_19 ?_
  refine prependFull resolvedFull_smallA_20 ?_
  refine prependFull resolvedFull_smallA_21 ?_
  refine prependFull resolvedFull_smallA_22 ?_
  refine prependFull resolvedFull_smallA_23 ?_
  refine prependFull resolvedFull_smallA_24 ?_
  refine prependFull resolvedFull_smallA_25 ?_
  refine prependFull resolvedFull_smallA_26 ?_
  refine prependFull resolvedFull_smallA_27 ?_
  refine prependFull resolvedFull_smallA_28 ?_
  refine prependFull resolvedFull_smallA_29 ?_
  refine prependFull resolvedFull_smallA_30 ?_
  refine prependFull resolvedFull_smallA_31 ?_
  refine prependFull resolvedFull_smallA_32 ?_
  refine prependFull resolvedFull_smallA_33 ?_
  refine prependFull resolvedFull_smallA_34 ?_
  refine prependFull resolvedFull_smallA_35 ?_
  refine prependFull resolvedFull_smallB_01 ?_
  refine prependFull resolvedFull_smallB_02 ?_
  refine prependFull resolvedFull_smallB_03 ?_
  refine prependFull resolvedFull_smallB_04 ?_
  refine prependFull resolvedFull_smallB_05 ?_
  refine prependFull resolvedFull_smallB_06 ?_
  refine prependFull resolvedFull_smallB_07 ?_
  refine prependFull resolvedFull_smallB_08 ?_
  refine prependFull resolvedFull_smallB_09 ?_
  refine prependFull resolvedFull_smallB_10 ?_
  refine prependFull resolvedFull_smallB_11 ?_
  refine prependFull resolvedFull_smallB_12 ?_
  refine prependFull resolvedFull_smallB_13 ?_
  refine prependFull resolvedFull_smallB_14 ?_
  refine prependFull resolvedFull_smallB_15 ?_
  refine prependFull resolvedFull_smallB_16 ?_
  refine prependFull resolvedFull_smallB_17 ?_
  refine prependFull resolvedFull_smallB_18 ?_
  refine prependFull resolvedFull_smallB_19 ?_
  refine prependFull resolvedFull_smallB_20 ?_
  refine prependFull resolvedFull_smallB_21 ?_
  refine prependFull resolvedFull_smallB_22 ?_
  refine prependFull resolvedFull_smallB_23 ?_
  refine prependFull resolvedFull_smallB_24 ?_
  refine prependFull resolvedFull_smallB_25 ?_
  simp

end Rotor.Cert
#print axioms Rotor.Cert.full_records
