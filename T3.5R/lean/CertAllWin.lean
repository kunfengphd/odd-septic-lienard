import CertAll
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

namespace Rotor.Cert.Log

theorem prepend_event {s : Summary} {r : List Nat} {as : List (Summary × List Nat)}
    (h : Fast.refined s r = true)
    (hs : ∀ a ∈ as, Fast.refined a.1 a.2 = true) :
    ∀ a ∈ (s,r)::as, Fast.refined a.1 a.2 = true := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · exact h
  · exact hs _ hm

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
theorem all_event_jets : ∀ a ∈ records, Fast.refined a.1 a.2 = true := by
  unfold records
  refine prepend_event event_outerA_01 ?_
  refine prepend_event event_lowerA_01 ?_
  refine prepend_event event_lowerA_02 ?_
  refine prepend_event event_lowerA_03 ?_
  refine prepend_event event_lowerA_04 ?_
  refine prepend_event event_lowerA_05 ?_
  refine prepend_event event_lowerA_06 ?_
  refine prepend_event event_lowerA_07 ?_
  refine prepend_event event_lowerA_08 ?_
  refine prepend_event event_lowerA_09 ?_
  refine prepend_event event_lowerA_10 ?_
  refine prepend_event event_lowerA_11 ?_
  refine prepend_event event_lowerA_12 ?_
  refine prepend_event event_lowerA_13 ?_
  refine prepend_event event_lowerA_14 ?_
  refine prepend_event event_lowerA_15 ?_
  refine prepend_event event_smallA_01 ?_
  refine prepend_event event_smallA_02 ?_
  refine prepend_event event_smallA_03 ?_
  refine prepend_event event_smallA_04 ?_
  refine prepend_event event_smallA_05 ?_
  refine prepend_event event_smallA_06 ?_
  refine prepend_event event_smallA_07 ?_
  refine prepend_event event_smallA_08 ?_
  refine prepend_event event_smallA_09 ?_
  refine prepend_event event_smallA_10 ?_
  refine prepend_event event_smallA_11 ?_
  refine prepend_event event_smallA_12 ?_
  refine prepend_event event_smallA_13 ?_
  refine prepend_event event_smallA_14 ?_
  refine prepend_event event_smallA_15 ?_
  refine prepend_event event_smallA_16 ?_
  refine prepend_event event_smallA_17 ?_
  refine prepend_event event_smallA_18 ?_
  refine prepend_event event_smallA_19 ?_
  refine prepend_event event_smallA_20 ?_
  refine prepend_event event_smallA_21 ?_
  refine prepend_event event_smallA_22 ?_
  refine prepend_event event_smallA_23 ?_
  refine prepend_event event_smallA_24 ?_
  refine prepend_event event_smallA_25 ?_
  refine prepend_event event_smallA_26 ?_
  refine prepend_event event_smallA_27 ?_
  refine prepend_event event_smallA_28 ?_
  refine prepend_event event_smallA_29 ?_
  refine prepend_event event_smallA_30 ?_
  refine prepend_event event_smallA_31 ?_
  refine prepend_event event_smallA_32 ?_
  refine prepend_event event_smallA_33 ?_
  refine prepend_event event_smallA_34 ?_
  refine prepend_event event_smallA_35 ?_
  refine prepend_event event_smallB_01 ?_
  refine prepend_event event_smallB_02 ?_
  refine prepend_event event_smallB_03 ?_
  refine prepend_event event_smallB_04 ?_
  refine prepend_event event_smallB_05 ?_
  refine prepend_event event_smallB_06 ?_
  refine prepend_event event_smallB_07 ?_
  refine prepend_event event_smallB_08 ?_
  refine prepend_event event_smallB_09 ?_
  refine prepend_event event_smallB_10 ?_
  refine prepend_event event_smallB_11 ?_
  refine prepend_event event_smallB_12 ?_
  refine prepend_event event_smallB_13 ?_
  refine prepend_event event_smallB_14 ?_
  refine prepend_event event_smallB_15 ?_
  refine prepend_event event_smallB_16 ?_
  refine prepend_event event_smallB_17 ?_
  refine prepend_event event_smallB_18 ?_
  refine prepend_event event_smallB_19 ?_
  refine prepend_event event_smallB_20 ?_
  refine prepend_event event_smallB_21 ?_
  refine prepend_event event_smallB_22 ?_
  refine prepend_event event_smallB_23 ?_
  refine prepend_event event_smallB_24 ?_
  refine prepend_event event_smallB_25 ?_
  simp

end Rotor.Cert.Log
#print axioms Rotor.Cert.Log.all_event_jets
