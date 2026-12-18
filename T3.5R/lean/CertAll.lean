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

namespace Rotor.Cert.Log

def records : List (Summary × List Nat) := [
  (s_outerA_01, r_outerA_01),
  (s_lowerA_01, r_lowerA_01),
  (s_lowerA_02, r_lowerA_02),
  (s_lowerA_03, r_lowerA_03),
  (s_lowerA_04, r_lowerA_04),
  (s_lowerA_05, r_lowerA_05),
  (s_lowerA_06, r_lowerA_06),
  (s_lowerA_07, r_lowerA_07),
  (s_lowerA_08, r_lowerA_08),
  (s_lowerA_09, r_lowerA_09),
  (s_lowerA_10, r_lowerA_10),
  (s_lowerA_11, r_lowerA_11),
  (s_lowerA_12, r_lowerA_12),
  (s_lowerA_13, r_lowerA_13),
  (s_lowerA_14, r_lowerA_14),
  (s_lowerA_15, r_lowerA_15),
  (s_smallA_01, r_smallA_01),
  (s_smallA_02, r_smallA_02),
  (s_smallA_03, r_smallA_03),
  (s_smallA_04, r_smallA_04),
  (s_smallA_05, r_smallA_05),
  (s_smallA_06, r_smallA_06),
  (s_smallA_07, r_smallA_07),
  (s_smallA_08, r_smallA_08),
  (s_smallA_09, r_smallA_09),
  (s_smallA_10, r_smallA_10),
  (s_smallA_11, r_smallA_11),
  (s_smallA_12, r_smallA_12),
  (s_smallA_13, r_smallA_13),
  (s_smallA_14, r_smallA_14),
  (s_smallA_15, r_smallA_15),
  (s_smallA_16, r_smallA_16),
  (s_smallA_17, r_smallA_17),
  (s_smallA_18, r_smallA_18),
  (s_smallA_19, r_smallA_19),
  (s_smallA_20, r_smallA_20),
  (s_smallA_21, r_smallA_21),
  (s_smallA_22, r_smallA_22),
  (s_smallA_23, r_smallA_23),
  (s_smallA_24, r_smallA_24),
  (s_smallA_25, r_smallA_25),
  (s_smallA_26, r_smallA_26),
  (s_smallA_27, r_smallA_27),
  (s_smallA_28, r_smallA_28),
  (s_smallA_29, r_smallA_29),
  (s_smallA_30, r_smallA_30),
  (s_smallA_31, r_smallA_31),
  (s_smallA_32, r_smallA_32),
  (s_smallA_33, r_smallA_33),
  (s_smallA_34, r_smallA_34),
  (s_smallA_35, r_smallA_35),
  (s_smallB_01, r_smallB_01),
  (s_smallB_02, r_smallB_02),
  (s_smallB_03, r_smallB_03),
  (s_smallB_04, r_smallB_04),
  (s_smallB_05, r_smallB_05),
  (s_smallB_06, r_smallB_06),
  (s_smallB_07, r_smallB_07),
  (s_smallB_08, r_smallB_08),
  (s_smallB_09, r_smallB_09),
  (s_smallB_10, r_smallB_10),
  (s_smallB_11, r_smallB_11),
  (s_smallB_12, r_smallB_12),
  (s_smallB_13, r_smallB_13),
  (s_smallB_14, r_smallB_14),
  (s_smallB_15, r_smallB_15),
  (s_smallB_16, r_smallB_16),
  (s_smallB_17, r_smallB_17),
  (s_smallB_18, r_smallB_18),
  (s_smallB_19, r_smallB_19),
  (s_smallB_20, r_smallB_20),
  (s_smallB_21, r_smallB_21),
  (s_smallB_22, r_smallB_22),
  (s_smallB_23, r_smallB_23),
  (s_smallB_24, r_smallB_24),
  (s_smallB_25, r_smallB_25)]

def totalSteps (data : List (Summary × List Nat)) : Nat := (data.map (fun a => a.1.count)).sum

theorem prepend {s : Summary} {r : List Nat} {as : List (Summary × List Nat)}
    (h : Fast.check s r = true)
    (hs : ∀ a ∈ as, Fast.check a.1 a.2 = true) :
    ∀ a ∈ (s,r)::as, Fast.check a.1 a.2 = true := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hm
  · exact h
  · exact hs _ hm

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
theorem all_checked : records.length = 76 ∧ totalSteps records = 15337 ∧
    ∀ a ∈ records, Fast.check a.1 a.2 = true := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  unfold records
  refine prepend checked_outerA_01 ?_
  refine prepend checked_lowerA_01 ?_
  refine prepend checked_lowerA_02 ?_
  refine prepend checked_lowerA_03 ?_
  refine prepend checked_lowerA_04 ?_
  refine prepend checked_lowerA_05 ?_
  refine prepend checked_lowerA_06 ?_
  refine prepend checked_lowerA_07 ?_
  refine prepend checked_lowerA_08 ?_
  refine prepend checked_lowerA_09 ?_
  refine prepend checked_lowerA_10 ?_
  refine prepend checked_lowerA_11 ?_
  refine prepend checked_lowerA_12 ?_
  refine prepend checked_lowerA_13 ?_
  refine prepend checked_lowerA_14 ?_
  refine prepend checked_lowerA_15 ?_
  refine prepend checked_smallA_01 ?_
  refine prepend checked_smallA_02 ?_
  refine prepend checked_smallA_03 ?_
  refine prepend checked_smallA_04 ?_
  refine prepend checked_smallA_05 ?_
  refine prepend checked_smallA_06 ?_
  refine prepend checked_smallA_07 ?_
  refine prepend checked_smallA_08 ?_
  refine prepend checked_smallA_09 ?_
  refine prepend checked_smallA_10 ?_
  refine prepend checked_smallA_11 ?_
  refine prepend checked_smallA_12 ?_
  refine prepend checked_smallA_13 ?_
  refine prepend checked_smallA_14 ?_
  refine prepend checked_smallA_15 ?_
  refine prepend checked_smallA_16 ?_
  refine prepend checked_smallA_17 ?_
  refine prepend checked_smallA_18 ?_
  refine prepend checked_smallA_19 ?_
  refine prepend checked_smallA_20 ?_
  refine prepend checked_smallA_21 ?_
  refine prepend checked_smallA_22 ?_
  refine prepend checked_smallA_23 ?_
  refine prepend checked_smallA_24 ?_
  refine prepend checked_smallA_25 ?_
  refine prepend checked_smallA_26 ?_
  refine prepend checked_smallA_27 ?_
  refine prepend checked_smallA_28 ?_
  refine prepend checked_smallA_29 ?_
  refine prepend checked_smallA_30 ?_
  refine prepend checked_smallA_31 ?_
  refine prepend checked_smallA_32 ?_
  refine prepend checked_smallA_33 ?_
  refine prepend checked_smallA_34 ?_
  refine prepend checked_smallA_35 ?_
  refine prepend checked_smallB_01 ?_
  refine prepend checked_smallB_02 ?_
  refine prepend checked_smallB_03 ?_
  refine prepend checked_smallB_04 ?_
  refine prepend checked_smallB_05 ?_
  refine prepend checked_smallB_06 ?_
  refine prepend checked_smallB_07 ?_
  refine prepend checked_smallB_08 ?_
  refine prepend checked_smallB_09 ?_
  refine prepend checked_smallB_10 ?_
  refine prepend checked_smallB_11 ?_
  refine prepend checked_smallB_12 ?_
  refine prepend checked_smallB_13 ?_
  refine prepend checked_smallB_14 ?_
  refine prepend checked_smallB_15 ?_
  refine prepend checked_smallB_16 ?_
  refine prepend checked_smallB_17 ?_
  refine prepend checked_smallB_18 ?_
  refine prepend checked_smallB_19 ?_
  refine prepend checked_smallB_20 ?_
  refine prepend checked_smallB_21 ?_
  refine prepend checked_smallB_22 ?_
  refine prepend checked_smallB_23 ?_
  refine prepend checked_smallB_24 ?_
  refine prepend checked_smallB_25 ?_
  simp

end Rotor.Cert.Log
#print axioms Rotor.Cert.Log.all_checked
