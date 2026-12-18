import JoinVerified
import CaptureUnique

/-! One kernel theorem for both the numerical record and physical solutions. -/
namespace Rotor.Join
open Cert Cert.Log
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
theorem prepend_replay {s : Summary} {rs : List Nat} {tail : List (Summary × List Nat)}
    (hc : Fast.check s rs = true) (hp : rs.all (Fast.certify s.m) = true)
    (ht : ∀ a ∈ tail, Taylor.Steps a.1 a.2) :
    ∀ a ∈ (s,rs)::tail, Taylor.Steps a.1 a.2 := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|he
  · exact Fast.steps_ok hc hp
  exact ht a he

theorem all_steps : ∀ a ∈ records, Taylor.Steps a.1 a.2 := by
  unfold records
  refine prepend_replay checked_outerA_01 path_outerA_01 ?_
  refine prepend_replay checked_lowerA_01 path_lowerA_01 ?_
  refine prepend_replay checked_lowerA_02 path_lowerA_02 ?_
  refine prepend_replay checked_lowerA_03 path_lowerA_03 ?_
  refine prepend_replay checked_lowerA_04 path_lowerA_04 ?_
  refine prepend_replay checked_lowerA_05 path_lowerA_05 ?_
  refine prepend_replay checked_lowerA_06 path_lowerA_06 ?_
  refine prepend_replay checked_lowerA_07 path_lowerA_07 ?_
  refine prepend_replay checked_lowerA_08 path_lowerA_08 ?_
  refine prepend_replay checked_lowerA_09 path_lowerA_09 ?_
  refine prepend_replay checked_lowerA_10 path_lowerA_10 ?_
  refine prepend_replay checked_lowerA_11 path_lowerA_11 ?_
  refine prepend_replay checked_lowerA_12 path_lowerA_12 ?_
  refine prepend_replay checked_lowerA_13 path_lowerA_13 ?_
  refine prepend_replay checked_lowerA_14 path_lowerA_14 ?_
  refine prepend_replay checked_lowerA_15 path_lowerA_15 ?_
  refine prepend_replay checked_smallA_01 path_smallA_01 ?_
  refine prepend_replay checked_smallA_02 path_smallA_02 ?_
  refine prepend_replay checked_smallA_03 path_smallA_03 ?_
  refine prepend_replay checked_smallA_04 path_smallA_04 ?_
  refine prepend_replay checked_smallA_05 path_smallA_05 ?_
  refine prepend_replay checked_smallA_06 path_smallA_06 ?_
  refine prepend_replay checked_smallA_07 path_smallA_07 ?_
  refine prepend_replay checked_smallA_08 path_smallA_08 ?_
  refine prepend_replay checked_smallA_09 path_smallA_09 ?_
  refine prepend_replay checked_smallA_10 path_smallA_10 ?_
  refine prepend_replay checked_smallA_11 path_smallA_11 ?_
  refine prepend_replay checked_smallA_12 path_smallA_12 ?_
  refine prepend_replay checked_smallA_13 path_smallA_13 ?_
  refine prepend_replay checked_smallA_14 path_smallA_14 ?_
  refine prepend_replay checked_smallA_15 path_smallA_15 ?_
  refine prepend_replay checked_smallA_16 path_smallA_16 ?_
  refine prepend_replay checked_smallA_17 path_smallA_17 ?_
  refine prepend_replay checked_smallA_18 path_smallA_18 ?_
  refine prepend_replay checked_smallA_19 path_smallA_19 ?_
  refine prepend_replay checked_smallA_20 path_smallA_20 ?_
  refine prepend_replay checked_smallA_21 path_smallA_21 ?_
  refine prepend_replay checked_smallA_22 path_smallA_22 ?_
  refine prepend_replay checked_smallA_23 path_smallA_23 ?_
  refine prepend_replay checked_smallA_24 path_smallA_24 ?_
  refine prepend_replay checked_smallA_25 path_smallA_25 ?_
  refine prepend_replay checked_smallA_26 path_smallA_26 ?_
  refine prepend_replay checked_smallA_27 path_smallA_27 ?_
  refine prepend_replay checked_smallA_28 path_smallA_28 ?_
  refine prepend_replay checked_smallA_29 path_smallA_29 ?_
  refine prepend_replay checked_smallA_30 path_smallA_30 ?_
  refine prepend_replay checked_smallA_31 path_smallA_31 ?_
  refine prepend_replay checked_smallA_32 path_smallA_32 ?_
  refine prepend_replay checked_smallA_33 path_smallA_33 ?_
  refine prepend_replay checked_smallA_34 path_smallA_34 ?_
  refine prepend_replay checked_smallA_35 path_smallA_35 ?_
  refine prepend_replay checked_smallB_01 path_smallB_01 ?_
  refine prepend_replay checked_smallB_02 path_smallB_02 ?_
  refine prepend_replay checked_smallB_03 path_smallB_03 ?_
  refine prepend_replay checked_smallB_04 path_smallB_04 ?_
  refine prepend_replay checked_smallB_05 path_smallB_05 ?_
  refine prepend_replay checked_smallB_06 path_smallB_06 ?_
  refine prepend_replay checked_smallB_07 path_smallB_07 ?_
  refine prepend_replay checked_smallB_08 path_smallB_08 ?_
  refine prepend_replay checked_smallB_09 path_smallB_09 ?_
  refine prepend_replay checked_smallB_10 path_smallB_10 ?_
  refine prepend_replay checked_smallB_11 path_smallB_11 ?_
  refine prepend_replay checked_smallB_12 path_smallB_12 ?_
  refine prepend_replay checked_smallB_13 path_smallB_13 ?_
  refine prepend_replay checked_smallB_14 path_smallB_14 ?_
  refine prepend_replay checked_smallB_15 path_smallB_15 ?_
  refine prepend_replay checked_smallB_16 path_smallB_16 ?_
  refine prepend_replay checked_smallB_17 path_smallB_17 ?_
  refine prepend_replay checked_smallB_18 path_smallB_18 ?_
  refine prepend_replay checked_smallB_19 path_smallB_19 ?_
  refine prepend_replay checked_smallB_20 path_smallB_20 ?_
  refine prepend_replay checked_smallB_21 path_smallB_21 ?_
  refine prepend_replay checked_smallB_22 path_smallB_22 ?_
  refine prepend_replay checked_smallB_23 path_smallB_23 ?_
  refine prepend_replay checked_smallB_24 path_smallB_24 ?_
  refine prepend_replay checked_smallB_25 path_smallB_25 ?_
  simp

def Realization (s : Summary) :=
  ∃ (x v : ℝ → ℝ) (a b : ℝ), Enclosure.Arc x v s.m.accel (cut s.count) ∧
    x 0 = (s.src.natAbs:ℝ)/E8 ∧ v 0 = 0 ∧ Events s x v a b ∧
    s.axisTime.covers a ∧ s.axisVel.covers (-v a) ∧
    s.stopTime.covers b ∧ s.stopRad.covers (-x b)

theorem reference_events : ∀ a ∈ records, Realization a.1 := by
  intro a ha
  obtain ⟨x,v,ho,hx,hv⟩ := reference_exists a.1
  obtain ⟨t,u,he⟩ := full_records a ha x v ho hx hv
  exact ⟨x,v,t,u,ho,hx,hv,he⟩

theorem all_verified :
    records.length = 76 ∧ totalSteps records = 15337 ∧
    (∀ a ∈ records, Taylor.Steps a.1 a.2 ∧ Resolves a.1 ∧ Realization a.1) ∧
    Mechanical :=
  ⟨all_checked.1,all_checked.2.1,fun a ha =>
    ⟨all_steps a ha,full_records a ha,reference_events a ha⟩,verified⟩

end Rotor.Join

#print axioms Rotor.Join.prepend_replay
#print axioms Rotor.Join.all_steps
#print axioms Rotor.Join.reference_events
#print axioms Rotor.Join.all_verified
