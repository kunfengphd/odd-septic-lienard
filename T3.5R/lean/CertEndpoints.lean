import CertJetProof
import CertAllWin
import TaylorRefine
open Rotor.Enclosure
namespace Rotor.Cert
open Fast

theorem event_refinements : ∀ a ∈ Log.records, Taylor.Refines a.1 a.2 :=
  fun _ ha => refined_ok (Log.all_event_jets _ ha)

def Interior (s : Summary) (rs : List Nat) : Prop :=
    ∀ i < s.count, i ≠ s.axle → i ≠ s.last → Taylor.Step s.m (row rs i)

theorem fill_events {s : Summary} {rs : List Nat} (h : Taylor.Refines s rs)
    (hi : Interior s rs) : Taylor.Steps s rs := by
  obtain ⟨_,_,_,_,ha,hb,_⟩ := h
  intro j hj
  by_cases h₁ : j = s.axle
  · exact h₁.symm ▸ ha.toStep
  by_cases h₂ : j = s.last
  · exact h₂.symm ▸ hb.toStep
  exact hi j hj h₁ h₂

def Resolves (s : Summary) : Prop := ∀ x v : ℝ → ℝ, Arc x v s.m.accel (cut s.count) →
    x 0 = (s.src.natAbs:ℝ)/E8 → v 0 = 0 →
    ∃ a b, Events s x v a b ∧ s.axisTime.covers a ∧ s.axisVel.covers (-v a) ∧
      s.stopTime.covers b ∧ s.stopRad.covers (-x b)

theorem resolve_steps {s : Summary} {rs : List Nat} (h : Taylor.Refines s rs)
    (hc : check s rs = true) (ht : Taylor.Steps s rs) : Resolves s := by
  intro x v sol hx hv
  have en := ht.enclosed hc sol hx hv
  obtain ⟨a,b,ev⟩ := en.events (trace hc)
  exact ⟨a,b,ev,h.precise hc en ev⟩

theorem certified_events : ∀ a ∈ Log.records, Interior a.1 a.2 → Resolves a.1 := by
  intro a ha hi
  have ref := event_refinements _ ha
  exact resolve_steps ref (Log.all_checked.2.2 _ ha) (fill_events ref hi)

theorem resolve_path {s : Summary} {rs : List Nat} (hc : check s rs = true)
    (hw : refined s rs = true) (hp : rs.all (certify s.m) = true) : Resolves s :=
  resolve_steps (refined_ok hw) hc (steps_ok hc hp)

end Rotor.Cert
#print axioms Rotor.Cert.certified_events
