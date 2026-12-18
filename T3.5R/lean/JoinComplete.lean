import JoinTable
import CertEndpoints
import CaptureArc

/-! The only open input in the finite reduction is the exact arithmetic
for the remaining ordinary Taylor steps. No reference solution, phase
graph, impact comparison, chain or global continuation is assumed. -/
open Set
noncomputable section
namespace Rotor.Join
open Trap Cert Chains

def Registry := ∀ a ∈ Log.records, Resolves a.1

theorem from_interior (h : ∀ a ∈ Log.records, Interior a.1 a.2) : Registry :=
  fun _ ha => certified_events _ ha (h _ ha)

theorem real_flight {s : Summary} (h : Resolves s) : ∃ P r, Flight s P r := by
  obtain ⟨x,v,sol,hx,hv⟩ := reference_exists s
  obtain ⟨a,b,ev,_,ea,_,eb⟩ := h x v sol hx hv
  exact flight sol hx hv ev ea eb

variable {m : Model}

theorem Registry.select (h : Registry) {f : Summary → Bool} (hf : listed f) :
    ∃ s P r, Flight s P r ∧ f s = true := by
  obtain ⟨a,ha,hf⟩ := List.any_eq_true.mp hf
  obtain ⟨P,r,hp⟩ := real_flight (h a ha)
  exact ⟨a.1,P,r,hp,hf⟩

theorem Registry.barrier (h : Registry) (hm : m ≠ .lowerA) (hc : outside m) :
    ∃ P r, Outer (nominal m) P r := by
  obtain ⟨s,P,r,hp,hc⟩ := h.select hc
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hg,hl,hr⟩ := hp.up hu hm
  have ha := hp.fast hv (by decide)
  norm_num at hl hr ha
  have he : start s = -2.2 := by linarith
  refine ⟨P,r,he ▸ hg.profile,hg.right,hg.stop,by linarith,?_,by linarith⟩
  rw [← he]
  exact hp.speed

theorem Registry.low (h : Registry) : LowReference 10.954931640625 175800000 11.05 := by
  obtain ⟨s,P,r,hp,hc⟩ := h.select anchors.2.2.1
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hg,_,hr⟩ := hp.up hu (by decide)
  have ha := hp.fast hv (by decide)
  exact ⟨P,start s,r,hg,hr.le,by norm_num at ha; linarith⟩

theorem Registry.high (h : Registry) : HighReference 10.954931640625 (-188000000) 11.9 := by
  obtain ⟨s,P,r,hp,hc⟩ := h.select anchors.2.2.2
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hg,_,hr⟩ := hp.down hu
  have ha := hp.slow hv (by decide)
  exact ⟨P,start s,r,hg,hr.le,by norm_num at ha; linarith⟩

theorem Registry.upper (h : Registry) (hm : m ≠ .lowerA) (q : Arc) (hc : upRow m q) :
    UpperRow (nominal m) q := by
  obtain ⟨s,P,r,hp,hc⟩ := h.select hc
  obtain ⟨hg,hl,hr⟩ := hp.up hc hm
  exact ⟨P,start s,r,hg,hl.le,hr.le⟩

theorem Registry.lower (h : Registry) (q : Arc) (hc : downRow q) :
    LowerRow 10.954931640625 q := by
  obtain ⟨s,P,r,hp,hc⟩ := h.select hc
  obtain ⟨hg,hl,hr⟩ := hp.down hc
  exact ⟨P,start s,r,hg,hl.ge,hr.le⟩

theorem Registry.referenceA (h : Registry) : ReferenceA :=
  ⟨h.barrier (m := .outerA) (by decide) anchors.1,h.low,h.high,
    fun q hq => h.upper (m := .smallA) (by decide) q (List.all_eq_true.mp smallA_rows q hq),
    fun q hq => h.lower q (List.all_eq_true.mp lower_rows.1 q hq),h.lower _ lower_rows.2⟩

theorem Registry.referenceB (h : Registry) : ReferenceB :=
  ⟨h.barrier (m := .smallB) (by decide) anchors.2.1,
    fun q hq => h.upper (m := .smallB) (by decide) q (List.all_eq_true.mp smallB_rows q hq)⟩

def Mechanical : Prop :=
  ∀ a b c f g v, Load f → Load g →
  (Calibration a b c 10.954931640625 →
    (Shock v 11 → Response a b c f g v (fun m => m ≤ 10)) ∧
    (Shock v 12 → Response a b c f g v (fun m => 42 ≤ m ∧ m ≤ 44))) ∧
  (Calibration a b c 12 → 2*Real.pi*|v| ∈ Icc 10.95 12.05 →
    Response a b c f g v (fun m => m ≤ 10))

theorem Registry.mechanical (h : Registry) : Mechanical := by
  intro a b c f g v hf hg
  exact ⟨fun par => ⟨model_A_11 h.referenceA par hf hg,model_A_12 h.referenceA par hf hg⟩,
    fun par => model_B_band h.referenceB par hf hg⟩

theorem finite_reduction (h : ∀ a ∈ Log.records, Interior a.1 a.2) : Mechanical :=
  (from_interior h).mechanical

end Rotor.Join
end
