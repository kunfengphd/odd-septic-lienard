import JoinComplete
import CaptureUnique
import CertPath01
import CertPath02
import CertPath17
import CertPath52

/-! Four fully recomputed reference paths already imply global confinement
and the first comparison for both impact experiments. -/
open Set
noncomputable section
namespace Rotor.Join
open Trap Cert Cert.Log

theorem outer_A_flight : Resolves s_outerA_01 :=
  resolve_path checked_outerA_01 event_outerA_01 path_outerA_01
theorem lower_A_flight : Resolves s_lowerA_01 :=
  resolve_path checked_lowerA_01 event_lowerA_01 path_lowerA_01
theorem small_A_flight : Resolves s_smallA_01 :=
  resolve_path checked_smallA_01 event_smallA_01 path_smallA_01
theorem small_B_flight : Resolves s_smallB_01 :=
  resolve_path checked_smallB_01 event_smallB_01 path_smallB_01

theorem outer_of_flight {s : Summary} {m : Model} (h : Resolves s) (hm : m ≠ .lowerA)
    (hu : upCode m 220000000 220000000 s) (hv : fastCode 1250 s) :
    ∃ P r, Outer (nominal m) P r := by
  obtain ⟨P,r,hp⟩ := real_flight h
  obtain ⟨hg,hl,hr⟩ := hp.up hu hm
  have ha := hp.fast hv (by decide)
  norm_num at hl hr ha
  have he : start s = -2.2 := by linarith
  refine ⟨P,r,he ▸ hg.profile,hg.right,hg.stop,by linarith,?_,by linarith⟩
  rw [← he]
  exact hp.speed

theorem A_confinement : ∃ P r, Outer 10.954931640625 P r :=
  outer_of_flight (m := .outerA) outer_A_flight (by decide) (by decide +kernel) (by decide +kernel)

theorem B_confinement : ∃ P r, Outer 12 P r :=
  outer_of_flight (m := .smallB) small_B_flight (by decide) (by decide +kernel) (by decide +kernel)

theorem A_up : LowReference 10.954931640625 175800000 11.05 := by
  obtain ⟨P,r,hp⟩ := real_flight small_A_flight
  obtain ⟨hg,_,hr⟩ := hp.up (m := .smallA) (i := 175800000) (j := 175800000)
    (by decide +kernel) (by decide)
  have ha := hp.fast (k := 1105) (by decide +kernel) (by decide)
  exact ⟨P,start s_smallA_01,r,hg,hr.le,by norm_num at ha; linarith⟩

theorem A_down : HighReference 10.954931640625 (-188000000) 11.9 := by
  obtain ⟨P,r,hp⟩ := real_flight lower_A_flight
  obtain ⟨hg,_,hr⟩ := hp.down (i := -188000000) (j := -188000000) (by decide +kernel)
  have ha := hp.slow (k := 1190) (by decide +kernel) (by decide)
  exact ⟨P,start s_lowerA_01,r,hg,hr.le,by norm_num at ha; linarith⟩

variable {a b c v : ℝ} {f g : ℝ → ℝ}

theorem first_A (par : Calibration a b c 10.954931640625)
    (hf : Load f) (hg : Load g) (hk : 2*Real.pi*|v| ∈ Icc 10.95 12.05) :
    (∃ x p w y, Physical a b c f g v x p w y) ∧
    ∀ x p w y, Physical a b c f g v x p w y →
    Run a b c 10.954931640625 x p w y f g ∧
    (Shock v 11 → ∃ t, t ≤ 35.2 ∧ Leg x p 0 t ∧ Ended x p t 175800000) ∧
    (Shock v 12 → ∃ t, t ≤ 35.2 ∧ Leg x p 0 t ∧ Large x p t (-188000000)) := by
  refine ⟨has_physical par.box hf hg v,?_⟩
  intro x p w y h
  have R := h.run par A_confinement hk.2
  refine ⟨R,?_,?_⟩
  · intro hs
    exact R.initial_low A_up le_rfl (by rw [h.hp]; exact hk.1)
      (by rw [h.hp]; linarith [abs_le.mp hs])
  intro hs
  exact R.initial_high A_down le_rfl (by rw [h.hp]; linarith [abs_le.mp hs])

theorem first_B (par : Calibration a b c 12)
    (hf : Load f) (hg : Load g) (hk : 2*Real.pi*|v| ∈ Icc 10.95 12.05) :
    (∃ x p w y, Physical a b c f g v x p w y) ∧
    ∀ x p w y, Physical a b c f g v x p w y →
    Run a b c 12 x p w y f g ∧
    ∃ t, t ≤ 35.2 ∧ Leg x p 0 t ∧ Ended x p t 220000000 := by
  refine ⟨has_physical par.box hf hg v,?_⟩
  intro x p w y h
  have R := h.run par B_confinement hk.2
  obtain ⟨P,r,H⟩ := B_confinement
  exact ⟨R,R.initial_low H.low_B le_rfl (by rw [h.hp]; exact hk.1)
    (by rw [h.hp]; linarith [hk.2])⟩

end Rotor.Join
end
