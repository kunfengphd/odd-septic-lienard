import CaptureConfinement
import CaptureReference

/-! A reference certificate depends only on the nominal model and an integer row.
It contains no condition on a physical trajectory. -/
open Set MeasureTheory
noncomputable section
namespace Rotor.Trap
open Rotor.Chains

variable {s t T l r a b c B : ℝ} {x p w y f g P : ℝ → ℝ} {n : ℤ} {row : Arc}

theorem System.invert (h : System a b c x p w y f g s t) :
    System a b c (-x) (-p) (-w) (-y) (-f) (-g) s t := by
  refine ⟨h.ord,h.acX.neg,h.acV.neg,h.acW.neg,h.acY.neg,?_⟩
  filter_upwards [h.dyn] with z hz hj
  obtain ⟨hx,hp,hw,hy,hf,hg⟩ := hz hj
  refine ⟨hx.neg,?_,hw.neg,?_,by simpa only [Pi.neg_apply,abs_neg] using hf,
    by simpa only [Pi.neg_apply,abs_neg] using hg⟩
  · convert hp.neg using 1 <;> first | rfl | (simp only [Pi.neg_apply,damp]; ring)
  · convert hy.neg using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)

theorem Run.invert (h : Run a b c B x p w y f g) :
    Run a b c B (-x) (-p) (-w) (-y) (-f) (-g) := by
  refine ⟨h.par,by simp [h.base],by simp [h.hw],by simp [h.hy],
    fun j hj => (h.law j hj).invert,?_⟩
  intro j hj
  simpa only [Pi.neg_apply,abs_neg] using h.bounds j hj

theorem Leg.invert (h : Leg (-x) (-p) s t) : Leg x p s t := by
  refine ⟨h.ord,?_,?_⟩
  · intro j hj
    simpa only [Pi.neg_apply,abs_neg,neg_sq] using h.rect j hj
  simpa only [Pi.neg_apply,neg_nonneg,neg_nonpos] using h.orient.symm

theorem Ended.invert (h : Ended (-x) (-p) t n) : Ended x p t n := by
  simpa only [Ended,Pi.neg_apply,neg_sq,neg_eq_zero,abs_neg] using h

theorem Large.invert (h : Large (-x) (-p) t n) : Large x p t n := by
  simpa only [Large,Pi.neg_apply,neg_eq_zero,abs_neg] using h

theorem Opposite.invert (h : Opposite (-x) s t) : Opposite x s t := by
  unfold Opposite at h
  simpa only [Opposite,Pi.neg_apply,neg_nonpos,neg_nonneg] using h.symm

theorem Run.next (h : Run a b c B x p w y f g) (hs : 0 ≤ s)
    (start : (x s < -0.007 ∧ p s = 0) ∨ 0 < p s)
    (init : 0.23 < x s^2 + p s^2) :
    ∃ t, Excursion x p s t := by
  obtain ⟨t,_,he⟩ := (h.scalar hs (by linarith : s ≤ s+36)).next h.par.box
    (fun i hi => (h.bounds i (hs.trans hi.1)).imp le_of_lt le_of_lt) start init
  exact ⟨t,he⟩

theorem Run.up_leg (h : Run a b c B x p w y f g) (H : Up B P l r) (hs : 0 ≤ s)
    (st : s+35.2 ≤ T) (start : (x s < -0.007 ∧ p s = 0) ∨ 0 < p s)
    (init : 0.23 < x s^2 + p s^2) (side : x s ≤ 0) (hl : l ≤ x s)
    (hk : p s ≤ P (x s)) (hr : 100000000*r ≤ (n:ℝ)) :
    ∃ t, t ≤ T ∧ Leg x p s t ∧ Ended x p t n := by
  obtain ⟨t,E⟩ := h.next hs start init
  exact ⟨t,by linarith [E.time],E.leg,(h.scalar hs E.strict.le).low_stop
    h.par H E side hl hk hr⟩

theorem Run.down_leg (h : Run a b c B x p w y f g) (H : Down B P l r)
    (hs : 0 ≤ s) (st : s+35.2 ≤ T) (start : (x s < -0.007 ∧ p s = 0) ∨ 0 < p s)
    (init : 0.23 < x s^2 + p s^2) (hl : LowerStart x p P s l)
    (hr : -(100000000*r) ≤ (n:ℝ)) :
    ∃ t, t ≤ T ∧ Leg x p s t ∧ Opposite x s t ∧ Large x p t n := by
  obtain ⟨t,E⟩ := h.next hs start init
  obtain ⟨rest,he⟩ := (h.scalar hs E.strict.le).high_stop h.par H E hl
  have h₁ : x s ≤ 0 := hl.elim (fun h₀ => by linarith [H.left]) (fun h₀ => h₀.1.le)
  have h₂ : 0 ≤ x t := by linarith [H.right]
  exact ⟨t,by linarith [E.time],E.leg,Or.inl ⟨h₁,h₂⟩,rest,
    (h.bounds t (hs.trans E.strict.le)).1.le,by rw [abs_of_nonneg h₂]; linarith⟩

def UpperRow (B : ℝ) (row : Arc) : Prop :=
  ∃ P l r, Up B P l r ∧ 100000000*l ≤ -(row.src:ℝ) ∧ 100000000*r ≤ (row.hi:ℝ)

def LowerRow (B : ℝ) (row : Arc) : Prop :=
  ∃ P l r, Down B P l r ∧ (row.src:ℝ) ≤ 100000000*l ∧ -(100000000*r) ≤ (row.hi:ℝ)

theorem Run.compare_up (h : Run a b c B x p w y f g)
    (ref : UpperRow B row) : Comparison x p T row := by
  obtain ⟨P,l,r,H,hl,hr⟩ := ref
  intro s hs st he rest hb
  rw [rest] at he
  rcases le_total (x s) 0 with h₁|h₁
  · rw [abs_of_nonpos h₁] at hb
    have h₂ : x s < -0.007 := by nlinarith
    have h₃ : l ≤ x s := by linarith
    apply h.up_leg H hs st (Or.inl ⟨h₂,rest⟩) (by rw [rest]; exact he) h₁ h₃ _ hr
    exact rest.le.trans (H.profile.nonneg _ ⟨h₃,by linarith [H.right]⟩)
  rw [abs_of_nonneg h₁] at hb
  have h₂ : -x s < -0.007 := by nlinarith
  have h₃ : l ≤ -x s := by linarith
  obtain ⟨t,ht,L,e⟩ := h.invert.up_leg H hs st
    (Or.inl ⟨h₂,by simp [rest]⟩) (by simpa only [Pi.neg_apply,rest,neg_sq] using he)
    (neg_nonpos.mpr h₁) h₃ (by
      simp only [Pi.neg_apply,rest,neg_zero]
      exact H.profile.nonneg _ ⟨h₃,by linarith [H.right]⟩) hr
  exact ⟨t,ht,L.invert,e.invert⟩

theorem Run.compare_down (h : Run a b c B x p w y f g)
    (ref : LowerRow B row) : Lower x p T row := by
  obtain ⟨P,l,r,H,hl,hr⟩ := ref
  rintro s hs st ⟨rest,_,hb⟩
  rcases le_total (x s) 0 with h₁ | h₁
  · rw [abs_of_nonpos h₁] at hb
    have h₂ : x s ≤ l := by linarith
    exact h.down_leg H hs st (Or.inl ⟨by linarith [H.left],rest⟩)
      (by nlinarith [H.left,sq_nonneg (p s)]) (Or.inl h₂) hr
  rw [abs_of_nonneg h₁] at hb
  have h₂ : -x s ≤ l := by linarith
  obtain ⟨t,ht,L,o,e⟩ := h.invert.down_leg H hs st
    (Or.inl ⟨by simp only [Pi.neg_apply]; linarith [H.left],by simp [rest]⟩)
    (by simp only [Pi.neg_apply,neg_sq]; nlinarith [H.left,sq_nonneg (p s)]) (Or.inl h₂) hr
  exact ⟨t,ht,L.invert,o.invert,e.invert⟩

end Rotor.Trap
end
