import CaptureLoad

/-! Forward global Carathéodory solutions of the physical system.
All state bounds here are obtained before any reference-arc comparison. -/
open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
namespace Rotor.Trap

variable {a b c : ℝ} {f g : ℝ → ℝ} {u : ℝ → State} {q : State} {t : ℝ}

def Actual (a b c : ℝ) (f g : ℝ → ℝ) (r : ℝ → State) (t : ℝ) :=
  System a b c (fun j => (r j).1.1) (fun j => (r j).1.2)
    (fun j => (r j).2.1) (fun j => (r j).2.2) f g 0 t

theorem recover (hf : Load f) (hg : Load g) (ht : 0 ≤ t)
    (h : Shift.Path (rotor a b c) (shift f g) u q t) :
    Actual a b c f g (u + shift f g) t := by
  have hc : ContinuousOn u (Icc 0 t) := fun j hj =>
    (h.2 j hj).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun j => rotor a b c ((u + shift f g) j)) (Icc 0 t) :=
    (rotor_c1 a b c).continuous.comp_continuousOn (hc.add (shift_cont hf hg).continuousOn)
  have hx := ac_of_cont_deriv (f := fun j => (u j).1.1) ht hd.fst.fst
    (fun j hj => (deriv_split (h.2 j hj)).1)
  have hv := ac_of_cont_deriv (f := fun j => (u j).1.2) ht hd.fst.snd
    (fun j hj => (deriv_split (h.2 j hj)).2.1)
  have hw := ac_of_cont_deriv (f := fun j => (u j).2.1) ht hd.snd.fst
    (fun j hj => (deriv_split (h.2 j hj)).2.2.1)
  have hy := ac_of_cont_deriv (f := fun j => (u j).2.2) ht hd.snd.snd
    (fun j hj => (deriv_split (h.2 j hj)).2.2.2)
  refine ⟨ht,?_,hv.add (hf.ac t),?_,hy.add (hg.ac t),?_⟩
  · simpa [Pi.add_apply,shift] using hx
  · simpa [Pi.add_apply,shift] using hw
  filter_upwards [hf.deriv,hg.deriv,hf.bounded,hg.bounded] with j h₁ h₂ hf' hg' hj
  obtain ⟨d₁,d₂,d₃,d₄⟩ := deriv_split (h.2 j hj)
  simp only [rotor,Pi.add_apply,shift,Prod.fst_add,Prod.snd_add,add_zero] at d₁ d₂ d₃ d₄ ⊢
  rw [← add_assoc,← add_assoc]
  exact ⟨d₁,d₂.add h₁,d₃,d₄.add h₂,hf',hg'⟩

def total (q : State) := fullE q.1.1 q.1.2 q.2.1 q.2.2

theorem total_pos (q : State) : 0 < total q := by
  unfold total fullE
  positivity

theorem norm_le_total (q : State) : ‖q‖ ≤ total q := by
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le,total,fullE]
  have haux (r : ℝ) : -r ≤ r^2 + 1 ∧ r ≤ r^2+1 := by
    constructor <;> nlinarith [sq_nonneg (r+1/2),sq_nonneg (r-1/2)]
  have h₁ := haux q.1.1
  have h₂ := haux q.1.2
  have h₃ := haux q.2.1
  have h₄ := haux q.2.2
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;>
    linarith [sq_nonneg q.1.1,sq_nonneg q.1.2,sq_nonneg q.2.1,sq_nonneg q.2.2]

theorem estimate (p : Box a b c) (hf : Load f) (hg : Load g) (q : State) :
    Shift.Estimate (rotor a b c) (shift f g) q := by
  intro T _
  refine ⟨Real.exp (7*T)*total q,?_⟩
  intro t ht u h
  have e := System.full_bound p (recover hf hg ht.1 h)
  change total (u t + shift f g t) ≤ Real.exp (7*t) * total (u 0 + shift f g 0) at e
  rw [h.1,shift_zero,add_zero] at e
  exact (norm_le_total _).trans (e.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [ht.2])) (total_pos q).le))

theorem global_state (p : Box a b c) (hf : Load f) (hg : Load g) (q : State) :
    ∃ r : ℝ → State, r 0 = q ∧ ∀ t ≥ 0, Actual a b c f g r t := by
  obtain ⟨u,hu⟩ := Shift.exists_all (rotor_c1 a b c) (shift_cont hf hg) (estimate p hf hg q)
  refine ⟨u + shift f g,?_,fun t ht => recover hf hg ht (hu t ht)⟩
  rw [Pi.add_apply,(hu 0 le_rfl).1,shift_zero,add_zero]

theorem global_kick (p : Box a b c) (hf : Load f) (hg : Load g) (v₀ : ℝ) :
    ∃ x v w y : ℝ → ℝ, x 0 = 0 ∧ v 0 = v₀ ∧ w 0 = 0 ∧ y 0 = 0 ∧
      ∀ t ≥ 0, System a b c x v w y f g 0 t := by
  obtain ⟨r,he,hr⟩ := global_state p hf hg ((0,v₀),(0,0))
  refine ⟨fun j => (r j).1.1,fun j => (r j).1.2,fun j => (r j).2.1,fun j => (r j).2.2,
    ?_,?_,?_,?_,hr⟩ <;> simp only [he]

end Rotor.Trap
end
