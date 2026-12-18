import OddAxisDomain

/-! An arbitrary physical right arc has a positive interior maximum. Shifting
the clock to this maximum identifies both endpoints with the canonical maps.
No transversality hypothesis enters the characterization. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit

def Right (μ : Model) (u v : ℝ) : Prop :=
  ∃ (x y : ℝ → ℝ) (l r : ℝ), l < r ∧ (∀ s ∈ Icc l r, SolvesAt μ x y s) ∧
    x l = 0 ∧ y l = u ∧ x r = 0 ∧ y r = -v ∧ ∀ s ∈ Ioo l r, 0 < x s

variable {μ : Model} {l r t u v j : ℝ} {x y : ℝ → ℝ}

theorem SolvesAt.shift (h : SolvesAt μ x y (j + t)) :
    SolvesAt μ (fun s => x (s + t)) (fun s => y (s + t)) j := by
  have d := (hasDerivAt_id' j).add_const t
  have h₁ := h.dx.comp j d
  have h₂ := h.dy.comp j d
  rw [mul_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem initial_peak (h : 0 < x 0) (h₁ : x 0 ^ 2 / 2 = t)
    (h₂ : y 0 = force μ (x 0)) :
    0 < t ∧ x 0 = Real.sqrt (2*t) ∧ y 0 = law μ (Real.sqrt (2*t)) := by
  have hp : 0 < t := by rw [← h₁]; positivity
  have he : Real.sqrt (2*t) = x 0 := by
    rw [show 2*t = (x 0)^2 by linarith,Real.sqrt_sq h.le]
  exact ⟨hp,he.symm,by rw [he]; exact h₂⟩

theorem contacts (hl : l < 0) (hr : 0 < r)
    (hd : ∀ s ∈ Icc l r, SolvesAt μ x y s) (h₁ : x 0 ^ 2 / 2 = t)
    (h₂ : y 0 = force μ (x 0)) (hx : x l = 0) (hX : x r = 0)
    (hp : ∀ s ∈ Ioo l r, 0 < x s) :
    PhysicalHit μ.tail (z0 μ t) l (y l) ∧ PhysicalHit μ.tail (z0 μ t) r (y r) := by
  obtain ⟨ht,h0,h0'⟩ := initial_peak (hp 0 ⟨hl,hr⟩) h₁ h₂
  have hs {p : ℝ} (h : p ∈ Icc l r) : OddBarrier.SolvesAt (law μ) x y p :=
    ⟨(hd _ h).dx,(hd _ h).dy⟩
  constructor
  · refine first_contact ht h0 h0' ?_ hx ?_
    · rw [uIcc_of_ge hl.le]
      exact fun _ h => hs ⟨h.1,h.2.trans hr.le⟩
    · intro p h
      exact hp _ ⟨by simpa using mul_lt_mul_of_neg_right h.2 hl,
        (mul_nonpos_of_nonneg_of_nonpos h.1 hl.le).trans_lt hr⟩
  · refine first_contact ht h0 h0' ?_ hX ?_
    · rw [uIcc_of_le hr.le]
      exact fun _ h => hs ⟨hl.le.trans h.1,h.2⟩
    · intro p h
      exact hp _ ⟨hl.trans_le (mul_nonneg h.1 hr.le),
        by simpa using mul_lt_mul_of_pos_right h.2 hr⟩

theorem Excursion.contacts (e : Excursion μ t x y l r) :
    PhysicalHit μ.tail (z0 μ t) l (y l) ∧ PhysicalHit μ.tail (z0 μ t) r (y r) :=
  OddOrbit.contacts e.left e.right e.ode e.peak e.turn e.start e.finish e.positive

theorem Excursion.realized (e : Excursion μ t x y l r) :
    live μ t ∧ upper μ.tail (knobs μ,t) = y l ∧ lower μ.tail (knobs μ,t) = y r := by
  obtain ⟨hl,hr⟩ := e.contacts
  exact ⟨⟨y l + y r,e.peak_positive,l,r,y l,y r,e.left,e.right,hl,hr,rfl⟩,
    endpoint_eq hl (by simpa using e.left),endpoint_eq hr (by simpa using e.right)⟩

theorem Excursion.times (e : Excursion μ t x y l r) : L μ t = l ∧ R μ t = r := by
  obtain ⟨hl,hr⟩ := e.contacts
  exact ⟨duration_eq (physical_iff.mp hl).1 (by simpa using e.left),
    duration_eq (physical_iff.mp hr).1 (by simpa using e.right)⟩

theorem Excursion.path (e : Excursion μ t x y l r) (hj : j ∈ Icc l r) :
    Xp μ j t = x j ∧ Yp μ j t = y j := by
  obtain ⟨_,hx,hy⟩ := initial_peak (e.positive 0 ⟨e.left,e.right⟩) e.peak e.turn
  have hs : uIcc 0 j ⊆ Icc l r := by
    rcases le_total 0 j with h|h
    · rw [uIcc_of_le h]
      exact Icc_subset_Icc e.left.le hj.2
    · rw [uIcc_of_ge h]
      exact Icc_subset_Icc hj.1 e.right.le
  have hd : Segment μ.tail j (z0 μ t) (fun p => (knobs μ,x p,y p)) := by
    refine ⟨Prod.ext rfl (Prod.ext hx hy),?_⟩
    intro p hp
    have h := e.ode p (hs hp)
    exact (hasDerivAt_const p (knobs μ)).prodMk (h.dx.prodMk h.dy)
  unfold Xp Yp
  rw [hd.eval]
  exact ⟨rfl,rfl⟩

theorem Excursion.energy_zero (e : Excursion μ t x y l r) :
    OddAxis.D μ.tail (knobs μ) t = 0 ↔ y l = -y r := by
  obtain ⟨h,hl,hr⟩ := e.realized
  obtain ⟨hu,hv,_⟩ := endpoints h
  rw [hl] at hu
  rw [hr] at hv
  unfold OddAxis.D energy
  rw [hl,hr]
  constructor
  · intro he
    nlinarith
  · intro he
    rw [he,neg_sq,sub_self,zero_div]

theorem Right.iff_live : Right μ u v ↔
    ∃ t, live μ t ∧ upper μ.tail (knobs μ,t) = u ∧ -lower μ.tail (knobs μ,t) = v := by
  constructor
  · rintro ⟨x,y,l,r,hlr,hode,hx,hy,hX,hY,hpos⟩
    have hc : ContinuousOn x (Icc l r) :=
      fun s hs => (hode s hs).dx.continuousAt.continuousWithinAt
    obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr.le) hc
    obtain ⟨q,hq,hq'⟩ := exists_between hlr
    have hp := (hpos q ⟨hq,hq'⟩).trans_le (hm (show q ∈ Icc l r from ⟨hq.le,hq'.le⟩))
    have hl : l < s := hs.1.lt_of_ne (fun e => hp.ne' (e ▸ hx))
    have hr : s < r := hs.2.lt_of_ne (fun e => hp.ne' (e.symm ▸ hX))
    have hmax : IsLocalMax x s := hm.isLocalMax (Icc_mem_nhds hl hr)
    have he := sub_eq_zero.mp (hmax.hasDerivAt_eq_zero (hode s hs).dx)
    let X := fun p => x (p+s)
    let Y := fun p => y (p+s)
    have hd (p) (h : p ∈ Icc (l-s) (r-s)) : SolvesAt μ X Y p :=
      (hode (p+s) ⟨by linarith [h.1],by linarith [h.2]⟩).shift
    have h₁ : X 0 ^ 2 / 2 = x s ^ 2 / 2 := by simp [X]
    have h₂ : Y 0 = force μ (X 0) := by simpa [X,Y] using he
    have h₃ : X (l-s) = 0 := by simpa [X] using hx
    have h₄ : X (r-s) = 0 := by simpa [X] using hX
    have h₅ (p) (h : p ∈ Ioo (l-s) (r-s)) : 0 < X p :=
      hpos _ ⟨by linarith [h.1],by linarith [h.2]⟩
    obtain ⟨hL,hR⟩ := contacts (sub_neg.mpr hl) (sub_pos.mpr hr) hd h₁ h₂ h₃ h₄ h₅
    have e : Excursion μ (x s ^ 2 / 2) X Y (l-s) (r-s) :=
      ⟨sub_neg.mpr hl,sub_pos.mpr hr,hd,h₁,h₂,h₃,h₄,h₅,hL.choose_spec.2.2.2.2.1,
        hR.choose_spec.2.2.2.2.1⟩
    obtain ⟨h,hu,hv⟩ := e.realized
    refine ⟨_,h,hu.trans ?_,?_⟩
    · simpa only [Y,sub_add_cancel] using hy
    · rw [hv]
      simp only [Y,sub_add_cancel,hY,neg_neg]
  · rintro ⟨t,h,rfl,rfl⟩
    have e := h.excursion
    exact ⟨_,_,_,_,e.left.trans e.right,e.ode,e.start,rfl,e.finish,(neg_neg _).symm,e.positive⟩

end Rotor.OddOrbit
end
