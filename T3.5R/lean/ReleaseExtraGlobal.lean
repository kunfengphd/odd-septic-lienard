import ReleaseExtraTheorem

/-! Global release test. A small released motion need not cross the axis.
The proof first shows that a point outside the separating cycle must
lie above a live turning point. This avoids an implicit assumption about
the domain of the two-hit map. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Release
open OddOrbit OddRotate DGlobal

variable {μ : Model} {p q l r u t c d C L Q : ℝ} {Γ : Set (ℝ × ℝ)}

/-- Every positive turning point on the orbit determines a live excursion
with the specified positive intercept. -/
theorem turn_on_cycle (hp : p ∈ returnZeros μ) (hΓ : Orbit μ Γ)
    (htop : (0,p) ∈ Γ) (hu : 0 < u) (he : (u,force μ u) ∈ Γ) :
    live μ (u^2/2) ∧ α μ (u^2/2) = p := by
  obtain ⟨Λ,hΛ,hpΛ,_,_,X,Y,a,P,hP,hX,hY,ode,hdef,hy,hpos,hneg,hzeros⟩ :=
    (zero_iff_matched.mp hp).close_details
  have e := hΓ.common hΛ htop hpΛ
  rw [e,hdef] at he
  obtain ⟨j,hj⟩ := he
  have hper : Function.Periodic (fun s => (X s,Y s)) (2*P) :=
    fun s => Prod.ext (hX.periodic_two_mul s) (hY.periodic_two_mul s)
  obtain ⟨s,hs,eq⟩ := hper.exists_mem_Ico (mul_pos two_pos hP) j a
  obtain ⟨xs,ys⟩ := Prod.mk.inj (eq.symm.trans hj)
  have hx : X a = 0 := (hzeros a).mpr ⟨0,by simp⟩
  have hx' : X (a+P) = 0 := by rw [hX a,hx,neg_zero]
  have hl : a < s := hs.1.lt_of_ne fun e => hu.ne' (xs.symm.trans (e ▸ hx))
  have hr : s < a+P := by
    rcases lt_trichotomy s (a+P) with f|f|f
    · exact f
    · exact (hu.ne' (xs.symm.trans (f.symm ▸ hx'))).elim
    exact (hu.asymm (xs ▸ hneg s ⟨f,hs.2⟩)).elim
  let A := fun i => X (i+s)
  let B := fun i => Y (i+s)
  have hd (i : ℝ) (_ : i ∈ Icc (a-s) (a+P-s)) : SolvesAt μ A B i := (ode (i+s)).shift
  have h₁ : A 0 ^ 2 / 2 = u^2 / 2 := by simp [A,xs]
  have h₂ : B 0 = force μ (A 0) := by simp [A,B,xs,ys]
  have h₃ : A (a-s) = 0 := by simp [A,hx]
  have h₄ : A (a+P-s) = 0 := by simp [A,hx']
  have h₅ (i) (hi : i ∈ Ioo (a-s) (a+P-s)) : 0 < A i :=
    hpos _ ⟨by linarith [hi.1],by linarith [hi.2]⟩
  obtain ⟨hL,hR⟩ := contacts (sub_neg.mpr hl) (sub_pos.mpr hr) hd h₁ h₂ h₃ h₄ h₅
  have hex : Excursion μ (u^2/2) A B (a-s) (a+P-s) :=
    ⟨sub_neg.mpr hl,sub_pos.mpr hr,hd,h₁,h₂,h₃,h₄,h₅,hL.choose_spec.2.2.2.2.1,
      hR.choose_spec.2.2.2.2.1⟩
  obtain ⟨h,ha,_⟩ := hex.realized
  exact ⟨h,ha.trans (by simp [B,hy])⟩

theorem Access.live (h : coeff μ) (hc : 0 < μ.c)
    (hpq : p < q) (ha : AxisRule μ p q) (hu : 0 < u)
    (hacc : Access μ u) : OddOrbit.live μ (u^2/2) := by
  obtain ⟨l,r,hlr,hl,hr,x,y,hxy,hs⟩ := hacc
  have heq := (fixed_pair_unique h hc hpq ha.1 ha.2.1 hlr hl hr).2
  rw [← heq] at hs
  obtain ⟨_,Γ,F,H,reg,_⟩ := partition_plane h hc ha
  have ho := ((reg x y hxy.1).2.2.2.1 hpq).1.mp hs
  rw [hxy.2.1,hxy.2.2] at ho
  let f := fun r => F (r,force μ r)
  have hcont : Continuous f :=
    H.cont.comp (continuous_id.prodMk (force_smooth μ).continuous)
  have hz : f 0 < 0 := by simpa only [f,force_zero] using H.origin
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hu.le hcont.continuousOn
    (show 0 ∈ Icc (f 0) (f u) from ⟨hz.le,ho.le⟩)
  have hw₀ : 0 < w := hw.1.lt_of_ne fun e => hz.ne (e.symm ▸ hw')
  have hw₁ : w < u := hw.2.lt_of_ne fun e => ho.ne' (e ▸ hw')
  have ht := (turn_on_cycle ha.1 H.orbit H.top hw₀ ((H.boundary _).mp hw')).1
  exact ht.higher (by nlinarith)

/-- The test for every positive displacement, with no shot hypothesis. -/
theorem all_heights (h : coeff μ) (hc : 0 < μ.c)
    (hpq : p < q) (ha : AxisRule μ p q) (hl : live μ l) (he : α μ l = p)
    (hu : 0 < u) : Access μ u ↔ l < u^2/2 := by
  constructor
  · intro hx
    have ht := hx.live h hc hpq ha hu
    have hlt := (access_iff h hc hpq ha hu rfl ht).mp hx
    rw [← he] at hlt
    exact lt_of_not_ge fun hge => hlt.not_ge ((α_strict μ).monotoneOn ht hl hge)
  · intro hx
    have ht := hl.higher hx
    rw [access_iff h hc hpq ha hu rfl ht,← he]
    exact α_strict μ hl ht hx

/-- The complete classification of positive displacements, including
the attracting and repelling multipliers and all forward solutions. -/
structure ReleaseTest (μ : Model) (L t : ℝ) : Prop where
  shot : live μ t
  matched : E μ t = 0
  unstable : 1 < multiplier μ t
  repels : Repelling μ (α μ t)
  outer : ∃ r, t < r ∧ live μ r ∧ E μ r = 0 ∧ multiplier μ r ∈ Ioo 0 1 ∧
    Attracting μ (α μ r) ∧ ∀ Q > 0,
      (Access μ (Q/L) ↔ peakQ L t < Q) ∧
      (Q = peakQ L t → AtInner μ (Q/L)) ∧
      ∀ x y, Released μ (Q/L) x y →
        (ToCycle μ (α μ r) x y ↔ peakQ L t < Q) ∧
        (Q < peakQ L t → ToOrigin x y)

theorem physical_test (h : coeff μ) (hc : 0 < μ.c) (hm : pair μ) (hL : 0 < L) :
    ∃ t, ReleaseTest μ L t := by
  obtain ⟨t,r,htr,ha,ht,hr,hz,hz',hu,hs,h₁,h₂⟩ := hm.stability
  obtain ⟨p,q,hpq,H,_⟩ := two_rules h hc hm
  obtain ⟨e,f⟩ := fixed_pair_unique h hc hpq H.1 H.2.1 ha
    (ht.return_zero_of_energy hz) (hr.return_zero_of_energy hz')
  rw [e,f] at H
  obtain ⟨_,Γ,F,G,reg,_⟩ := partition_plane h hc H
  refine ⟨t,ht,hz,hu,h₁,r,htr,hr,hz',hs,h₂,?_⟩
  intro Q hQ
  have hv := div_pos hQ hL
  have hp := peak_pos hL ht.hits.1
  have he : t < (Q/L)^2/2 ↔ peakQ L t < Q := by
    rw [← height_lt hL hp hQ,peak_ht hL ht.hits.1]
    rfl
  have iff := (all_heights h hc ha H ht rfl hv).trans he
  refine ⟨iff,?_,?_⟩
  · intro eq
    have hd : (Q/L)^2/2 = t := eq.symm ▸ peak_ht hL ht.hits.1
    exact atInner h hc hm hv hd ht hz (iff.not.mpr (not_lt_of_ge eq.le))
  intro x y hxy
  constructor
  · constructor
    · exact fun hx => iff.mp ⟨_,_,ha,H.1,H.2.1,x,y,hxy,hx⟩
    intro hx
    have hlt := he.mpr hx
    have hg := ht.higher hlt
    exact (outside_iff h hc ha H hv rfl hg hxy).1.mpr (α_strict μ ht hg hlt)
  · intro hx
    have hlt := (height_lt hL hQ hp).mpr hx
    rw [peak_ht hL ht.hits.1] at hlt
    obtain ⟨ho,_,hc',_⟩ := reg x y hxy.1
    apply ho.mpr
    by_contra! hge
    rcases hge.eq_or_lt with heq|hgt
    · rw [hxy.2.1,hxy.2.2] at heq
      obtain ⟨hg,eg⟩ := turn_on_cycle H.1 G.orbit G.top hv ((G.boundary _).mp heq.symm)
      exact (α_strict μ hg ht hlt).ne eg
    exact hx.asymm (iff.mp ⟨_,_,ha,H.1,H.2.1,x,y,hxy,hc' hgt⟩)

/-- At greater calibrated speed the inner peak is strictly smaller. -/
theorem speed_strict {ν Ωref cref Ω₁ Ω₂ : ℝ} (h : coeff μ)
    (hf : Fold (vary μ) C) (hL : 0 < L) (hν : 0 < ν)
    (h₁ : speed ν Ωref cref C < Ω₁) (h₂ : Ω₁ < Ω₂)
    (hd : 0 < damping ν Ωref cref Ω₂)
    (ht₁ : ReleaseTest (vary μ (damping ν Ωref cref Ω₁)) L l)
    (ht₂ : ReleaseTest (vary μ (damping ν Ωref cref Ω₂)) L r) :
    peakQ L r < peakQ L l := by
  let d₁ := damping ν Ωref cref Ω₁
  let d₂ := damping ν Ωref cref Ω₂
  have h₀ : d₂ < d₁ := by
    unfold d₂ d₁ damping
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_right h₂ _) hν) _
  have hh : d₁ < C := (speed_lt_iff hν).mpr h₁
  have hm := (h.cSweep.under hf hd (h₀.trans hh)).2
  have hn := h.cSweep.descend (t := l) (c := d₁) ⟨ht₁.shot,ht₁.matched.le⟩ hd.le h₀
  obtain ⟨_,_,_,_,_,_,hg⟩ := ht₂.outer
  have hp := peak_pos hL ht₁.shot.hits.1
  exact (hg _ hp).1.mp ((test (μ := vary μ d₂) h hd hm hn.1 hn.2
    (div_pos hp hL) (peak_ht hL ht₁.shot.hits.1) hn.1).mpr (.inr hn.2))

end Rotor.Release
end
