import ReleaseExtraGlobal

/-! Two measurements of the same repelling orbit. The speed scale λ
is the product of the displacement scale and the modal angular frequency,
expressed in the chosen physical units. Both signs of the impact are covered. -/
open Set
noncomputable section
namespace Rotor.Release
open OddOrbit OddRotate DGlobal

variable {μ : Model} {L t c C : ℝ}

structure ImpactTest (μ : Model) (t : ℝ) : Prop where
  positive : 0 < α μ t
  wellPosed : Evolution μ
  outcomes : ∃ r Γ, t < r ∧ live μ r ∧ E μ r = 0 ∧ Attracting μ (α μ r) ∧
    Orbit μ Γ ∧ (0,α μ t) ∈ Γ ∧
    ∀ scale > (0:ℝ), ∀ x y, Forward μ x y → x 0 = 0 →
      (ToOrigin x y ↔ scale * |y 0| < scale * α μ t) ∧
      (ToCycle μ (α μ t) x y ↔ scale * |y 0| = scale * α μ t) ∧
      (scale * |y 0| = scale * α μ t → ∀ s ≥ 0, (x s,y s) ∈ Γ) ∧
      (ToCycle μ (α μ r) x y ↔ scale * α μ t < scale * |y 0|)

theorem impact_test (h : coeff μ) (hc : 0 < μ.c) (hm : pair μ)
    (test : ReleaseTest μ L t) : ImpactTest μ t := by
  obtain ⟨r,htr,hr,hz,_,hat,_⟩ := test.outer
  have ht := test.shot
  have ha := α_strict μ ht hr htr
  obtain ⟨p,q,hpq,H,_⟩ := two_rules h hc hm
  obtain ⟨e,f⟩ := fixed_pair_unique h hc hpq H.1 H.2.1 ha
    (ht.return_zero_of_energy test.matched) (hr.return_zero_of_energy hz)
  rw [e,f] at H
  obtain ⟨_,Γ,F,G,reg,_⟩ := partition_plane h hc H
  have hp := pos_start H.1.1.1
  have hq := pos_start H.2.1.1.1
  refine ⟨hp,existence_unique h,r,Γ,htr,hr,hz,hat,G.orbit,G.top,?_⟩
  intro k hk x y ode hx
  obtain ⟨lo,eq,hi⟩ := (H.destinations h hc x y ode).2 0 le_rfl hx
  obtain ⟨_,onΓ,_,rule,_⟩ := reg x y ode
  have ib := (rule ha).2
  rw [mul_lt_mul_iff_right₀ hk, mul_lt_mul_iff_right₀ hk, mul_right_inj' hk.ne']
  refine ⟨⟨?_,lo⟩,⟨?_,eq⟩,fun h₀ => (onΓ (ib.mp (eq h₀))).1,⟨?_,hi⟩⟩
  · intro rest
    exact lt_of_not_ge fun he => he.eq_or_lt.elim
      (fun h₁ => (eq h₁.symm).ne_origin hp rest) (fun h₁ => (hi h₁).ne_origin hq rest)
  · intro stay
    exact le_antisymm (le_of_not_gt fun he => ha.ne (stay.unique (hi he) hp hq))
      (le_of_not_gt fun he => stay.ne_origin hp (lo he))
  · intro reach
    exact lt_of_not_ge fun he => he.eq_or_lt.elim
      (fun h₁ => ha.ne ((eq h₁).unique reach hp hq)) (fun h₁ => reach.ne_origin hq (lo h₁))

theorem two_tests (h : coeff μ) (hf : Fold (vary μ) C) (hc : c ∈ Ioo 0 C) (hL : 0 < L) :
    ∃ t, ReleaseTest (vary μ c) L t ∧ ImpactTest (vary μ c) t := by
  have hm := (h.cSweep.under hf hc.1 hc.2).2
  obtain ⟨t,test⟩ := physical_test (μ := vary μ c) h hc.1 hm hL
  exact ⟨t,test,impact_test (μ := vary μ c) h hc.1 hm test⟩

end Rotor.Release
end

#print axioms Rotor.Release.impact_test
#print axioms Rotor.Release.two_tests
