import ReleaseJetTrace

/-! The full two-sided release threshold jet, including the failure of
twice differentiability in the physical release direction. -/
open Set Filter Asymptotics
open scoped Topology NNReal ContDiff
noncomputable section
namespace Rotor.ReleaseJet

variable {C Qstar : Param → ℝ} {B τ : Point → ℝ} {p₀ : Param} {ν Ωref cref : ℝ}

theorem vertical (p : Param) (t : ℝ) :
    HasDerivAt (fun r => (p,r)) a₃ t :=
  (hasDerivAt_const t p).prodMk (hasDerivAt_id' t)

theorem vertical_second {p : Param} {t : ℝ} {f : Point → ℝ}
    (ha : ContDiffAt ℝ ω f (p,t)) :
    HasDerivAt (fun r => fderiv ℝ f (p,r) a₃) (hess f (p,t) a₃ a₃) t :=
  (eval_deriv ha a₃).comp_hasDerivAt t (vertical p t)

theorem corner (hc : ContDiffAt ℝ ω C p₀) (hq : ContDiffAt ℝ ω Qstar p₀)
    (hb : ContDiffAt ℝ ω B (p₀,Qstar p₀)) (hpos : 0 < B (p₀,Qstar p₀))
    (he : ∀ᶠ z in 𝓝 (p₀,Qstar p₀),
      τ z = Ωref + (cref - C z.1) / ν + (max (Qstar z.1 - z.2) 0)^2 * B z) :
    ¬ DifferentiableAt ℝ (deriv (fun r => τ (p₀,r))) (Qstar p₀) := by
  let t := Qstar p₀
  let f := base C ν Ωref cref
  let g := active C Qstar B ν Ωref cref
  let q := xi Qstar
  have ha : ContDiffAt ℝ ω f (p₀,t) := base_smooth hc
  have hq' : ContDiffAt ℝ ω q (p₀,t) := xi_smooth hq
  have hg : ContDiffAt ℝ ω g (p₀,t) := ha.add ((hq'.pow 2).mul hb)
  let D := deriv (fun r => τ (p₀,r))
  have eu : ∀ᶠ r in 𝓝 t, (r ≤ t → D r = fderiv ℝ g (p₀,r) a₃) ∧
      (t ≤ r → D r = fderiv ℝ f (p₀,r) a₃) := by
    have ht := (vertical p₀ t).continuousAt
    filter_upwards [ht.eventually (ha.eventually (by simp)),ht.eventually (hq'.eventually (by simp)),
      ht.eventually (hb.eventually (by simp)),ht.eventually he.eventually_nhds] with r fr qr br er
    have d : D r = grad f q B (clip q (p₀,r)) a₃ :=
      ((glued fr qr br er).comp_hasDerivAt r (vertical p₀ r)).deriv
    constructor
    · intro h
      have hn : 0 ≤ q (p₀,r) := sub_nonneg.mpr h
      change D r = fderiv ℝ (plus f q B) (p₀,r) a₃
      rw [d, (grad_plus fr qr br).fderiv,clip,max_eq_left hn]
    · intro h
      have hn : q (p₀,r) ≤ 0 := sub_nonpos.mpr h
      rw [d]
      simp [clip,max_eq_right hn,grad]
  have l : HasDerivWithinAt D (hess g (p₀,t) a₃ a₃) (Iic t) t := by
    apply (vertical_second hg).hasDerivWithinAt.congr_of_eventuallyEq _ (eu.self_of_nhds.1 le_rfl)
    filter_upwards [self_mem_nhdsWithin,eu.filter_mono nhdsWithin_le_nhds] with r hr e
    exact e.1 hr
  have r : HasDerivWithinAt D (hess f (p₀,t) a₃ a₃) (Ici t) t := by
    apply (vertical_second ha).hasDerivWithinAt.congr_of_eventuallyEq _ (eu.self_of_nhds.2 le_rfl)
    filter_upwards [self_mem_nhdsWithin,eu.filter_mono nhdsWithin_le_nhds] with r hr e
    exact e.2 hr
  intro hd
  have h : hess g (p₀,t) a₃ a₃ = hess f (p₀,t) a₃ a₃ := by
    rw [← l.derivWithin (uniqueDiffWithinAt_Iic t), ← r.derivWithin (uniqueDiffWithinAt_Ici t)]
    exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t)).trans
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)).symm
  dsimp only [g,f,t] at h
  rw [active_hess hc hq hb, xi_vertical (x := (p₀,Qstar p₀)) hq] at h
  linarith

structure Regular (C Qstar : Param → ℝ) (B τ : Point → ℝ) (p₀ : Param)
    (ν Ωref cref : ℝ) : Prop where
  cubic : (fun z => τ z - base C ν Ωref cref z -
       (max (xi Qstar z) 0)^2*B (z.1,Qstar z.1))
      =O[𝓝 (p₀,Qstar p₀)] (fun z => (max (xi Qstar z) 0)^3)
  smooth : ContDiffAt ℝ 1 τ (p₀,Qstar p₀)
  lip : ∃ K, ∃ U ∈ 𝓝 (p₀,Qstar p₀), LipschitzOnWith K (fderiv ℝ τ) U
  sides : ∀ u v, Tendsto (fun z => hess τ z u v)
      (𝓝[{z | 0 < xi Qstar z}] (p₀,Qstar p₀))
      (𝓝 (hess (active C Qstar B ν Ωref cref) (p₀,Qstar p₀) u v)) ∧
    Tendsto (fun z => hess τ z u v) (𝓝[{z | xi Qstar z < 0}] (p₀,Qstar p₀))
      (𝓝 (hess (base C ν Ωref cref) (p₀,Qstar p₀) u v))
  jump : ∀ u v, hess (active C Qstar B ν Ωref cref) (p₀,Qstar p₀) u v =
    hess (base C ν Ωref cref) (p₀,Qstar p₀) u v + 2*B (p₀,Qstar p₀) *
      fderiv ℝ (xi Qstar) (p₀,Qstar p₀) u * fderiv ℝ (xi Qstar) (p₀,Qstar p₀) v
  det : det3 (hess (active C Qstar B ν Ωref cref) (p₀,Qstar p₀)) =
    2 * B (p₀,Qstar p₀) / ν^2 * det2 C p₀
  singular : ¬ DifferentiableAt ℝ (deriv (fun r => τ (p₀,r))) (Qstar p₀)

theorem regular (hν : 0 < ν) (hc : ContDiffAt ℝ ω C p₀)
    (hq : ContDiffAt ℝ ω Qstar p₀) (hb : ContDiffAt ℝ ω B (p₀,Qstar p₀))
    (hpos : 0 < B (p₀,Qstar p₀))
    (he : ∀ᶠ z in 𝓝 (p₀,Qstar p₀),
      τ z = Ωref + (cref - C z.1) / ν + (max (Qstar z.1 - z.2) 0)^2 * B z) :
    Regular C Qstar B τ p₀ ν Ωref cref := by
  have ha : ContDiffAt ℝ ω (base C ν Ωref cref) (p₀,Qstar p₀) := base_smooth hc
  have hh : ContDiffAt ℝ ω (xi Qstar) (p₀,Qstar p₀) := xi_smooth hq
  have hg : ∀ᶠ z in 𝓝 (p₀,Qstar p₀),
      τ z = base C ν Ωref cref z + (max (xi Qstar z) 0)^2 * B z := he
  obtain ⟨hs,hl⟩ := local_c11 ha hh hb hg
  have hp : 0 < 2 * B (p₀,Qstar p₀) / ν^2 := by positivity
  refine ⟨remainder hq hb hg,hs,hl,?_,active_hess hc hq hb,determinant hc hq hb,
    corner hc hq hb hpos he⟩
  intro u v
  rw [active_hess hc hq hb]
  exact traces ha hh hb (sub_self _) hg u v

end Rotor.ReleaseJet
end
