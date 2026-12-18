import OddPhase
import OddGain
import OddAxis

/-! The signed third-order correction at a change of coordinates.
The two signs come from the speeds of the moving ordinates. -/
open Set Filter Septic Septic.Transport Rotor.OddVariation
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {d t : ℝ}

theorem glue {F P : ℝ → ℝ → ℝ} {p y : ℝ → ℝ} {v κ : ℝ}
    (T : Turn F (P d) p t (y d) v κ) (hr : Flow.Regular (P d) t) :
    T35.SchwarzBridge.Join (triple P id t) (triple F y t) d (κ*(F (y d) t * v)) := by
  have hv : P d t = F (y d) t := by
    have he := T.matchP.eq_of_nhds
    rwa [T.value] at he
  obtain ⟨hn,hs⟩ := T.correction
  have hr' := T.regular.self_of_nhds
  have hnz := hr'.pos.ne'
  unfold Flow.slope at hn
  rw [hv] at hn
  have e₂ : deriv (P d) t = deriv (F (y d)) t := by
    field_simp [hnz] at hn
    exact hn
  rw [Flow.schwarz_as_jet hr,Flow.schwarz_as_jet hr'] at hs
  unfold Flow.flowSchwarz at hs
  rw [hv,e₂] at hs
  refine ⟨hv,e₂,?_⟩
  change deriv (deriv (P d)) t =
    deriv (deriv (F (y d))) t + F (y d) t * (κ*(F (y d) t * v))
  have eq : deriv (deriv (P d)) t / F (y d) t =
      deriv (deriv (F (y d))) t / F (y d) t + κ * F (y d) t * v := by linarith only [hs]
  field_simp [hnz] at eq
  linarith only [eq]

theorem live.variation (hp : live μ t) (hd : d ∈ Ioo 0 t) (hk : k μ d = 0) :
    T35.SchwarzBridge.Variation d t (phi μ) (k μ) (k₁ μ) (k₂ μ)
      (fun x => A μ x t) (fun x => B μ x t)
      (fun x => peak (u μ) (above (phi μ) (A μ) x t) t)
      (fun x => peak (u μ) (below (phi μ) (B μ) x t) t)
      (fun x => peak (A μ) x t) (fun x => peak (B μ) x t)
      (triple (velocity (A μ) (peak (A μ))) id t)
      (triple (velocity (B μ) (peak (B μ))) id t)
      (triple (peak (u μ)) (fun x => above (phi μ) (A μ) x t) t)
      (triple (peak (u μ)) (fun x => below (phi μ) (B μ) x t) t) := by
  have H := hp.levels hd
  obtain ⟨ha,hb⟩ := hp.branches hd
  have hu := H.upper
  have rates : Rates d t (fun x => A μ x t) (fun x => B μ x t)
      (fun x => peak (A μ) x t) (fun x => peak (B μ) x t) (k μ) :=
    Rates.of_inverse (X := A μ) (Y := B μ) (G := peak (A μ)) (H := peak (B μ))
      (fun _ hx => ⟨_,_,H.first hx⟩)
  have hx := left_mem_Ico.mpr hd.2
  have ap := hu.up d hx
  have bp := hu.vp d hx
  have pa := ha.panel ap
  have pb := hb.panel bp
  have ha' := side_of_branch (φ := phi μ) ha ap (fun _ hx => phi_derivative hx.1)
  have hb' := side_of_branch (φ := -phi μ) hb bp
    (fun _ hx => (phi_derivative (μ := μ) hx.1).neg)
  obtain ⟨curve,ua,ub⟩ := upper_data hu rates H.charts
  obtain ⟨ma,mb⟩ := H.matching hd.1 ha hb
  have O := Ordinate.of_chart hu H.charts hk ma mb
  have hd' : d ∈ Icc 0 d := right_mem_Icc.mpr hd.1.le
  refine ⟨ha',hb',curve,lower_of_panel pa,lower_of_panel pb,ua,ub,?_,?_,?_,?_⟩
  · exact glue O.plus (pa.reg d hd')
  · have e := glue (y := fun x => below (phi μ) (B μ) x t) (P := velocity (B μ) (peak (B μ)))
      O.minus (pb.reg d hd')
    simp only [mul_neg] at e
    exact e
  · simp only [T35.SchwarzBridge.Triple.N,triple,hu.meet]
  · simp only [T35.SchwarzBridge.Triple.S,T35.SchwarzBridge.Triple.N,triple,hu.meet]

theorem k₂_continuous (μ : Model) {x : ℝ} (hx : 0 < x) : ContinuousAt (k₂ μ) x := by
  have J := OddJet.profile_jet μ.tail μ.a μ.b μ.c μ.shape
  have hp := mul_pos two_pos hx
  have cp := ((J.dG₂ (2*x) hp).comp x ((hasDerivAt_id' x).const_mul (2 : ℝ))).continuousAt
  exact (continuousAt_const.mul cp).div ((T35.Shape.sqrt_twice hx).continuousAt.pow 5)
    (pow_ne_zero _ (Real.sqrt_pos.mpr hp).ne')

theorem live.transport_of_germ (hp : live μ t) (hd : d ∈ Ioo 0 t) (hk : k μ d = 0)
    (hx : OddAxis.X μ.tail (knobs μ) =ᶠ[𝓝 t] velocity (A μ) (peak (A μ)) 0)
    (hy : OddAxis.Y μ.tail (knobs μ) =ᶠ[𝓝 t] velocity (B μ) (peak (B μ)) 0) :
    Nonempty (T35.SchwarzJet.Transport d t (phi μ) (k μ) (k₁ μ) (k₂ μ)
      (deriv (Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ))) t)
      (Flow.Z (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t)) := by
  obtain ⟨ha,hb,_⟩ := OddAxis.regular hp
  refine ⟨T35.SchwarzBridge.transport (hp.variation hd hk) hd.1.le hd.2.le
    (OddGain.integrable μ hd.1.le)
    (fun _ hr => (k₁_derivative (hd.1.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun _ hr => (k₂_continuous μ (hd.1.trans_le hr.1)).continuousWithinAt) ?_ ?_⟩
  · rw [(Flow.ratioLog_derivative ha.first hb.first ha.pos.ne' hb.pos.ne').deriv]
    unfold Flow.slope
    rw [hx.eq_of_nhds,hy.eq_of_nhds,hx.deriv.eq_of_nhds,hy.deriv.eq_of_nhds]
    rfl
  · rw [Flow.Z,Flow.schwarz_as_jet ha,Flow.schwarz_as_jet hb]
    unfold Flow.flowSchwarz
    rw [hx.eq_of_nhds,hy.eq_of_nhds,hx.deriv.eq_of_nhds,hy.deriv.eq_of_nhds,
      hx.deriv.deriv.eq_of_nhds,hy.deriv.deriv.eq_of_nhds]
    rfl

end Rotor.OddOrbit
end
