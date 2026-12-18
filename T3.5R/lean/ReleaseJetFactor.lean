import DivideAnalytic
import DoubleChart

/-! Analytic division across a moving graph. The stationary value is
removed twice in the release variable and once in the unfolding variable. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.ReleaseJet

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {x : A} {g : A → ℝ} {f : A × ℝ → ℝ}

theorem divide_graph (hg : ContDiffAt ℝ ω g x)
    (hf : ContDiffAt ℝ ω f (x,g x)) :
    ∃ d : A × ℝ → ℝ, ContDiffAt ℝ ω d (x,g x) ∧
      (∀ᶠ p in 𝓝 x, d (p,g p) = deriv (fun t => f (p,t)) (g p)) ∧
      ∀ᶠ z in 𝓝 (x,g x), f z - f (z.1,g z.1) = (z.2 - g z.1) * d z := by
  let u : ℝ × A → A × ℝ := fun z => (z.2,z.1+g z.2)
  let v : A × ℝ → ℝ × A := fun z => (z.2-g z.1,z.1)
  have hu : ContDiffAt ℝ ω u (0,x) :=
    contDiffAt_snd.prodMk (contDiffAt_fst.add (hg.comp _ contDiffAt_snd))
  have hv : ContDiffAt ℝ ω v (x,g x) :=
    (contDiffAt_snd.sub (hg.comp _ contDiffAt_fst)).prodMk contDiffAt_fst
  have vu : v (x,g x) = (0,x) := by simp [v]
  have hu' : ContDiffAt ℝ ω (f ∘ u) (0,x) :=
    ContDiffAt.comp _ (by simpa [u] using hf : ContDiffAt ℝ ω f (u (0,x))) hu
  obtain ⟨D,hD,he⟩ := Divide.factor hu'.analyticAt
  let d := D ∘ v
  have hd : ContDiffAt ℝ ω d (x,g x) :=
    ContDiffAt.comp _ (by rw [vu]; exact hD.contDiffAt : ContDiffAt ℝ ω D (v (x,g x))) hv
  have eq : ∀ᶠ z in 𝓝 (x,g x), f z - f (z.1,g z.1) = (z.2 - g z.1) * d z := by
    have ht : Tendsto v (𝓝 (x,g x)) (𝓝 (0,x)) := vu ▸ hv.continuousAt.tendsto
    filter_upwards [ht.eventually he] with z hz
    simpa only [Function.comp_apply,u,v,sub_add_cancel,zero_add, d] using hz
  refine ⟨d,hd,?_,eq⟩
  have ht : Tendsto (fun p => (p,g p)) (𝓝 x) (𝓝 (x,g x)) :=
    continuousAt_id.prodMk hg.continuousAt
  filter_upwards [ht.eventually eq.eventually_nhds,
    ht.eventually (hd.eventually (by simp)),ht.eventually (hf.eventually (by simp))] with p ep dp fp
  have hi : ContDiffAt ℝ ω (fun t : ℝ => (p,t)) (g p) := contDiffAt_const.prodMk contDiffAt_id
  have df := (fp.comp _ hi).analyticAt.differentiableAt.hasDerivAt
  have dd := (dp.comp _ hi).analyticAt.differentiableAt.hasDerivAt
  have E : (fun t => f (p,t) - f (p,g p)) =ᶠ[𝓝 (g p)] fun t => (t-g p)*d (p,t) :=
    hi.continuousAt.eventually ep
  have hx := ((hasDerivAt_id' (g p)).sub_const (g p)).mul dd
  have h := (hx.congr_of_eventuallyEq E).unique (df.sub_const (f (p,g p)))
  simpa [Function.comp_def] using h

theorem twice_graph (hg : ContDiffAt ℝ ω g x) (hf : ContDiffAt ℝ ω f (x,g x))
    (h0 : ∀ᶠ p in 𝓝 x, f (p,g p) = 0 ∧ deriv (fun t => f (p,t)) (g p) = 0) :
    ∃ b : A × ℝ → ℝ, ContDiffAt ℝ ω b (x,g x) ∧
      (∀ᶠ p in 𝓝 x, deriv (deriv (fun t => f (p,t))) (g p) = 2 * b (p,g p)) ∧
      ∀ᶠ z in 𝓝 (x,g x), f z = (g z.1 - z.2)^2 * b z := by
  obtain ⟨d,hd,h1,he⟩ := divide_graph hg hf
  obtain ⟨b,hb,h2,he'⟩ := divide_graph hg hd
  have ht : Tendsto (fun p => (p,g p)) (𝓝 x) (𝓝 (x,g x)) :=
    continuousAt_id.prodMk hg.continuousAt
  refine ⟨b,hb,?_,?_⟩
  · filter_upwards [ht.eventually he.eventually_nhds,
      ht.eventually (hd.eventually (by simp)),h2] with p ep dp bp
    have hi : ContDiffAt ℝ ω (fun t : ℝ => (p,t)) (g p) := contDiffAt_const.prodMk contDiffAt_id
    have da : AnalyticAt ℝ (fun t => d (p,t)) (g p) := (dp.comp _ hi).analyticAt
    have E : (fun t => f (p,t) - f (p,g p)) =ᶠ[𝓝 (g p)] fun t => (t-g p)*d (p,t) :=
      hi.continuousAt.eventually ep
    have de : deriv (fun t => f (p,t)) =ᶠ[𝓝 (g p)] fun t =>
        1*d (p,t) + (t-g p)*deriv (fun s => d (p,s)) t := by
      filter_upwards [E.eventually_nhds, da.eventually_analyticAt] with t et dt
      have H := (((hasDerivAt_id' t).sub_const (g p)).mul
        dt.differentiableAt.hasDerivAt).congr_of_eventuallyEq et
      simpa using! (H.add_const (f (p,g p))).deriv
    rw [de.deriv_eq, bp]
    refine (((da.differentiableAt.hasDerivAt.const_mul 1).add
      (((hasDerivAt_id' (g p)).sub_const (g p)).mul
        da.deriv.differentiableAt.hasDerivAt)).deriv).trans ?_
    ring
  · filter_upwards [he,he',continuousAt_fst.eventually h0,
      continuousAt_fst.eventually h1] with z ez ez' hz hz'
    rw [hz.1,sub_zero] at ez
    rw [hz',hz.2,sub_zero] at ez'
    rw [ez,ez']
    ring

abbrev Param := ℝ × ℝ
abbrev Point := Param × ℝ
abbrev Data := Point × ℝ

theorem factor_fold {F : Data → ℝ} {C Qstar : Param → ℝ} {p₀ : Param} {ν : ℝ}
    (hν : 0 < ν) (hc : ContDiffAt ℝ ω C p₀) (hq : ContDiffAt ℝ ω Qstar p₀)
    (hf : ContDiffAt ℝ ω F ((p₀,Qstar p₀),C p₀))
    (hcrit : ∀ᶠ p in 𝓝 p₀, F ((p,Qstar p),C p) = 0 ∧
      deriv (fun q => F ((p,q),C p)) (Qstar p) = 0 ∧
      0 < deriv (fun c => F ((p,Qstar p),c)) (C p) ∧
      0 < deriv (deriv (fun q => F ((p,q),C p))) (Qstar p)) :
    ∃ B : Point → ℝ, ContDiffAt ℝ ω B (p₀,Qstar p₀) ∧ 0 < B (p₀,Qstar p₀) ∧
      (∀ᶠ p in 𝓝 p₀, B (p,Qstar p) =
        deriv (deriv (fun q => F ((p,q),C p))) (Qstar p) /
          (2*ν*deriv (fun c => F ((p,Qstar p),c)) (C p))) ∧
      ∀ᶠ z in 𝓝 (p₀,Qstar p₀), F (z,C z.1 - ν*(Qstar z.1-z.2)^2 * B z) = 0 := by
  let x : Point := (p₀,Qstar p₀)
  let c : Point → ℝ := fun z => C z.1
  let f : Point → ℝ := fun z => F (z,c z)
  have ca : ContDiffAt ℝ ω c x := hc.comp x contDiffAt_fst
  have fa : ContDiffAt ℝ ω f x := hf.comp x (contDiffAt_id.prodMk ca)
  obtain ⟨a,ha,he,he'⟩ := twice_graph hq fa (hcrit.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨d,hd,hd₁,hd₂⟩ := divide_graph ca hf
  have base := hcrit.self_of_nhds
  obtain ⟨ψ,hψ,hψa,hψe⟩ := DoubleChart.solve hf base.1 base.2.2.1.ne'
  let i : Param → Point := fun p => (p,Qstar p)
  let j : Point → Data := fun z => (z,ψ z)
  have ti : Tendsto i (𝓝 p₀) (𝓝 x) := continuousAt_id.prodMk hq.continuousAt
  have ja : ContDiffAt ℝ ω j x := contDiffAt_id.prodMk hψa
  have jx : j x = (x,C p₀) := Prod.ext rfl hψ
  have tj : Tendsto j (𝓝 x) (𝓝 (x,C p₀)) := jx ▸ ja.continuousAt.tendsto
  have td : ContDiffAt ℝ ω (d ∘ j) x := (show ContDiffAt ℝ ω d (j x) by
    rw [jx]; exact hd).comp _ ja
  have dx : 0 < d (j x) := by rw [jx]; exact hd₁.self_of_nhds.symm ▸ base.2.2.1
  let B : Point → ℝ := fun z => a z / (ν*d (j z))
  have ba : ContDiffAt ℝ ω B x := ha.div (contDiffAt_const.mul td) (mul_pos hν dx).ne'
  have ec : ∀ᶠ p in 𝓝 p₀, B (p,Qstar p) =
        deriv (deriv (fun q => F ((p,q),C p))) (Qstar p) /
          (2*ν*deriv (fun s => F ((p,Qstar p),s)) (C p)) := by
    have tq : Tendsto (fun p => (i p,C p)) (𝓝 p₀) (𝓝 (x,C p₀)) :=
      ti.prodMk_nhds hc.continuousAt.tendsto
    filter_upwards [he,ti.eventually hd₁,hcrit,tq.eventually hψe] with p hp dp cp ep
    have w : ψ (i p) = C p := ep.mp cp.1
    change a (i p) / (ν*d (i p,ψ (i p))) = _
    rw [w, hp, show d (i p,C p) = _ from dp]
    simp only [c, i]
    ring
  refine ⟨B,ba,ec.self_of_nhds.symm ▸
    div_pos base.2.2.2 (mul_pos (mul_pos (by norm_num) hν) base.2.2.1),ec,?_⟩
  filter_upwards [tj.eventually hψe, tj.eventually hd₂, he',
    td.continuousAt.eventually (lt_mem_nhds (show 0 < (d ∘ j) x from dx))] with z ez dz az nz
  have h0 : F (z,ψ z) = 0 := ez.mpr rfl
  change F (z,ψ z) - f z = (ψ z - c z)*d (j z) at dz
  rw [h0,az] at dz
  have nd : d (j z) ≠ 0 := ne_of_gt nz
  have lhs : c z - ν*(Qstar z.1-z.2)^2 * B z = ψ z := by
    dsimp only [B]
    field_simp
    linarith
  exact (congrArg (fun y => F (z,y)) lhs).trans h0

end Rotor.ReleaseJet
end
