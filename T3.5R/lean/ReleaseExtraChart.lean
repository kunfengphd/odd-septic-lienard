import ReleaseExtraAccess
import DoubleChart
import ReleaseJetFactor

/-! Joint continuation in both low-order coefficients through every positive
fold, and conversion from the peak-energy coordinate to displacement units. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Release
open OddOrbit OddRotate DGlobal

abbrev Param := ℝ × ℝ
abbrev Point := Param × ℝ
abbrev Data := Point × ℝ

def model (μ : Model) (p : Param) := OddSharp.adjust μ p.1 p.2 0
def G (μ : Model) (z : Data) := E (vary (model μ z.1.1) z.1.2) z.2
def ht (L Q : ℝ) := (Q/L)^2/2
def F (μ : Model) (L : ℝ) (z : Data) := E (vary (model μ z.1.1) z.2) (ht L z.1.2)
def peakQ (L t : ℝ) := L*Real.sqrt (2*t)

variable {μ : Model} {p₀ p : Param} {c t L ν : ℝ}

theorem smoothGap (hl : live (vary (model μ p) c) t) :
    ContDiffAt ℝ ω (G μ) ((p,c),t) ∧
    ∀ᶠ z : Data in 𝓝 ((p,c),t), live (vary (model μ z.1.1) z.1.2) z.2 := by
  let k : Data → AnalyticFlow.Data := fun z => ((μ.ε,z.1.1.1,z.1.1.2,z.1.2),z.2)
  have hk : ContDiffAt ℝ ω k ((p,c),t) := by unfold k; fun_prop
  have hd : k ((p,c),t) ∈ AnalyticFlow.domain μ.tail := hl
  exact ⟨((AnalyticFlow.energy_analytic _ _ hd).contDiffAt).comp _ hk,
    hk.continuousAt.eventually ((AnalyticFlow.domain_open _).mem_nhds hd)⟩

theorem chart (h : coeff μ) (hc : 0 < c) (hs : critical (vary (model μ p₀) c) t) :
    ∃ C T : Param → ℝ, C p₀ = c ∧ T p₀ = t ∧
      ContDiffAt ℝ ω C p₀ ∧ ContDiffAt ℝ ω T p₀ ∧
      ∀ᶠ p in 𝓝 p₀, 0 < C p ∧ critical (vary (model μ p) (C p)) (T p) := by
  have hz : G μ ((p₀,c),t) = 0 := hs.2.1
  have hd : DoubleChart.slope (G μ) ((p₀,c),t) = 0 := hs.2.2
  have h₂ : deriv (fun s => DoubleChart.slope (G μ) ((p₀,c),s)) t ≠ 0 :=
    (direction (μ := vary (model μ p₀) c) h.adm hc.le hs.1 hs.2.1 hs.2.2).ne'
  have h₃ : deriv (fun s => G μ ((p₀,s),t)) c ≠ 0 :=
    (transverse (μ := vary (model μ p₀) c) hs.1).ne'
  obtain ⟨hf,hl⟩ := smoothGap hs.1
  obtain ⟨T,he,hT,hT'⟩ := DoubleChart.solve (DoubleChart.slope_smooth hf) hd h₂
  let g := fun z : Point => G μ (z,T z)
  have hj : ContDiffAt ℝ ω (fun z => (z,T z)) (p₀,c) := contDiffAt_id.prodMk hT
  have hg : ContDiffAt ℝ ω g (p₀,c) :=
    ContDiffAt.comp (g := G μ) _ (by rw [he];exact hf) hj
  have h₄ : deriv (fun v => g (p₀,v)) c = deriv (fun v => G μ ((p₀,v),t)) c :=
    DoubleChart.envelope hf hd he hT (γ := fun v => (p₀,v)) rfl (by fun_prop)
  obtain ⟨C,heC,hC,hC'⟩ := DoubleChart.solve hg (by simpa only [g,he] using hz) (h₄.trans_ne h₃)
  have hk : ContDiffAt ℝ ω (fun p => (p,C p)) p₀ := contDiffAt_id.prodMk hC
  have hn : Tendsto (fun p => (p,C p)) (𝓝 p₀) (𝓝 (p₀,c)) := by
    rw [← heC]; exact hk.continuousAt
  have hm : Tendsto (fun z => (z,T z)) (𝓝 (p₀,c)) (𝓝 ((p₀,c),t)) := by
    rw [← he]; exact hj.continuousAt
  refine ⟨C,fun p => T (p,C p),heC,by simp only [heC,he],hC,
    ContDiffAt.comp (g := T) _ (by rw [heC];exact hT) hk,?_⟩
  filter_upwards [hC.continuousAt.eventually (lt_mem_nhds (heC.symm ▸ hc : 0 < C p₀)),
    hn.eventually hC',hn.eventually (hm.eventually hT'),hn.eventually (hm.eventually hl)]
    with p hp hz' hd' hl'
  exact ⟨hp,hl',hz'.mpr rfl,hd'.mpr rfl⟩

theorem peak_pos (hL : 0 < L) (ht' : 0 < t) : 0 < peakQ L t :=
  mul_pos hL (Real.sqrt_pos.2 (by positivity))

theorem peak_ht (hL : 0 < L) (ht' : 0 < t) : ht L (peakQ L t) = t := by
  unfold ht peakQ
  rw [mul_div_cancel_left₀ _ hL.ne',Real.sq_sqrt (by positivity)]
  ring

theorem height_deriv (L Q : ℝ) : HasDerivAt (ht L) (Q/L/L) Q := by
  have h := (((hasDerivAt_id' Q).div_const L).pow 2).div_const 2
  have e : Q/L/L = ((2:ℕ) : ℝ) * (Q / L) ^ (2-1 : ℕ) * (1/L) / 2 := by
    norm_num
    ring
  rw [e]; exact h

theorem root_deriv (hL : 0 < L) (hs : critical (vary (model μ p) c) t) :
    let q := peakQ L t
    let f := fun w => F μ L ((p,w),c)
    deriv f q = 0 ∧ deriv (deriv f) q =
      deriv (deriv (E (vary (model μ p) c))) t * (Real.sqrt (2*t)/L)^2 := by
  let M := vary (model μ p) c
  let q := peakQ L t
  have he : ht L q = t := peak_ht hL hs.1.hits.1
  let f := fun w => F μ L ((p,w),c)
  have hh : deriv f =ᶠ[𝓝 q] fun w => deriv (E M) (ht L w) * (w/L/L) := by
    have hn : Tendsto (ht L) (𝓝 q) (𝓝 t) := by
      rw [← he]; exact (height_deriv L q).continuousAt
    filter_upwards [hn.eventually hs.1.near] with w hw
    exact (hw.energy_analytic.differentiableAt.hasDerivAt.comp w (height_deriv L w)).deriv
  have hzero : deriv (E M) t = 0 := hs.2.2
  have hd : DifferentiableAt ℝ (deriv (E M)) (ht L q) := by
    rw [he]
    have hi : ContDiffAt ℝ ω (E M) t := hs.1.energy_analytic.contDiffAt
    exact (hi.derivWithin (m := ω) (by simp)).analyticAt.differentiableAt
  have hq : q/L/L = Real.sqrt (2*t)/L := by
    unfold q peakQ
    rw [mul_div_cancel_left₀ _ hL.ne']
  constructor
  · exact hh.eq_of_nhds.trans (by rw [he,hzero,zero_mul])
  · change deriv (deriv f) q = deriv (deriv (E M)) t * _
    rw [hh.deriv.eq_of_nhds]
    have dv := (hd.hasDerivAt.comp q (height_deriv L q)).mul
      (((hasDerivAt_id' q).div_const L).div_const L)
    refine dv.deriv.trans ?_
    simp only [Function.comp_apply,he,hzero,hq]
    ring

theorem smoothF (hL : 0 < L) (hs : critical (vary (model μ p) c) t) :
    ContDiffAt ℝ ω (F μ L) ((p,peakQ L t),c) := by
  let k : Data → Data := fun z => ((z.1.1,z.2),ht L z.1.2)
  have hk : ContDiffAt ℝ ω k ((p,peakQ L t),c) := by unfold k ht; fun_prop
  have hf : ContDiffAt ℝ ω (G μ) (k ((p,peakQ L t),c)) := by
    simp only [k,peak_ht hL hs.1.hits.1]
    exact (smoothGap hs.1).1
  exact hf.comp _ hk

theorem critF (h : coeff μ) (hL : 0 < L) (hc : 0 < c)
    (hs : critical (vary (model μ p) c) t) :
    let q := peakQ L t
    F μ L ((p,q),c) = 0 ∧ deriv (fun w => F μ L ((p,w),c)) q = 0 ∧
    0 < deriv (fun y => F μ L ((p,q),y)) c ∧
    0 < deriv (deriv (fun w => F μ L ((p,w),c))) q := by
  have e := peak_ht hL hs.1.hits.1
  refine ⟨?_,(root_deriv hL hs).1,?_,?_⟩
  · simp only [F,e]; exact hs.2.1
  · simp only [F,e]; exact transverse (μ := vary (model μ p) c) hs.1
  · rw [(root_deriv hL hs).2]
    apply mul_pos (direction (μ := vary (model μ p) c) h.adm hc.le hs.1 hs.2.1 hs.2.2)
    have ht' := hs.1.hits.1
    positivity

end Rotor.Release
end
