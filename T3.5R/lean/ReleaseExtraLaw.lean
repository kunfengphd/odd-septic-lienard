import ReleaseExtraInf

/-! Uniform control of all intermediate speeds near a moving stationary zero.
The threshold is defined from physical access before any analytic formula
for it is used. -/
open Set Filter
open scoped Topology ContDiff ENat
noncomputable section
namespace Rotor.Release
open OddOrbit OddRotate DGlobal

variable {μ : Model} {p₀ : Param} {c t L ν Ωref cref : ℝ} {I : Set ℝ}
  {C T q : Param → ℝ} {B : Point → ℝ}

theorem uniform_strip {x : Point} {f g : Point → ℝ} {P : Point → ℝ → Prop}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (he : f x = g x)
    (hp : ∀ᶠ z : Point × ℝ in 𝓝 (x,g x), P z.1 z.2) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ Icc (f z) (g z), P z y := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨l,r,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [hU,hf.eventually (lt_mem_nhds (show l < f x by rw [he];exact h₁.1)),
    hg.eventually (gt_mem_nhds h₁.2)] with z hz h₃ h₄
  intro y hy
  exact hUV (show (z,y) ∈ U ×ˢ V from
    ⟨hz,h₂ ⟨lt_of_lt_of_le h₃ hy.1,lt_of_le_of_lt hy.2 h₄⟩⟩)

/-- The unscaled coefficient in the one-sided expansion. -/
def beta (μ : Model) (L ν : ℝ) (p : Param) (c t : ℝ) :=
  let m := model μ p
  (Real.sqrt (2*t))^2 * deriv (deriv (E (vary m c))) t /
    (2 * ν * L^2 * deriv (fun y => E (vary m y) t) c)

theorem beta_at (hL : 0 < L) (hs : critical (vary (model μ p₀) c) t) :
    deriv (deriv (fun y => F μ L ((p₀,y),c))) (peakQ L t) /
      (2*ν*deriv (fun k => F μ L ((p₀,peakQ L t),k)) c) =
      beta μ L ν p₀ c t := by
  rw [(root_deriv hL hs).2]
  simp only [F,peak_ht hL hs.1.hits.1,beta,div_eq_mul_inv,mul_inv_rev]
  ring

def excess (ν Ωref cref : ℝ) (C q : Param → ℝ) (B : Point → ℝ) (z : Point) :=
  Ωref + (cref - C z.1)/ν + (max (q z.1-z.2) 0)^2 * B z

def Physical (μ : Model) (L ν Ωref cref : ℝ) (I : Set ℝ)
    (C q : Param → ℝ) (B : Point → ℝ) (z : Point) : Prop :=
  let Ω := threshold μ L ν Ωref cref I z
  Ω ∈ I ∧ (triggering μ L ν Ωref cref I z).Nonempty ∧
  IsGLB (triggering μ L ν Ωref cref I z) Ω ∧
  triggering μ L ν Ωref cref I z = I ∩ Ioi Ω ∧
  (z.2 < q z.1 → AtInner (vary (model μ z.1) (damping ν Ωref cref Ω)) (z.2/L)) ∧
  Ω = excess ν Ωref cref C q B z

theorem physical (h : coeff μ) (hL : 0 < L) (hν : 0 < ν)
    (hI : IsOpen I) (hd : ∀ Ω ∈ I, 0 < damping ν Ωref cref Ω)
    (hΩ : speed ν Ωref cref (C p₀) ∈ I)
    (hC : ContDiffAt ℝ ω C p₀) (hq : ContDiffAt ℝ ω q p₀)
    (hb : ContDiffAt ℝ ω B (p₀,q p₀)) (hb' : 0 < B (p₀,q p₀))
    (hs : ∀ᶠ p in 𝓝 p₀, 0 < C p ∧ 0 < q p ∧
      critical (vary (model μ p) (C p)) (ht L (q p)))
    (he : ∀ᶠ z in 𝓝 (p₀,q p₀), F μ L (z,C z.1 - ν*(q z.1-z.2)^2 * B z) = 0) :
    ∀ᶠ z in 𝓝 (p₀,q p₀), Physical μ L ν Ωref cref I C q B z := by
  let x := (p₀,q p₀)
  let g : Point → ℝ := fun z => C z.1
  let d : Point → ℝ := fun z => C z.1 - ν*(q z.1-z.2)^2 * B z
  let a : Point → ℝ := fun z => thresholdC ν (C z.1) (q z.1) z.2 (B z)
  have hc : ContinuousAt g x := hC.continuousAt.comp continuousAt_fst
  have hv : ContinuousAt (fun z : Point => q z.1 - z.2) x :=
    (hq.continuousAt.comp continuousAt_fst).sub continuousAt_snd
  have hf : ContinuousAt d x :=
    hc.sub ((continuousAt_const.mul (hv.pow 2)).mul hb.continuousAt)
  have ha : ContinuousAt a x :=
    hc.sub ((continuousAt_const.mul ((hv.max continuousAt_const).pow 2)).mul hb.continuousAt)
  have ha₀ : a x = C p₀ := by simp [a,x,thresholdC]
  have hd₀ : d x = g x := by simp [d,x,g]
  have hs₀ := hs.self_of_nhds
  have hs' : ContinuousAt (fun z => speed ν Ωref cref (a z)) x :=
    continuousAt_const.add ((continuousAt_const.sub ha).div_const ν)
  have hΩ' : speed ν Ωref cref (a x) ∈ I := ha₀.symm ▸ hΩ
  have hl : ∀ᶠ z in 𝓝 x, ∀ y ∈ Icc (d z) (g z),
      live (vary (model μ z.1) y) (ht L z.2) := by
    apply uniform_strip hf hc hd₀
    let k : Data → Data := fun z => ((z.1.1,z.2),ht L z.1.2)
    have hk : ContinuousAt k (x,g x) := by unfold k ht; fun_prop
    exact hk.eventually (smoothGap hs₀.2.2.1).2
  have hp : 0 < d x := hd₀.symm ▸ (show 0 < g x from hs₀.1)
  have ht₀ : Tendsto (fun z : Point => z.1) (𝓝 x) (𝓝 p₀) := continuousAt_fst
  filter_upwards [ht₀.eventually hs,he,hl,hf.eventually (lt_mem_nhds hp),
    hb.continuousAt.eventually (lt_mem_nhds hb'),hs'.eventually (hI.mem_nhds hΩ'),
    (show ContinuousAt Prod.snd x from continuousAt_snd).eventually
      (lt_mem_nhds (show 0 < x.2 from hs₀.2.1))] with z hz he' hl' h₁ h₂ h₃ h₄
  obtain ⟨hacc,hstay⟩ := pointwise (μ := model μ z.1) h hL hν h₄ hz.2.1 h₂ hz.1
    hz.2.2 h₁ he' hl'
  let Ω := speed ν Ωref cref (a z)
  have hset : triggering μ L ν Ωref cref I z = I ∩ Ioi Ω := by
    ext y
    change y ∈ I ∧ Access (vary (model μ z.1) (damping ν Ωref cref y)) (z.2/L) ↔
      y ∈ I ∧ Ω < y
    constructor
    · exact fun h' => ⟨h'.1,(speed_lt_iff hν).mp ((hacc _ (hd _ h'.1)).mp h'.2)⟩
    exact fun h' => ⟨h'.1,(hacc _ (hd _ h'.1)).mpr ((speed_lt_iff hν).mpr h'.2)⟩
  obtain ⟨hne,hglb⟩ := threshold_glb (Ω := Ω) hI h₃
  have ht : threshold μ L ν Ωref cref I z = Ω := by
    unfold threshold
    rw [hset]; exact hglb.csInf_eq hne
  unfold Physical
  dsimp only
  rw [ht,hset]
  refine ⟨h₃,hne,hglb,rfl,?_,speed_law hν⟩
  unfold Ω
  rw [speed_eq hν]
  exact hstay

/-- The parameter chart is determined by the original double root.
The comparison uses the physical speeds in the caller's chosen open set. -/
structure Chart (μ : Model) (p₀ : Param) (L ν Ωref cref : ℝ) (I : Set ℝ)
    (C T q : Param → ℝ) (B : Point → ℝ) : Prop where
  analyticC : ContDiffAt ℝ ω C p₀
  analyticT : ContDiffAt ℝ ω T p₀
  analyticQ : ContDiffAt ℝ ω q p₀
  analyticB : ContDiffAt ℝ ω B (p₀,q p₀)
  positive : 0 < B (p₀,q p₀)
  criticalGraph : ∀ᶠ p in 𝓝 p₀,
    Diagram (vary (model μ p)) (C p) ∧ critical (vary (model μ p) (C p)) (T p) ∧
      q p = peakQ L (T p) ∧ 0 < q p ∧
      B (p,q p) = beta μ L ν p (C p) (T p) ∧ 0 < beta μ L ν p (C p) (T p)
  access : ∀ᶠ z in 𝓝 (p₀,q p₀), Physical μ L ν Ωref cref I C q B z

theorem construct (h : coeff μ) (hL : 0 < L) (hν : 0 < ν)
    (hI : IsOpen I) (hd : ∀ Ω ∈ I, 0 < damping ν Ωref cref Ω)
    (hf : Fold (vary (model μ p₀)) c) (hΩ : speed ν Ωref cref c ∈ I) :
    ∃ C T q : Param → ℝ, ∃ B : Point → ℝ, C p₀ = c ∧
      Chart μ p₀ L ν Ωref cref I C T q B := by
  obtain ⟨t,hs⟩ := hf.2
  obtain ⟨C,T,heC,heT,hC,hT,hcrit⟩ := chart h hf.1 hs
  let q := fun p => peakQ L (T p)
  have hq : ContDiffAt ℝ ω q p₀ := by
    apply contDiffAt_const.mul
    apply (contDiffAt_const.mul hT).sqrt
    change 2 * T p₀ ≠ 0
    rw [heT]
    exact (mul_pos two_pos hs.1.hits.1).ne'
  have hF : ContDiffAt ℝ ω (F μ L) ((p₀,q p₀),C p₀) :=
    smoothF hL hcrit.self_of_nhds.2
  obtain ⟨B,hB,hb,he,hr⟩ := ReleaseJet.factor_fold hν hC hq hF
    (hcrit.mono fun _ hp => critF h hL hp.1 hp.2)
  refine ⟨C,T,q,B,heC,hC,hT,hq,hB,hb,?_,?_⟩
  · have hcont : ContinuousAt (fun p => B (p,q p)) p₀ :=
      hB.continuousAt.comp (f := fun p => (p,q p)) (continuousAt_id.prodMk hq.continuousAt)
    filter_upwards [hcrit,he,hcont.eventually (lt_mem_nhds hb)] with p hp hp' hp''
    have hg : Fold (vary (model μ p)) (C p) := ⟨hp.1,T p,hp.2⟩
    have e : B (p,q p) = beta μ L ν p (C p) (T p) := hp'.trans (beta_at hL hp.2)
    have hm : coeff (model μ p) := h
    exact ⟨hm.cSweep.diagram hg,hp.2,rfl,peak_pos hL hp.2.1.hits.1,e,e ▸ hp''⟩
  · apply physical h hL hν hI hd (heC.symm ▸ hΩ) hC hq hB hb _ hr
    filter_upwards [hcrit] with p hp
    refine ⟨hp.1,peak_pos hL hp.2.1.hits.1,?_⟩
    rw [show ht L (q p) = T p from peak_ht hL hp.2.1.hits.1]
    exact hp.2

end Rotor.Release
end
