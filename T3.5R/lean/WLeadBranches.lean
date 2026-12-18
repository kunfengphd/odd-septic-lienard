import WLeadChart
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open VarFlow

variable {P : Law} {G : ℝ → ℝ → ℝ} {b z : ℝ}

theorem Center.args_smooth (h : Center P G b z) :
    ContDiffAt ℝ ω (args P) ((0,b),z) := by
  have hp : ContDiffAt ℝ ω (fun p : DoubleChart.Args => P p.1) ((0,b),z) :=
    h.smooth.comp (f := Prod.fst) _ contDiffAt_fst
  exact hp.fst.prodMk (hp.snd.fst.prodMk (hp.snd.snd.fst.prodMk
    (hp.snd.snd.snd.fst.prodMk (hp.snd.snd.snd.snd.prodMk contDiffAt_snd))))

theorem Center.regular (h : Center P G b z) :
    ContDiffAt ℝ ω (surface P) ((0,b),z) := by
  apply ContDiffAt.comp (g := normalized) (f := args P) _ _ h.args_smooth
  unfold args
  dsimp only
  rw [h.zero]
  exact normal_smooth _ _ _ _ h.pos

theorem Center.identify (h : Center P G b z) (v : ℝ) {t : ℝ} (ht : 0 < t) :
    surface P ((0,v),t) = G v t := by
  unfold surface args
  dsimp only
  rw [h.zero,normal_zero _ _ _ _ ht]
  exact h.poly v t

theorem Center.at_zero (h : Center P G b z) :
    surface P ((0,b),z) = 0 ∧
    deriv (fun t => surface P ((0,b),t)) z = 0 ∧
    deriv (deriv (fun t => surface P ((0,b),t))) z ≠ 0 ∧
    deriv (fun v => surface P ((0,v),z)) b ≠ 0 := by
  have he : (fun t => surface P ((0,b),t)) =ᶠ[𝓝 z] G b :=
    (eventually_gt_nhds h.pos).mono fun _ ht => h.identify _ ht
  have hm : (fun v => surface P ((0,v),z)) = fun v => G v z :=
    funext fun v => h.identify v h.pos
  exact ⟨(h.identify _ h.pos).trans h.double.root,he.deriv_eq.trans h.double.stationary,
    he.deriv.deriv_eq.trans_ne h.double.strict,(congrArg (fun f => deriv f b) hm).trans_ne
      h.double.parameter⟩

theorem Center.domain_near (h : Center P G b z) :
    ∀ᶠ q in 𝓝 ((0,b),z), chart (args P q) ∈ domain septic := by
  have h₀ : chart (args P ((0,b),z)) ∈ domain septic := by
    unfold chart args
    dsimp only
    rw [h.zero]
    exact domain_zero _ _ _ _ _ h.pos
  have hh : Continuous chart := by unfold chart; fun_prop
  exact (hh.continuousAt.comp (f := args P) h.args_smooth.continuousAt).eventually
    ((domain_open _).mem_nhds h₀)

def Track (P : Law) (b z : ℝ) (B Z : ℝ → ℝ) :=
  B 0 = b ∧ Z 0 = z ∧ AnalyticAt ℝ B 0 ∧ AnalyticAt ℝ Z 0 ∧
  deriv B 0 = -deriv (fun w => surface P ((w,b),z)) 0 /
    deriv (fun v => surface P ((0,v),z)) b ∧
  (∀ᶠ w in 𝓝 0, FoldPoint P w (B w) (Z w)) ∧
  ∀ᶠ w in 𝓝 0, surface P ((w,B w),Z w) = 0 ∧ DoubleChart.slope (surface P) ((w,B w),Z w) = 0

theorem Center.branch (h : Center P G b z) :
    ∃ B Z : ℝ → ℝ, Track P b z B Z := by
  obtain ⟨hf,hg,hh,hk⟩ := h.at_zero
  obtain ⟨B,Z,hB,hZ,ha,hc,hd,he⟩ := DoubleChart.branch h.regular hf hg hh hk
  refine ⟨B,Z,hB,hZ,ha,hc,hd,?_,he⟩
  let γ := fun t : ℝ => ((t,B t),Z t)
  have ht : Tendsto γ (𝓝 0) (𝓝 ((0,b),z)) := by
    rw [← hB,← hZ]
    exact ((continuousAt_id.prodMk ha.continuousAt).prodMk hc.continuousAt).tendsto
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < Z t :=
    hc.continuousAt.eventually (eventually_gt_nhds (h.pos.trans_eq hZ.symm))
  filter_upwards [he,hp,ht.eventually h.domain_near,
    ht.eventually h.regular.analyticAt.eventually_analyticAt] with t he' hp' hd' ha'
  have hs : DifferentiableAt ℝ (fun u => surface P ((t,B t),u)) (Z t) :=
    ha'.differentiableAt.comp (f := fun u => ((t,B t),u)) _ (by fun_prop)
  exact normal_stationary hp' hd' hs he'.1 he'.2

def first : Law := fun p => (p.1,1,-1,p.2,0)
def second : Law := fun p => (p.1,1,0,-1,p.2)
def third (ε a : ℝ) : Law := fun p => (ε*p.1^2/a,p.1/a^2,1,-1,p.2)

theorem first_center : Center first firstG (5/21) (4/7) :=
  ⟨by unfold first; fun_prop,fun _ => rfl,fun _ _ => rfl,by norm_num,first_double⟩

theorem second_center : Center second secondG (2/Real.sqrt 35) (4/Real.sqrt 35) :=
  ⟨by unfold second;fun_prop,fun _ => rfl,fun _ _ => rfl,by positivity,second_double⟩

theorem third_center (ε a : ℝ) : Center (third ε a) thirdG (9/40) (3/5) := by
  refine ⟨by unfold third; fun_prop,?_,?_,by norm_num,third_double⟩
  · intro v; simp [third]
  · intro v t; simp [third,thirdG]
end Rotor.WLead
end
