import PeakExtraGlobal
import D3Threshold

/-! The globally ordered branches are the actual implicit functions on
the open interval and the two analytic square-root germs at its end. -/
open Set Filter Real Asymptotics
open scoped Topology ContDiff
noncomputable section
namespace Rotor.DGlobal
open OddOrbit OddRotate MBranch

variable {μ : Model} {C c t s : ℝ} {u v : ℝ → ℝ}

theorem peak_continue (hl : live (vary μ c) s) (hz : E (vary μ c) s = 0)
    (hd : deriv (E (vary μ c)) s ≠ 0) :
    ∃ w : ℝ → ℝ, w c = s ∧ AnalyticAt ℝ w c ∧
      deriv w c = -deriv (gap μ s) c / deriv (E (vary μ c)) s ∧
      ∀ᶠ d in 𝓝 c, live (vary μ d) (w d) ∧ E (vary μ d) (w d) = 0 := by
  let K : ℝ × ℝ → AnalyticFlow.Data := fun z => ((μ.ε,μ.a,μ.b,z.1),z.2)
  let F := AnalyticFlow.energy μ.tail ∘ K
  have hK : ContDiffAt ℝ ω K (c,s) := by unfold K; fun_prop
  have hk : K (c,s) ∈ AnalyticFlow.domain μ.tail := hl
  have hf : ContDiffAt ℝ ω F (c,s) :=
    (AnalyticFlow.energy_analytic μ.tail _ hk).contDiffAt.comp (f := K) _ hK
  obtain ⟨w,hw,ha,he⟩ := DoubleChart.solve hf hz hd
  have hm : Tendsto (fun d => (d,w d)) (𝓝 c) (𝓝 (c,s)) := by
    rw [← hw]
    exact (continuousAt_id.prodMk ha.continuousAt).tendsto
  have hg : ∀ᶠ d in 𝓝 c, F (d,w d) = 0 := (hm.eventually he).mono fun _ h => h.mpr rfl
  have ho : ∀ᶠ z in 𝓝 (c,s), K z ∈ AnalyticFlow.domain μ.tail :=
    hK.continuousAt.eventually ((AnalyticFlow.domain_open _).mem_nhds hl)
  exact ⟨w,hw,ha.analyticAt,DoubleChart.implicit_slope hf hd hw ha hg,(hm.eventually ho).and hg⟩

theorem PeakBranches.identify (h : PeakBranches (vary μ) C t u v) (hc : c ∈ Ioo 0 C)
    (hl : live (vary μ c) s) (hz : E (vary μ c) s = 0) :
    (s < t → s = u c) ∧ (t < s → s = v c) := by
  have hC : C ∈ Ioc (0:ℝ) C := ⟨hc.1.trans hc.2,le_rfl⟩
  have hu : u c < t := (h.increasing ⟨hc.1,hc.2.le⟩ hC hc.2).trans_eq h.inner
  have hv : t < v c := h.outer.symm.trans_lt (h.decreasing ⟨hc.1,hc.2.le⟩ hC hc.2)
  rcases (h.pair c hc).roots.2.2.2.2.2.2.1 s hl hz with e|e
  · exact ⟨fun _ => e,fun a => (a.not_ge (e.trans_le hu.le)).elim⟩
  exact ⟨fun a => (a.not_ge (hv.le.trans_eq e.symm)).elim,fun _ => e⟩

def PeakRegular (μ : Model) (C : ℝ) (u v : ℝ → ℝ) :=
  ∀ c ∈ Ioo 0 C, AnalyticAt ℝ u c ∧ AnalyticAt ℝ v c ∧
    deriv u c = -deriv (gap μ (u c)) c / deriv (E (vary μ c)) (u c) ∧
    deriv v c = -deriv (gap μ (v c)) c / deriv (E (vary μ c)) (v c) ∧
    0 < deriv u c ∧ deriv v c < 0

theorem PeakBranches.regular (h : PeakBranches (vary μ) C t u v) :
    PeakRegular μ C u v := by
  intro c hc
  obtain ⟨hl,hr,el,er,dl,dr,_⟩ := (h.pair c hc).roots
  have hC : C ∈ Ioc (0:ℝ) C := ⟨hc.1.trans hc.2,le_rfl⟩
  have hu : u c < t := (h.increasing ⟨hc.1,hc.2.le⟩ hC hc.2).trans_eq h.inner
  have hv : t < v c := h.outer.symm.trans_lt (h.decreasing ⟨hc.1,hc.2.le⟩ hC hc.2)
  obtain ⟨f,hf,af,df,ef⟩ := peak_continue hl el dl.ne
  obtain ⟨g,hg,ag,dg,eg⟩ := peak_continue hr er dr.ne'
  have eu : f =ᶠ[𝓝 c] u := by
    filter_upwards [isOpen_Ioo.mem_nhds hc,ef,
      af.continuousAt.eventually (eventually_lt_nhds (hf.trans_lt hu))] with d hd he ht
    exact (h.identify hd he.1 he.2).1 ht
  have ev : g =ᶠ[𝓝 c] v := by
    filter_upwards [isOpen_Ioo.mem_nhds hc,eg,
      ag.continuousAt.eventually (eventually_gt_nhds (hv.trans_eq hg.symm))] with d hd he ht
    exact (h.identify hd he.1 he.2).2 ht
  refine ⟨af.congr eu,ag.congr ev,eu.deriv_eq.symm.trans df,ev.deriv_eq.symm.trans dg,?_⟩
  rw [← eu.deriv_eq,df,← ev.deriv_eq,dg]
  exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos (transverse hl)) dl,
    div_neg_of_neg_of_pos (neg_neg_of_pos (transverse hr)) dr⟩

def PeakEnd (μ : Model) (C t : ℝ) (u v : ℝ → ℝ) :=
  let k := coefficient (vary μ C) t
  0 < k ∧ ∃ T : ℝ → ℝ, AnalyticAt ℝ T 0 ∧ T 0 = t ∧ deriv T 0 = k ∧
    (∀ᶠ c in 𝓝[<] C, u c = T (-√(C-c)) ∧ v c = T (√(C-c))) ∧
    ((fun c => u c - (t - k * √(C-c))) =O[𝓝[<] C] (fun c => C-c)) ∧
    ((fun c => v c - (t + k * √(C-c))) =O[𝓝[<] C] (fun c => C-c))

theorem PeakBranches.expansion (h : PeakBranches (vary μ) C t u v)
    (hm : coeff μ) (hc : 0 < C) : PeakEnd μ C t u v := by
  obtain ⟨hk,T,ha,hz,hd,hr,hl',hr'⟩ :=
    MBranch.square_root (μ := vary μ C) hm hc h.fold
  have eq : ∀ᶠ c in 𝓝[<] C, u c = T (-√(C-c)) ∧ v c = T (√(C-c)) := by
    filter_upwards [hr,self_mem_nhdsWithin] with c hh (hd' : c < C)
    obtain ⟨hc',h₁,h₂,hl,hr,el,er,_⟩ := hh
    exact ⟨((h.identify ⟨hc',hd'⟩ hl el).1 h₁).symm,((h.identify ⟨hc',hd'⟩ hr er).2 h₂).symm⟩
  refine ⟨hk,T,ha,hz,hd,eq,?_,?_⟩
  · refine hl'.congr' ?_ EventuallyEq.rfl
    filter_upwards [eq] with c he
    simp only [he.1,vary]
  refine hr'.congr' ?_ EventuallyEq.rfl
  filter_upwards [eq] with c he
  simp only [he.2,vary]

/-- In the full positive-fold domain, with no return-map assumptions. -/
theorem peak_theorem (h : coeff μ) (hb : μ.b < WLead.Bstar μ μ.a) :
    ∃! C, Diagram (vary μ) C ∧ boundAt (HC μ) C ∧
      ∃ t u v, PeakBranches (vary μ) C t u v ∧ PeakRegular μ C u v ∧ PeakEnd μ C t u v := by
  obtain ⟨C,⟨d,hc⟩,_⟩ := (WLead.Bstar_spec h μ.a).active μ.b hb
  have hd : Diagram (vary μ) C := d
  obtain ⟨t,u,v,hp⟩ := peak_branches h hd.fold
  exact ⟨C,⟨hd,hc,t,u,v,hp,hp.regular,hp.expansion h hd.fold.1⟩,
    fun _ hg => hd.unique _ hg.1.fold⟩

end Rotor.DGlobal
end
