import DTheorem
import DoubleChart

/-! Joint real analyticity of the two actual thresholds and the associated
critical peak heights, with the damping strength as a free parameter. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.FoldChart
open OddOrbit OddRotate DGlobal

theorem branch {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {p₀ : P} {c t : ℝ} {m : P → ℝ → Model} {l : AnalyticFlow.Tail}
    (hg₀ : ∀ p, Sweep (m p)) (ht : ∀ p u, (m p u).tail = l)
    (hk₀ : ContDiffAt ℝ ω (fun z : P × ℝ => knobs (m z.1 z.2)) (p₀,c))
    (hc : 0 < c) (hs : critical (m p₀ c) t) :
    ∃ C T : P → ℝ, C p₀ = c ∧ T p₀ = t ∧
      ContDiffAt ℝ ω C p₀ ∧ ContDiffAt ℝ ω T p₀ ∧
      ∀ᶠ p in 𝓝 p₀, Diagram (m p) (C p) ∧ critical (m p (C p)) (T p) := by
  let G := fun z : (P × ℝ) × ℝ => E (m z.1.1 z.1.2) z.2
  let k := fun z : (P × ℝ) × ℝ => (knobs (m z.1.1 z.1.2),z.2)
  have hk : ContDiffAt ℝ ω k ((p₀,c),t) :=
    (ContDiffAt.comp (f := Prod.fst) ((p₀,c),t) hk₀ contDiffAt_fst).prodMk contDiffAt_snd
  have hdom : k ((p₀,c),t) ∈ AnalyticFlow.domain l := by
    rw [← ht p₀ c]
    exact hs.1
  have hf : ContDiffAt ℝ ω G ((p₀,c),t) := by
    have eq : G = AnalyticFlow.energy l ∘ k := by
      funext z
      rw [← ht z.1.1 z.1.2]
      rfl
    rw [eq]
    exact (AnalyticFlow.energy_analytic _ _ hdom).contDiffAt.comp _ hk
  have hl : ∀ᶠ z : (P × ℝ) × ℝ in 𝓝 ((p₀,c),t), live (m z.1.1 z.1.2) z.2 := by
    filter_upwards [hk.continuousAt.eventually ((AnalyticFlow.domain_open _).mem_nhds hdom)]
      with z hz
    rw [← ht z.1.1 z.1.2] at hz
    exact hz
  have hz : G ((p₀,c),t) = 0 := hs.2.1
  have hd : DoubleChart.slope G ((p₀,c),t) = 0 := hs.2.2
  have h₂ : deriv (fun s => DoubleChart.slope G ((p₀,c),s)) t ≠ 0 :=
    (direction ((hg₀ p₀).admissible c) ((hg₀ p₀).regime c hc.le) hs.1 hs.2.1 hs.2.2).ne'
  have h₃ : deriv (fun s => G ((p₀,s),t)) c ≠ 0 :=
    ((hg₀ p₀).slope _ _ hs.1).ne'
  obtain ⟨T,he,hT,hT'⟩ := DoubleChart.solve (DoubleChart.slope_smooth hf) hd h₂
  let g := fun z : P × ℝ => G (z,T z)
  have hj : ContDiffAt ℝ ω (fun z => (z,T z)) (p₀,c) := contDiffAt_id.prodMk hT
  have hg : ContDiffAt ℝ ω g (p₀,c) :=
    ContDiffAt.comp (g := G) _ (by rw [he];exact hf) hj
  have h₄ : deriv (fun v => g (p₀,v)) c = deriv (fun v => G ((p₀,v),t)) c :=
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
  have hc' : critical (m p (C p)) (T (p,C p)) := ⟨hl',hz'.mpr rfl,hd'.mpr rfl⟩
  exact ⟨(hg₀ p).diagram ⟨hp,_,hc'⟩,hc'⟩

variable {μ : Model}

def strength (μ : Model) (e : ℝ) := if 0 < e then e else μ.ε

def family (μ : Model) (e a b : ℝ) : Model :=
  ⟨μ.tail,strength μ e,a,b,0,by
      unfold strength
      split
      · assumption
      · exact μ.positive,μ.shape⟩

theorem regular (μ : Model) : ContDiffAt ℝ ω (strength μ) μ.ε := by
  apply (contDiffAt_id (𝕜 := ℝ) (x := μ.ε)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds μ.positive] with e he
  exact ite_eq_left he

abbrev Trip := ℝ × ℝ × ℝ

def sheet (μ : Model) (p : Trip) := vary (family μ p.1 p.2.1 p.2.2)
def boundary (μ : Model) (p : ℝ × ℝ) := base (family μ p.1 p.2 0)

theorem positive (h : coeff μ) {c : ℝ} (hc : Fold (vary μ) c) :
    let x : Trip := (μ.ε,μ.a,μ.b)
    ∃ C T : Trip → ℝ, C x = c ∧ ContDiffAt ℝ ω C x ∧ ContDiffAt ℝ ω T x ∧
      ∀ᶠ p in 𝓝 x, 0 < p.1 ∧ Diagram (sheet μ p) (C p) ∧
        critical (sheet μ p (C p)) (T p) := by
  let x : Trip := (μ.ε,μ.a,μ.b)
  have he : strength μ μ.ε = μ.ε := by simp [strength,μ.positive]
  have e : sheet μ x = vary μ := by
    funext d
    simp only [sheet,x,family,vary,he]
  have hk : ContDiffAt ℝ ω (fun z : Trip × ℝ => knobs (sheet μ z.1 z.2)) (x,c) := by
    have hi : ContDiffAt ℝ ω (fun z : Trip × ℝ => strength μ z.1.1) (x,c) :=
      ContDiffAt.comp (f := fun z : Trip × ℝ => z.1.1) (x,c) (regular μ) (by fun_prop)
    exact hi.prodMk (by fun_prop : ContDiffAt ℝ ω
      (fun z : Trip × ℝ => (z.1.2.1,z.1.2.2,z.2)) (x,c))
  obtain ⟨t,ht⟩ := hc.2
  have hs : critical (sheet μ x c) t := by rw [e]; exact ht
  obtain ⟨C,T,hc',_,hC,hT,hf⟩ := branch (m := sheet μ)
    (fun p => (show coeff (family μ p.1 p.2.1 p.2.2) from h).cSweep)
    (l := μ.tail) (fun _ _ => rfl) hk hc.1 hs
  refine ⟨C,T,hc',hC,hT,?_⟩
  have hp : Tendsto Prod.fst (𝓝 x) (𝓝 μ.ε) := continuousAt_fst
  filter_upwards [hp.eventually (lt_mem_nhds μ.positive),hf] with p hp' hr
  exact ⟨hp',hr⟩

theorem negative (h : coeff μ) (ha : μ.a < 0) {b : ℝ} (hb : Frontier μ b) :
    let x := (μ.ε,μ.a)
    ∃ B T : ℝ × ℝ → ℝ, B x = b ∧ ContDiffAt ℝ ω B x ∧ ContDiffAt ℝ ω T x ∧
      ∀ᶠ p in 𝓝 x, 0 < p.1 ∧ p.2 < 0 ∧ Frontier (family μ p.1 p.2 0) (B p) ∧
        critical (boundary μ p (B p)) (T p) := by
  let x := (μ.ε,μ.a)
  have he : strength μ μ.ε = μ.ε := by simp [strength,μ.positive]
  have e : boundary μ x = base μ := by
    funext d
    simp only [boundary,x,family,base,row,DBeam.varyB,vary,he]
  have hk : ContDiffAt ℝ ω (fun z : (ℝ × ℝ) × ℝ => knobs (boundary μ z.1 z.2)) (x,b) := by
    have hi : ContDiffAt ℝ ω (fun z : (ℝ × ℝ) × ℝ => strength μ z.1.1) (x,b) :=
      ContDiffAt.comp (f := fun z : (ℝ × ℝ) × ℝ => z.1.1) (x,b) (regular μ) (by fun_prop)
    exact hi.prodMk (by fun_prop : ContDiffAt ℝ ω
      (fun z : (ℝ × ℝ) × ℝ => (z.1.2,z.2,(0:ℝ))) (x,b))
  obtain ⟨hp,_,hd⟩ := hb.negative ha
  obtain ⟨t,ht⟩ := hd.fold.2
  have hs : critical (boundary μ x b) t := by rw [e]; exact ht
  obtain ⟨B,T,hb',_,hB,hT,hf⟩ := branch (m := boundary μ)
    (fun p => (show coeff (family μ p.1 p.2 0) from h).bSweep)
    (l := μ.tail) (fun _ _ => rfl) hk hp hs
  refine ⟨B,T,hb',hB,hT,?_⟩
  have hi : Tendsto Prod.fst (𝓝 x) (𝓝 μ.ε) := continuousAt_fst
  have hj : Tendsto Prod.snd (𝓝 x) (𝓝 μ.a) := continuousAt_snd
  filter_upwards [hi.eventually (lt_mem_nhds μ.positive),hj.eventually (gt_mem_nhds ha),hf]
    with p hpos hneg hr
  have hg : coeff (family μ p.1 p.2 0) := h
  obtain ⟨b',hfront,_⟩ := hg.exists_frontier
  have eq : B p = b' := (hfront.negative hneg).2.2.unique _ hr.1.fold
  exact ⟨hpos,hneg,eq.symm ▸ hfront,hr.2⟩

end Rotor.FoldChart
end

#print axioms Rotor.FoldChart.branch
#print axioms Rotor.FoldChart.regular
#print axioms Rotor.FoldChart.positive
#print axioms Rotor.FoldChart.negative
