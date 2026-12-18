import MBranchSeries
import DTheorem

/-! A signed square-root parameter simultaneously resolves both branches.
We identify these branches with all real cycles near any positive fold. -/
open Filter Real Set
open scoped Topology
noncomputable section
namespace Rotor.MBranch
open OddOrbit OddRotate DGlobal

variable {μ : Model} {t l r : ℝ}

def coefficient (μ : Model) (t : ℝ) : ℝ :=
  √(2 * deriv (gap μ t) μ.c / deriv (deriv (E μ)) t)

theorem curvature {a b c : ℝ} (ha : 0 < a) (hb : b < 0) (he : c = -a*b) :
    1 / √(-b/2) = √(2*a/c) := by
  have hp : 0 < -b/2 := by linarith
  have ht : 0 < 1 / √(-b/2) := by positivity
  refine (Real.sqrt_sq ht.le).symm.trans (congrArg Real.sqrt ?_)
  rw [div_pow,Real.sq_sqrt hp.le,he]
  field_simp

theorem chart (h : coeff μ) (hc : 0 < μ.c) (hp : critical μ t) :
    ∃ T : ℝ → ℝ, AnalyticAt ℝ T 0 ∧ T 0 = t ∧ deriv T 0 = coefficient μ t ∧
      0 < deriv T 0 ∧ ∀ᶠ u in 𝓝 0,
        live (vary μ (μ.c-u^2)) (T u) ∧ E (vary μ (μ.c-u^2)) (T u) = 0 ∧
        (u < 0 → T u < t) ∧ (0 < u → t < T u) := by
  obtain ⟨C,ha,hb,hd,hn,he,hg⟩ := max_graph h.adm hc.le hp.1 hp.2.1 hp.2.2
  obtain ⟨ψ,hψ,hz,hs,hw⟩ := morse ha hd hn
  have hs' : 0 < deriv ψ t := by rw [hs]; exact Real.sqrt_pos.2 (by linarith)
  obtain ⟨T,hT,h0,h1,hi⟩ := inverse hψ hz hs'
  have ht : 0 < deriv T 0 := h1.symm ▸ one_div_pos.mpr hs'
  have hj : 0 < deriv (fun u => T u - t) 0 := by
    rw [(hT.differentiableAt.hasDerivAt.sub_const t).deriv]
    exact ht
  have hsg := eventually_nhdsWithin_sign_eq_of_deriv_pos hj (by simp [h0])
  have hm : Tendsto (fun u => (μ.c-u^2,T u)) (𝓝 0) (𝓝 (μ.c,t)) := by
    have H : ContinuousAt (fun u => (μ.c-u^2,T u)) 0 :=
      (show ContinuousAt (fun u : ℝ => μ.c-u^2) 0 by fun_prop).prodMk hT.continuousAt
    simpa [h0] using H.tendsto
  have hk : Tendsto T (𝓝 0) (𝓝 t) := h0 ▸ hT.continuousAt.tendsto
  refine ⟨T,hT,h0,?_,ht,?_⟩
  · rw [h1,hs]
    exact curvature (transverse hp.1) hn he
  filter_upwards [hi,hm.eventually hg,hk.eventually hw,hsg] with u hu heq hx ho
  refine ⟨heq.1,heq.2.mpr ?_,?_,?_⟩
  · rw [hx,hu,hb]
  · intro hlu
    apply sub_neg.mp
    rw [← sign_eq_neg_one_iff,ho,sign_eq_neg_one_iff]
    exact sub_neg.mpr hlu
  intro hru
  apply sub_pos.mp
  rw [← sign_eq_one_iff,ho,sign_eq_one_iff]
  exact sub_pos.mpr hru

def FullPair (μ : Model) (l r : ℝ) : Prop :=
  live μ l ∧ live μ r ∧ E μ l = 0 ∧ E μ r = 0 ∧
    deriv (E μ) l < 0 ∧ 0 < deriv (E μ) r ∧
    (∀ s, live μ s → E μ s = 0 → s = l ∨ s = r) ∧ twins μ

theorem fullPair (h : Admissible μ) (hc : 0 ≤ μ.c) (hp : pair μ)
    (hlr : l < r) (hl : live μ l) (hr : live μ r)
    (hz : E μ l = 0) (hw : E μ r = 0) : FullPair μ l r := by
  have hi := (distinct_cycles μ).trans (bound_two h hc)
  rw [orbit_card] at hi
  have hx := pair_exhausts hi (hl.return_zero_of_energy hz)
    (hr.return_zero_of_energy hw) (α_strict μ hl hr hlr).ne
  have only (s : ℝ) (hs : live μ s) (he : E μ s = 0) : s = l ∨ s = r := by
    have e := hs.return_zero_of_energy he
    rw [hx] at e
    rcases e with e|e
    · exact Or.inl ((α_strict μ).injOn hs hl e)
    · exact Or.inr ((α_strict μ).injOn hs hr e)
  obtain ⟨a,b,hab,ha,hb,ea,eb,da,db⟩ := hp
  refine ⟨hl,hr,hz,hw,?_,?_,only,two_cycles h hc hl hr hlr hz hw⟩
  · have : a = l := by
      rcases only a ha ea with ha'|ha'
      · exact ha'
      rcases only b hb eb with hb'|hb' <;> linarith
    exact this ▸ da
  have : b = r := by
    rcases only b hb eb with hb'|hb'
    · rcases only a ha ea with ha'|ha' <;> linarith
    exact hb'
  exact this ▸ db

end Rotor.MBranch
end
