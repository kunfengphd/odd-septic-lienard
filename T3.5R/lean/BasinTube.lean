import BasinUpGlobal
import BasinHalf

/-! Uniform finite-time dependence at a closed orbit. A neighbouring
flight ends before the second test point, since the two test values of
x still have opposite signs. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {Γ : Set (ℝ × ℝ)} {x y : ℝ → ℝ} {t q a b ε : ℝ}

def launchData (μ : Model) (z : ℝ × ℝ) : AnalyticFlow.Params :=
  (z.1,knobs μ,0,z.2)
def shot (μ : Model) (z : ℝ × ℝ) : ℝ × ℝ :=
  (AnalyticFlow.state μ.tail (launchData μ z)).2

theorem launch_segment (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hx : x 0 = 0) (hy : y 0 = q) (ht : 0 ≤ t) :
    AnalyticFlow.Segment μ.tail t (knobs μ,0,q) (fun j => (knobs μ,x j,y j)) := by
  refine ⟨Prod.ext rfl (Prod.ext hx hy),?_⟩
  rw [uIcc_of_le ht]
  exact fun j hj => (hasDerivAt_const j (knobs μ)).prodMk (ode j hj.1).vector

theorem shot_eq (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hx : x 0 = 0) (hy : y 0 = q) (ht : 0 ≤ t) : shot μ (t,q) = (x t,y t) :=
  congrArg Prod.snd (launch_segment ode hx hy ht).eval

theorem shot_cont (h : coeff μ) {z : ℝ × ℝ} (hz : 0 ≤ z.1) : ContinuousAt (shot μ) z := by
  obtain ⟨X,Y,hx,hy,ode⟩ := odd_forward h 0 z.2
  have ha : AnalyticFlow.available μ.tail (launchData μ z) := ⟨_,launch_segment ode hx hy hz⟩
  have hc : Continuous (launchData μ) := by unfold launchData; fun_prop
  exact ((AnalyticFlow.state_analytic ha).continuousAt.comp hc.continuousAt).snd

theorem uniform_launch (h : coeff μ) (b q : ℝ) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 q, ∀ i ∈ Icc 0 b, dist (shot μ (i,u)) (shot μ (i,q)) < ε := by
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := b)).prod
    (isCompact_Icc (a := q-1) (b := q+1))
  have hu := hk.uniformContinuousOn_of_continuous
    (show ContinuousOn (shot μ) _ from fun z hz => (shot_cont h hz.1.1).continuousWithinAt)
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [Icc_mem_nhds (show q-1 < q by linarith) (show q < q+1 by linarith),
    Metric.ball_mem_nhds q hd] with u hq hu
  intro i hi
  apply hδ (i,u) ⟨hi,hq⟩ (i,q) ⟨hi,⟨by linarith,by linarith⟩⟩
  rw [Prod.dist_eq]
  exact max_lt (by simpa using hd) hu

theorem flight_close (h : coeff μ) (he : 0 < ε) (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hx : x 0 = 0) (hy : y 0 = q) (hg : ∀ i ≥ 0, (x i,y i) ∈ Γ)
    (ha : 0 < a) (hab : a < b) (hs : x a * x b < 0) :
    ∀ᶠ u in 𝓝 q, ∀ t ≥ 0, (∀ i ∈ Ioo 0 t, (shot μ (i,u)).1 ≠ 0) →
      ∃ z ∈ Γ, dist (shot μ (t,u)) z < ε := by
  have hb := ha.trans hab
  have hc (i : ℝ) (hi : 0 < i) : ContinuousAt (fun u => (shot μ (i,u)).1) q :=
    ((shot_cont (z := (i,q)) h hi.le).comp
      (show ContinuousAt (fun u => (i,u)) q from continuousAt_const.prodMk continuousAt_id)).fst
  have hh : (shot μ (a,q)).1 * (shot μ (b,q)).1 < 0 := by
    rw [shot_eq ode hx hy ha.le,shot_eq ode hx hy hb.le]
    exact hs
  filter_upwards [uniform_launch h b q he,((hc a ha).mul (hc b hb)).eventually
    (gt_mem_nhds hh)] with u hu hs'
  intro t ht hi
  have htb : t ≤ b := by
    by_contra! ht'
    have H : ContinuousOn (fun i => (shot μ (i,u)).1) (Icc a b) := by
      intro i hmem
      exact ((shot_cont (z := (i,u)) h (ha.le.trans hmem.1)).comp (f := fun i => (i,u))
        (show ContinuousAt (fun i => (i,u)) i from continuousAt_id.prodMk continuousAt_const)).fst.continuousWithinAt
    have he' : ∃ i ∈ Icc a b, (shot μ (i,u)).1 = 0 := by
      rcases mul_neg_iff.mp hs' with e|e
      · exact intermediate_value_Icc' hab.le H ⟨e.2.le,e.1.le⟩
      · exact intermediate_value_Icc hab.le H ⟨e.1.le,e.2.le⟩
    obtain ⟨i,hj,hz⟩ := he'
    exact hi i ⟨ha.trans_le hj.1,hj.2.trans_lt ht'⟩ hz
  exact ⟨shot μ (t,q),by rw [shot_eq ode hx hy ht]; exact hg t ht,hu t ⟨ht,htb⟩⟩

end Rotor.DGlobal
end
