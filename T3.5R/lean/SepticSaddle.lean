import JointSaddle
import WLeadPatch

/-! Theorem 7, stated for the actual positive-fold parameter.
The auxiliary second input is ignored by the physical function. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Joint
open OddOrbit OddRotate DGlobal

def threshold (μ : Model) (v : Arg) : ℝ :=
  if h : 0 < v.1 then Classical.epsilon (Fold (vary (model μ v h))) else 0

theorem PhysicalGraph.canonical {μ : Model} {C : Arg → ℝ} (h : PhysicalGraph μ C) :
    PhysicalGraph μ (threshold μ) ∧ det (threshold μ) (atModel μ) = det C (atModel μ) := by
  let x := atModel μ
  have hp : 0 < x.1 := μ.positive
  have he : C =ᶠ[𝓝 x] threshold μ := by
    filter_upwards [h.diagram,continuousAt_fst.eventually (eventually_gt_nhds hp)]
      with v hd hv
    rw [threshold,dite_eq_left hv]
    exact ((hd hv).unique _ (Classical.epsilon_spec ⟨_,(hd hv).fold⟩)).symm
  have hh : fderiv ℝ (fderiv ℝ C) x = fderiv ℝ (fderiv ℝ (threshold μ)) x :=
    (he.fderiv (𝕜 := ℝ)).fderiv_eq
  have hs : strength C x = strength (threshold μ) x := by
    have hd : (fun t => C (t,x.2)) =ᶠ[𝓝 x.1] fun t => threshold μ (t,x.2) :=
      (show ContinuousAt (fun t => (t,x.2)) x.1 by fun_prop).eventually he
    exact hd.deriv_eq
  refine ⟨⟨h.analytic.congr he,?_,?_⟩,?_⟩
  · filter_upwards [h.diagram,he] with v hv hv' using hv' ▸ hv
  · change Signs (threshold μ) x
    have ht : Signs C x := h.signs
    unfold Signs det cross second at ht ⊢
    rwa [hh,hs] at ht
  · change det (threshold μ) x = det C x
    unfold det cross second
    rw [hh]

/-- The coefficient δ is independent of ε and of the active shape.
The final inequality is an absolute, uniform fourth-order error bound. -/
theorem theorem_seven :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ μ : Model, μ.tail = [(3,1)] →
      (∃ c, Fold (vary μ) c) → μ.ε * M μ.a μ.b ^ 3 < δ →
      PhysicalGraph μ (threshold μ) ∧ ∃ α p η : ℝ, Scale μ α p η ∧
        |det (threshold μ) (atModel μ) - p^2*(η^2*leadDet p)| ≤ p^2*(K*η^4) := by
  obtain ⟨δ,K,hδ,hK,h⟩ := weak_saddle
  refine ⟨δ,K,hδ,hK,?_⟩
  intro μ hμ hf he
  obtain ⟨C,α,p,η,g,hp,hb⟩ := h μ hμ hf he
  exact ⟨g.canonical.1,α,p,η,hp,by rw [g.canonical.2]; exact hb⟩

theorem Signs.near {B : Arg → ℝ} {x : Arg} (h : Signs B x) (hb : AnalyticAt ℝ B x) :
    ∀ᶠ y in 𝓝 x, Signs B y := by
  have hu := second_cont hb 1 0
  have hv := second_cont hb 0 1
  have hw : ContinuousAt (cross B) x :=
    (((second_cont hb 1 1).sub hu).sub hv).div_const 2
  have hd : ContinuousAt (det B) x := (hu.mul hv).sub (hw.pow 2)
  have hg : ContinuousAt (strength B) x := by
    let e : Arg := (1,0)
    have hc := ((hb.contDiffAt (n := 1)).fderiv_right (m := 0) le_rfl).continuousAt
    apply (hc.clm_apply (continuousAt_const (y := e))).congr_of_eventuallyEq
    filter_upwards [hb.eventually_analyticAt] with y hy
    have d : HasDerivAt (fun t => B (t,y.2)) (fderiv ℝ B y e) y.1 :=
      hy.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq y.1
        ((hasDerivAt_id' y.1).prodMk (hasDerivAt_const _ y.2)) rfl
    exact d.deriv
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  exact (hu.eventually (eventually_gt_nhds h₁)).and ((hw.eventually
    (eventually_gt_nhds h₂)).and ((hv.eventually (eventually_gt_nhds h₃)).and
      ((hd.eventually (eventually_lt_nhds h₄)).and (hg.eventually (eventually_lt_nhds h₅)))))

theorem open_saddle (μ : Model) (hμ : μ.tail = [(3,1)])
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (0,0)) :
    ∃ V : Set (ℝ × ℝ), V.Nonempty ∧ IsOpen V ∧ V ⊆ U ∧
      ∀ y ∈ V, let v : Arg := (μ.ε,0,y)
               Diagram (vary (OddSharp.adjust μ y.1 y.2 0)) (threshold μ v) ∧
               Signs (threshold μ) v := by
  obtain ⟨δ,_,hd,_,hs⟩ := theorem_seven
  obtain ⟨a,b,hu,_,_,he,hf⟩ := patch_exists μ hμ hd (interior_mem_nhds.mpr hU)
  let ν := OddSharp.adjust μ a b 0
  have g := (hs ν hμ hf he).1
  let f := fun y : ℝ × ℝ => ((μ.ε,0,y) : Arg)
  have ht : Tendsto f (𝓝 (a,b)) (𝓝 (atModel ν)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hU' : ∀ᶠ y in 𝓝 (a,b), y ∈ U := mem_interior_iff_mem_nhds.mp hu
  have hV' := hU'.and (ht.eventually (g.diagram.and (g.signs.near g.analytic)))
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hV'
  refine ⟨V,⟨_,hv⟩,ho,fun _ hy => (hV hy).1,?_⟩
  intro y hy
  have hh := (hV hy).2
  exact ⟨hh.1 μ.positive,hh.2⟩

end Rotor.Joint
end
