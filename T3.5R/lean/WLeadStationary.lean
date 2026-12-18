import WLeadJoint

/-! Transport of the joint graph back to the energy of the original
half-orbits, with the domain of the two axis crossings included. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Joint
open WLead

variable {B Z : Arg → ℝ} {A : Coeff → ℝ} {R : Arg → ℝ}
variable {x : Coeff} {b z : ℝ}

theorem Germ.stationary (h : Germ x b z B Z A R) (hz : 0 < z) :
    ∀ᶠ q in 𝓝 ((0,x) : Arg), Stationary q.2.1 q.1 q.2.2.1 q.2.2.2 (B q) (Z q) := by
  let r : Arg := (0,x)
  let γ := fun q : Arg => (((q,B q),Z q) : Point)
  have ht : Tendsto γ (𝓝 r) (𝓝 (((r,b),z) : Point)) := by
    rw [← h.base,← h.peak]
    exact ((continuousAt_id.prodMk h.smooth.continuousAt).prodMk
      h.height.continuousAt).tendsto
  have hc : Continuous (chart ∘ insert) := by unfold chart insert Function.comp; fun_prop
  have hd : ∀ᶠ u in 𝓝 (((r,b),z) : Point), chart (insert u) ∈ VarFlow.domain septic :=
    hc.continuousAt.eventually ((VarFlow.domain_open _).mem_nhds
      (domain_zero _ _ _ _ _ hz))
  have ha : ContDiffAt ℝ ω system ((r,b),z) :=
    (normal_smooth x.1 x.2.1 x.2.2 b hz).comp (f := insert) ((r,b),z)
      (by unfold insert; fun_prop)
  filter_upwards [h.solution, ht.eventually hd, ht.eventually ha.analyticAt.eventually_analyticAt,
    h.height.continuousAt.eventually (eventually_gt_nhds (hz.trans_eq h.peak.symm))]
    with q hq hdom hreg hp
  have hs : DifferentiableAt ℝ (fun t => system ((q,B q),t)) (Z q) :=
    hreg.differentiableAt.comp (f := fun t => ((q,B q),t)) _ (by fun_prop)
  exact normal_stationary hp hdom hs hq.1 hq.2

theorem AtFold.averaged {w a b c z : ℝ} (h : AtFold (0,w,a,b) c z) (hz : 0 < z) :
    cubic w a b c z = 0 ∧ (3/4*b + (5/4)*a*z + (105/64)*w*z^2) = 0 := by
  have he : (fun t => system (((0,w,a,b),c),t)) =ᶠ[𝓝 z] cubic w a b c :=
    (eventually_gt_nhds hz).mono fun _ ht => normal_zero _ _ _ _ ht
  have hs := he.deriv_eq.symm.trans h.2
  rw [cubic_d] at hs
  exact ⟨he.eq_of_nhds.symm.trans h.1,hs⟩

end Rotor.Joint
end
