import WLeadEven
import WLeadQuadratic

/-! The analytic remainders below give the two quadratic error bounds
in the scaled damping and the linear remainder in the third chart. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace Rotor.WLead
open OddOrbit OddSharp

variable {P : Law} {G : ℝ → ℝ → ℝ} {b z : ℝ} {μ : Model}

theorem Center.quadratic (h : Center P G b z) (hp : Mirror P) (hb : 0 < b) :
    ∃ R Z : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ AnalyticAt ℝ Z 0 ∧ Z 0 = z ∧
      ∀ᶠ t in 𝓝 (0:ℝ), 0 < b + t^2*R t ∧ FoldPoint P t (b + t^2*R t) (Z t) := by
  obtain ⟨B,Z,track⟩ := h.branch
  have he := h.track_even hp track
  obtain ⟨hB,hZ,h₁,h₂,_,hf,_⟩ := track
  have hd := even_slope h₁ (he.mono fun _ hx => hx.1)
  obtain ⟨R,hR,hr⟩ := quadratic_expansion h₁ hd
  refine ⟨R,Z,hR,h₂,hZ,?_⟩
  filter_upwards [hr,hf,h₁.continuousAt.eventually (eventually_gt_nhds
    (hb.trans_eq hB.symm))] with t ht hs hu
  rw [hB] at ht
  rw [← ht]
  exact ⟨hu,hs⟩

theorem first_formula (hμ : μ.tail = [(3,1)]) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ A in 𝓝[>] (0:ℝ), DGlobal.Frontier (adjust μ (-A) 0 0)
        (A^2*(5/21 + μ.ε^2*A^6*R (μ.ε*A^3))) := by
  obtain ⟨R,_,ha,_,_,he⟩ := first_center.quadratic
    (fun _ _ => ⟨rfl,rfl⟩) (by norm_num)
  have ht : Tendsto (fun A => μ.ε*A^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun A : ℝ => μ.ε*A^3) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  refine ⟨R,ha,?_⟩
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with A hA hA'
  rw [show μ.ε^2*A^6 = (μ.ε*A^3)^2 by ring]
  exact boundary_one hμ hA' hA.1 hA.2

theorem second_formula (hμ : μ.tail = [(3,1)]) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), DGlobal.Diagram (OddRotate.vary (adjust μ 0 (-s) 0))
        ((√s)^3*(2/√35 + μ.ε^2*s^3*R (μ.ε*(√s)^3))) := by
  obtain ⟨R,_,ha,_,_,he⟩ := second_center.quadratic
    (fun _ _ => ⟨rfl,rfl⟩) (by positivity)
  have ht : Tendsto (fun s => μ.ε*(√s)^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => μ.ε*(√s)^3) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  refine ⟨R,ha,?_⟩
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with s h (hs : 0 < s)
  have hsq : μ.ε^2*s^3 = (μ.ε*(√s)^3)^2 := by
    rw [mul_pow,show ((√s)^3)^2 = ((√s)^2)^3 by ring,Real.sq_sqrt hs.le]
  rw [hsq]
  exact boundary_two hμ hs h.1 h.2

theorem third_formula (hμ : μ.tail = [(3,1)]) {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), DGlobal.Diagram (OddRotate.vary (adjust μ a (-s) 0))
        (s^2*(9/40 + s*R s)/a) := by
  obtain ⟨B,_,hB,_,hb,_,_,he,_⟩ := (third_center μ.ε a).branch
  obtain ⟨R,hR,_,hr⟩ := analytic_expansion hb
  have hp : 0 < B 0 := by rw [hB]; norm_num
  refine ⟨R,hR,?_⟩
  filter_upwards [nhdsWithin_le_nhds he,nhdsWithin_le_nhds hr,self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hb.continuousAt.eventually (eventually_gt_nhds hp))]
    with s hs hr hs' hp'
  rw [hB] at hr
  rw [← hr]
  exact boundary_three hμ hs' ha hp' hs
end Rotor.WLead
end
