import DParameter
import SharpOddSemi

/-! Classification by the physical Poincaré return. Stability statements
include the iterates and the domain of every return used in the proof. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

def nested (μ : Model) := ∃ l r, l < r ∧ α μ l < α μ r ∧
  live μ l ∧ live μ r ∧ E μ l = 0 ∧ E μ r = 0 ∧
  1 < multiplier μ l ∧ multiplier μ r ∈ Ioo 0 1 ∧
  Repelling μ (α μ l) ∧ Attracting μ (α μ r)

def transition (m : ℝ → Model) (p : ℝ) := ∃ t, critical (m p) t ∧
  0 < deriv (fun q => E (m q) t) p ∧ 0 < deriv (deriv (E (m p))) t ∧
  multiplier (m p) t = 1 ∧ SemiStable (m p) (α (m p) t)

structure Diagram (m : ℝ → Model) (C : ℝ) : Prop where
  fold : Fold m C
  unique : ∀ p, Fold m p → p = C
  peak : ∃! t, critical (m C) t
  below : ∀ p ∈ Ioo 0 C, twins (m p) ∧ nested (m p)
  atCritical : double (m C) ∧ transition m C
  above : ∀ p > C, noneAt (m p)

variable {m : ℝ → Model} {μ : Model} {C : ℝ}
theorem pair.stability (h : pair μ) : nested μ := by
  obtain ⟨l,r,hlr,hl,hr,he,hf,hd,hg⟩ := h
  exact ⟨l,r,hlr,α_strict μ hl hr hlr,hl,hr,he,hf,(hl.multiplier he).2.1.mp hd,
    (hr.multiplier hf).1.mp hg,hl.repelling he hd,hr.attracting hf hg⟩

theorem Sweep.diagram (g : Sweep m) (h : Fold m C) : Diagram m C := by
  obtain ⟨h₁,h₂⟩ := g.at_fold h
  refine ⟨h,fun _ => g.unique h,h₂,?_,⟨h₁,?_⟩,fun _ => g.above h⟩
  · intro p hp
    obtain ⟨hn,hst⟩ := g.under h hp.1 hp.2
    exact ⟨hn,hst.stability⟩
  obtain ⟨t,ht⟩ := h.2
  obtain ⟨hp,he,hd⟩ := ht
  have H := g.admissible C
  have Hc := g.regime C h.1.le
  exact ⟨t,⟨hp,he,hd⟩,g.slope _ _ hp,OddRotate.direction H Hc hp he hd,
    (hp.multiplier he).2.2.mp hd,hp.semistable H Hc he hd⟩

end Rotor.DGlobal
end
