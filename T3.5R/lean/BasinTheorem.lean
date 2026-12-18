import BasinBoundary
import BasinUpPlane
import BasinUpComponents
import BasinNesting

/-! Appendix D1. Classification on the entire physical phase plane
at every positive value of the linear coefficient. -/
open Set
noncomputable section
namespace Rotor.DGlobal
open OddOrbit OddRotate

def Rest (μ : Model) := noneAt μ ∧ ∀ x y, Forward μ x y → ToOrigin x y

def Partition (μ : Model) (p q : ℝ) :=
  AxisRule μ p q ∧ ∃ Γ F, PlaneDomain μ p Γ F ∧ Regions μ p q Γ F ∧
    PlaneComponents Γ F ∧ (p < q → ∃ Λ G, PlaneDomain μ q Λ G ∧
      PlaneComponents Λ G ∧ ∃ δ > 0, ∀ z, F z ≤ 0 → G z ≤ -δ)

def Evolution (μ : Model) := ∀ a b : ℝ,
  ∃ x y, x 0 = a ∧ y 0 = b ∧ Forward μ x y ∧ ∀ X Y, X 0 = a → Y 0 = b →
    Forward μ X Y → ∀ i ≥ 0, (x i,y i) = (X i,Y i)

structure PhaseDiagram (μ : Model) (C : ℝ) : Prop where
  criticalValue : Diagram (vary μ) C
  strict : boundAt (HC μ) C
  under : ∀ c ∈ Ioo 0 C, ∃ p q, p < q ∧ Partition (vary μ c) p q
  atFold : ∃ p, Partition (vary μ C) p p
  over : ∀ c > C, Rest (vary μ c)

structure PhaseFrontier (μ : Model) (B : ℝ) : Prop where
  parameters : Frontier μ B
  wellPosed : ∀ b c, Evolution (vary (row μ b) c)
  active : ∀ b < B, ∃! C, PhaseDiagram (row μ b) C
  inactive : ∀ b ≥ B, ∀ c > 0, Rest (vary (row μ b) c)

variable {μ : Model} {p q B C : ℝ}

theorem rest_of_empty (h : coeff μ) (hc : 0 < μ.c) (he : noneAt μ) : Rest μ :=
  ⟨he,fun _ _ => all_rest h hc he⟩

theorem partition_plane (h : coeff μ) (hc : 0 < μ.c) (r : AxisRule μ p q) :
    Partition μ p q := by
  obtain ⟨Γ,g,br⟩ := exists_barrier r.1
  have hd := br.domain h hc.le
  refine ⟨r,Γ,_,hd,partition_rule h hc hd r,br.components,?_⟩
  intro hpq
  obtain ⟨Λ,f,hr⟩ := exists_barrier r.2.1
  exact ⟨Λ,_,hr.domain h hc.le,hr.components,br.uniform_inside hr hpq⟩

theorem diagram_plane (h : coeff μ) (d : Diagram (vary μ) C) (hb : boundAt (HC μ) C) :
    PhaseDiagram μ C := by
  refine ⟨d,hb,?_,?_,?_⟩
  · intro c hc
    obtain ⟨p,q,hpq,r,_⟩ := two_rules (μ := vary μ c) h hc.1
      (h.cSweep.under d.fold hc.1 hc.2).2
    exact ⟨p,q,hpq,partition_plane h hc.1 r⟩
  · obtain ⟨t,ht⟩ := d.fold.2
    obtain ⟨p,r,_⟩ := fold_rule (μ := vary μ C) h d.fold.1 ht
    exact ⟨p,partition_plane h d.fold.1 r⟩
  exact fun c hc => rest_of_empty (μ := vary μ c) h (d.fold.1.trans hc) (d.above c hc)

theorem coeff.phase (h : coeff μ) : ∃! B, PhaseFrontier μ B := by
  obtain ⟨b,hb,hu⟩ := h.exists_frontier
  refine ⟨b,⟨hb,fun _ _ => existence_unique h,?_,?_⟩,fun _ hw => hu _ hw.parameters⟩
  · intro v hv
    obtain ⟨c,⟨hc,hs⟩,_⟩ := hb.active v hv
    exact ⟨c,diagram_plane (h.row v) hc hs,fun _ hx => hc.unique _ hx.criticalValue.fold⟩
  exact fun v hv c hc => rest_of_empty (μ := vary (DGlobal.row μ v) c) h hc
    (hb.inactive v hv c hc)

/-- The tail, the positive strength and the shape inequality are the
only inputs. In particular initial points need not belong to a section. -/
theorem physical_frontier {l : AnalyticFlow.Tail} {N : ℕ} {d ε : ℝ}
    (hN : 3 ≤ N) (hd : d ≠ 0) (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N)
    (hε : 0 < ε)
    (hs : ∀ z > 0, 0 ≤ deriv (deriv (deriv (transformed ((N,d)::l)))) z)
    (a : ℝ) :
    ∃! B, PhaseFrontier (fromCoefficients ((N,d)::l) ε a 0 0 hε hs) B :=
  coeff.phase ⟨N,d,l,rfl,hN,hd,hl⟩

end Rotor.DGlobal
end
