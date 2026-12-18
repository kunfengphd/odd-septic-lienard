import BasinLimit
import BasinUpRay

/-! Global trichotomy for trajectories with arbitrary planar initial
data. At a crossing, comparison is made with the absolute ordinate,
so either orientation of the physical section is covered. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {x y : ℝ → ℝ} {p q t : ℝ}

def Forward (μ : Model) (x y : ℝ → ℝ) := ∀ i ≥ 0, SolvesAt μ x y i

def AxisRule (μ : Model) (p q : ℝ) :=
  p ∈ returnZeros μ ∧ q ∈ returnZeros μ ∧
  (∀ u ∈ Ioo 0 p, Fades μ u) ∧ (∀ u > p, Keeps μ u q)

def Destinations (μ : Model) (p q : ℝ) :=
  ∀ x y, Forward μ x y →
    (ToOrigin x y ∨ ToCycle μ p x y ∨ ToCycle μ q x y) ∧
    ∀ s ≥ 0, x s = 0 →
      (|y s| < p → ToOrigin x y) ∧
      (|y s| = p → ToCycle μ p x y) ∧
      (p < |y s| → ToCycle μ q x y)

theorem all_rest (h : coeff μ) (hc : 0 < μ.c) (he : noneAt μ)
    (ode : Forward μ x y) : ToOrigin x y := by
  rcases first_axis h hc.le ode with e|⟨s,hs,hx,hy,_⟩
  · exact e
  exact from_hit_zero h hc ode hs hx hy (empty_basin h hc he _ hy)

theorem zero_from_rest (ode : Forward μ x y) (hs : 0 ≤ t) (hx : x t = 0) (hy : y t = 0) :
    ToOrigin x y := by
  have hh := equilibrium (x := fun i => x (i+t)) (y := fun i => y (i+t))
    (fun _ hi => (ode _ (add_nonneg hi hs)).shift) (by simpa using hx) (by simpa using hy)
  have hz : ∀ᶠ s in atTop, x s = 0 ∧ y s = 0 := by
    filter_upwards [eventually_ge_atTop t] with s ht
    simpa only [sub_add_cancel] using hh (s-t) (sub_nonneg.mpr ht)
  exact ⟨tendsto_const_nhds.congr' (hz.mono fun _ hi => hi.1.symm),
    tendsto_const_nhds.congr' (hz.mono fun _ hi => hi.2.symm)⟩

theorem AxisRule.destinations (r : AxisRule μ p q) (h : coeff μ) (hc : 0 < μ.c) :
    Destinations μ p q := by
  intro x y ode
  have point (s : ℝ) (hs : 0 ≤ s) (hx : x s = 0) :
      (|y s| < p → ToOrigin x y) ∧
      (|y s| = p → ToCycle μ p x y) ∧
      (p < |y s| → ToCycle μ q x y) := by
    refine ⟨?_,fun he => from_hit_cycle h ode hs hx
      (by rw [he]; exact self_keeps r.1) r.1,fun he =>
      from_hit_cycle h ode hs hx (r.2.2.2 _ he) r.2.1⟩
    intro ht
    rcases (abs_nonneg (y s)).eq_or_lt with he|he
    · exact zero_from_rest ode hs hx (abs_eq_zero.mp he.symm)
    exact from_hit_zero h hc ode hs hx he (r.2.2.1 _ ⟨he,ht⟩)
  refine ⟨?_,point⟩
  rcases first_axis h hc.le ode with e|⟨s,hs,hx,_,_⟩
  · exact Or.inl e
  have hv := point s hs hx
  exact (lt_trichotomy |y s| p).imp hv.1 (Or.imp hv.2.1 hv.2.2)

theorem two_rules (h : coeff μ) (hc : 0 < μ.c) (hp : pair μ) :
    ∃ p q, p < q ∧ AxisRule μ p q ∧ Destinations μ p q := by
  obtain ⟨l,r,hlr,hl,hr,hs⟩ := pair_signs h hc hp
  obtain ⟨p,q,hpq,h₁,h₂,h₃,h₄⟩ := two_basins h hc hl hr hlr hs
  have H : AxisRule μ p q := ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨p,q,hpq,H,H.destinations h hc⟩

theorem fold_rule (h : coeff μ) (hc : 0 < μ.c) (ht : critical μ t) :
    ∃ p, AxisRule μ p p ∧ Destinations μ p p := by
  obtain ⟨p,hp,hi,ho⟩ := double_basin h hc ht
  have H : AxisRule μ p p := ⟨hp,hp,hi,ho⟩
  exact ⟨p,H,H.destinations h hc⟩

theorem existence_unique (h : coeff μ) (a b : ℝ) :
    ∃ x y, x 0 = a ∧ y 0 = b ∧ Forward μ x y ∧ ∀ X Y, X 0 = a → Y 0 = b →
      Forward μ X Y → ∀ i ≥ 0, (x i,y i) = (X i,Y i) := by
  obtain ⟨x,y,hx,hy,hf⟩ := odd_forward h a b
  exact ⟨x,y,hx,hy,hf,fun X Y hX hY hF i hi =>
    odd_unique (t := i) (fun j hj => hf j hj.1) (fun j hj => hF j hj.1)
      (hx.trans hX.symm) (hy.trans hY.symm) (right_mem_Icc.mpr hi)⟩

end Rotor.DGlobal
end
