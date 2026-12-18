import TurnBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Convexity follows directly from the reciprocal-distance equation
at fixed peak and fixed coefficients. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

theorem reciprocal {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a+b = 1) :
    0 < a*x+b*y ∧ 1/(a*x+b*y) ≤ a*(1/x)+b*(1/y) := by
  have hp : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with h|h
    · rw [← h] at hab ⊢
      have : b = 1 := by linarith
      rw [this]
      simpa using hy
    positivity
  refine ⟨hp,?_⟩
  have hi : (a*(1/x)+b*(1/y))*(a*x+b*y) =
      (a+b)^2+a*b*(x-y)^2/(x*y) := by field_simp; ring
  rw [div_le_iff₀ hp,hi,hab,one_pow]
  exact le_add_of_nonneg_right (by positivity)

structure Sweep (γ : ℝ → ℝ) where
  t : ℝ
  g : ℝ → ℝ
  X : ℝ → ℝ → ℝ
  span : 0 < t
  cont : ∀ e > 0, ContinuousOn (X e) (Icc 0 t)
  peak : ∀ e > 0, X e 0 = 0
  axis : ∀ e > 0, X e t = γ e
  pos : ∀ e > 0, ∀ z ∈ Ioo 0 t, 0 < X e z
  eqn : ∀ e > 0, ∀ z ∈ Ioo 0 t, HasDerivAt (X e) (1/X e z + e*g z) z

theorem Sweep.convex {γ : ℝ → ℝ} (s : Sweep γ) : ConvexOn ℝ (Ioi 0) γ := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hm := (reciprocal hx hy ha hb hab).1
  rw [← s.axis _ hm,← s.axis _ hx,← s.axis _ hy]
  apply sub_nonpos.mp
  apply barrier (f := fun z => s.X (a*x+b*y) z - (a*s.X x z + b*s.X y z)) s.span.le
    ((s.cont _ hm).sub ((continuousOn_const.mul (s.cont _ hx)).add
      (continuousOn_const.mul (s.cont _ hy))))
  · simp [s.peak _ hm,s.peak _ hx,s.peak _ hy]
  intro z hz he
  obtain ⟨hp,hi⟩ := reciprocal (s.pos _ hx z hz) (s.pos _ hy z hz) ha hb hab
  have hr := (one_div_le_one_div_of_le hp (sub_nonneg.mp he)).trans hi
  refine ⟨_,(s.eqn _ hm z hz).sub (((s.eqn _ hx z hz).const_mul a).add
    ((s.eqn _ hy z hz).const_mul b)),?_⟩
  linarith only [hr]

theorem secants {W : ℝ → ℝ → ℝ} {d f : ℝ → ℝ} {v : ℝ}
    (h : ∀ x > 0, Tendsto (fun E => W E x) atTop (𝓝 (f x)))
    (hc : ∀ᶠ E in atTop, ConvexOn ℝ (Ioi 0) (W E) ∧ HasDerivAt (W E) (d E) 1)
    (hd : HasDerivAt f v 1) : Tendsto d atTop (𝓝 v) := by
  have hs (x : ℝ) (hx : 0 < x) : Tendsto (fun E => slope (W E) 1 x) atTop (𝓝 (slope f 1 x)) := by
    simp only [slope_def_field]
    exact ((h x hx).sub (h 1 one_pos)).div_const _
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hm : ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 := self_mem_nhdsWithin
    have hp : ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < x := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    obtain ⟨x,hx,h₀,he⟩ := (hm.and (hp.and
      ((ht.mono_left (nhdsLT_le_nhdsNE _)).eventually (lt_mem_nhds hl)))).exists
    filter_upwards [hc,(hs x h₀).eventually (lt_mem_nhds he)] with E hE hx'
    exact hx'.trans_le ((slope_comm _ _ _).trans_le
      (hE.1.slope_le_of_hasDerivAt h₀ (one_pos : (0:ℝ) < 1) hx hE.2))
  intro l hl
  have hm : ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,he⟩ := (hm.and
    ((ht.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds hl))).exists
  have h₀ := one_pos.trans (show (1:ℝ) < x from hx)
  filter_upwards [hc,(hs x h₀).eventually (gt_mem_nhds he)] with E hE hx'
  exact (hE.1.le_slope_of_hasDerivAt (one_pos : (0:ℝ) < 1) h₀ hx hE.2).trans_lt hx'

end Rotor.Turn
end
