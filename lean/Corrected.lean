module

public import ShotDomain
public import Mathlib.Tactic.LinearCombination

/-!
# A polynomial correction to the oscillator energy

Writing s = x² + y², the circular average of x F(x) is mean a b c s.
A polynomial H solves the homological equation exactly, with H = 0
on the vertical axis. Consequently the sign on a thin annulus controls
the difference of squared endpoint ordinates without a period estimate.
-/

@[expose] public section
open Set Filter
open scoped Topology
namespace Septic.Energy
open Septic.Physical
noncomputable section

variable {δ a b c s t l r : ℝ} {x y : ℝ → ℝ}

def mean (a b c s : ℝ) : ℝ :=
  35/128*s^4 + 5/16*a*s^3 + 3/8*b*s^2 + 1/2*c*s

/-- Monomials of even total degree with both exponents odd. -/
def H (a b c x y : ℝ) : ℝ :=
  -(93/128*(x^7*y) + 511/384*(x^5*y^3) + 385/384*(x^3*y^5) + 35/128*(x*y^7)
    + a*(11/16*(x^5*y) + 5/6*(x^3*y^3) + 5/16*(x*y^5))
    + b*(5/8*(x^3*y) + 3/8*(x*y^3)) + c*(1/2*(x*y)))

def Hx (a b c x y : ℝ) : ℝ :=
  -(93/128*(7*x^6*y) + 511/384*(5*x^4*y^3) + 385/384*(3*x^2*y^5) + 35/128*y^7
    + a*(11/16*(5*x^4*y) + 5/6*(3*x^2*y^3) + 5/16*y^5)
    + b*(5/8*(3*x^2*y) + 3/8*y^3) + c*(1/2*y))

def Hy (a b c x y : ℝ) : ℝ :=
  -(93/128*x^7 + 511/384*(x^5*3*y^2) + 385/384*(x^3*5*y^4) + 35/128*(x*7*y^6)
    + a*(11/16*x^5 + 5/6*(x^3*3*y^2) + 5/16*(x*5*y^4))
    + b*(5/8*x^3 + 3/8*(x*3*y^2)) + c*(1/2*x))

def energy (δ a b c x y : ℝ) : ℝ := (x^2+y^2)/2 + δ * H a b c x y

theorem axis (δ a b c y : ℝ) : energy δ a b c 0 y = y^2 / 2 := by
  simp [energy,H]

theorem homological (a b c x y : ℝ) :
    y * Hx a b c x y - x * Hy a b c x y = x * F a b c x - mean a b c (x^2+y^2) := by
  unfold Hx Hy F mean
  ring

set_option maxHeartbeats 600000 in
theorem H_derivative {v w : ℝ} (a b c : ℝ)
    (hx : HasDerivAt x v t) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => H a b c (x s) (y s))
      (v * Hx a b c (x t) (y t) + w * Hy a b c (x t) (y t)) t := by
  have h₇ := ((hx.pow 7).fun_mul hy).const_mul (93/128 : ℝ)
  have h₅ := ((hx.pow 5).fun_mul (hy.pow 3)).const_mul (511/384 : ℝ)
  have h₃ := ((hx.pow 3).fun_mul (hy.pow 5)).const_mul (385/384 : ℝ)
  have h₁ := (hx.fun_mul (hy.pow 7)).const_mul (35/128 : ℝ)
  have h₈ := ((h₇.fun_add h₅).fun_add h₃).fun_add h₁
  have h₆ := ((((hx.pow 5).fun_mul hy).const_mul (11/16 : ℝ)).fun_add
    (((hx.pow 3).fun_mul (hy.pow 3)).const_mul (5/6 : ℝ))).fun_add
    ((hx.fun_mul (hy.pow 5)).const_mul (5/16 : ℝ))
  have h₄ := (((hx.pow 3).fun_mul hy).const_mul (5/8 : ℝ)).fun_add
    ((hx.fun_mul (hy.pow 3)).const_mul (3/8 : ℝ))
  have h₂ := (hx.fun_mul hy).const_mul (1/2 : ℝ)
  convert! (((h₈.fun_add (h₆.const_mul a)).fun_add (h₄.const_mul b)).fun_add
    (h₂.const_mul c)).neg using 1
  unfold Hx Hy
  norm_num
  ring

theorem energy_derivative (h : SolvesAt δ a b c x y t) :
    HasDerivAt (fun v => energy δ a b c (x v) (y v))
      (-δ * (mean a b c (x t ^ 2 + y t ^ 2) + δ * (F a b c (x t) * Hx a b c (x t) (y t)))) t := by
  have he := (((h.dx.pow 2).fun_add (h.dy.pow 2)).div_const 2).fun_add
    ((H_derivative a b c h.dx h.dy).const_mul δ)
  convert! he using 1
  norm_num
  linear_combination -δ * homological a b c (x t) (y t)


/-- Bound the remainder coefficient on a compact box containing a
unit neighborhood in squared radius. -/
theorem remainder_bound (a b c : ℝ) (hs : 0 < s) :
    ∃ M > 0, ∀ x y : ℝ, x^2 + y^2 < s+1 →
      |mean a b c s * (F a b c x * Hx a b c x y)| ≤ M := by
  let I := Icc (-(s+2)) (s+2)
  let f : ℝ × ℝ → ℝ := fun z => |mean a b c s * (F a b c z.1 * Hx a b c z.1 z.2)|
  have hc : Continuous f := by unfold f F Hx; fun_prop
  have hi : IsCompact I := isCompact_Icc
  have hn : (0:ℝ) ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨p,_,hp⟩ := (hi.prod hi).exists_isMaxOn
    (show (I ×ˢ I).Nonempty from ⟨(0,0),hn,hn⟩) hc.continuousOn
  refine ⟨f p + 1,add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos,?_⟩
  intro x y hxy
  have hx : x ∈ I := by
    constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (x-1),sq_nonneg y]
  have hy : y ∈ I := by
    constructor <;> nlinarith [sq_nonneg (y+1),sq_nonneg (y-1),sq_nonneg x]
  exact (hp (show (x,y) ∈ I ×ˢ I from ⟨hx,hy⟩)).trans (le_add_of_nonneg_right zero_le_one)

/-- A common threshold works throughout an annulus of positive width. -/
theorem annulus (hs : 0 < s) (hp : mean a b c s ≠ 0) :
    ∃ η > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ x y : ℝ,
      |x^2 + y^2 - s| < η →
      0 < mean a b c s * (mean a b c (x^2+y^2) + δ * (F a b c x * Hx a b c x y)) := by
  obtain ⟨M,hM,hb⟩ := remainder_bound a b c hs
  let m := mean a b c s
  have mm : 0 < m*m := mul_self_pos.mpr hp
  have hc : ContinuousAt (fun v => m * mean a b c v) s := by unfold mean; fun_prop
  have hnear : ∀ᶠ v in 𝓝 s, m*m/2 < m * mean a b c v :=
    hc.eventually (eventually_gt_nhds (show m*m/2 < m*m by linarith))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min r 1,lt_min hr one_pos,m*m/2/M,div_pos (half_pos mm) hM,?_⟩
  intro δ hδ x y h
  have h₁ := hr' (show dist (x^2+y^2) s < r by
    rw [Real.dist_eq]
    exact (lt_min_iff.mp h).1)
  have h₂ := hb x y (by linarith [(abs_lt.mp (lt_min_iff.mp h).2).2])
  have h₄ := (lt_div_iff₀ hM).mp hδ.2
  have h₅ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 hδ.1.le
  change 0 < m * _
  rw [mul_add,show m * (δ * (F a b c x * Hx a b c x y)) =
    δ * (m * (F a b c x * Hx a b c x y)) by ring]
  change δ * -M ≤ δ * (m * (F a b c x * Hx a b c x y)) at h₅
  linarith only [h₁,h₄,h₅]

/-- Sign of the squared endpoint displacement of any true half-orbit
contained in the annulus. Both endpoints lie on the vertical axis. -/
theorem test (hs : 0 < s) (hp : mean a b c s ≠ 0) :
    ∃ η > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (x y : ℝ → ℝ) (l r : ℝ),
      l < r → (∀ v ∈ Icc l r, SolvesAt δ a b c x y v) → x l = 0 → x r = 0 →
      (∀ v ∈ Icc l r, |x v^2 + y v^2 - s| < η) →
      0 < mean a b c s * (y l^2 - y r^2) := by
  obtain ⟨η,hη,δ₀,h₀,hsign⟩ := annulus hs hp
  refine ⟨η,hη,δ₀,h₀,?_⟩
  intro δ hδ x y l r hlr ho hl hr hclose
  let g := fun v => mean a b c s * energy δ a b c (x v) (y v)
  have hanti : StrictAntiOn g (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun v hv => ((energy_derivative (ho v hv)).const_mul
        (mean a b c s)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro v hv
      have h := Ioo_subset_Icc_self hv
      have hd := ((energy_derivative (ho v h)).const_mul (mean a b c s)).deriv
      unfold g
      rw [hd]
      have hh := mul_neg_of_neg_of_pos (neg_neg_of_pos hδ.1)
        (hsign δ hδ (x v) (y v) (hclose v h))
      linarith only [hh]
  have he := hanti (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hlr
  unfold g at he
  rw [hl,hr,axis,axis] at he
  linarith only [he]


end
end Septic.Energy
end
