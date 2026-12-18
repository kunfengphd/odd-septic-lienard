import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Set Filter Topology
/-!
# Gauss curvature along a ray of damping strengths

The assertions concern scalar functions. The hypotheses about the normalized
quintic and septic fold graphs are isolated in the final theorem.
-/

noncomputable section
namespace Septic.Fold.Gauss

/-- A mean-value witness on a positive interval. -/
private theorem slope_hit {f g : ℝ → ℝ}
    (hf : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c ∈ Ioo a b, g c = (f b - f a) / (b - a) := by
  apply exists_hasDerivAt_eq_slope f g hab
  · exact fun x hx => (hf x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  · exact fun x hx => hf x (ha.trans hx.1)

/-- No positive function tending to zero can have nonpositive second
derivative on an entire tail. We compare two secant slopes and then use
the mean-value theorem on the first derivative. -/
theorem positive_second_cofinal {q g w : ℝ → ℝ}
    (dq : ∀ x, 0 < x → HasDerivAt q (g x) x)
    (dg : ∀ x, 0 < x → HasDerivAt g (w x) x)
    (hq : ∀ᶠ x in atTop, 0 < q x) (lim : Tendsto q atTop (𝓝 0)) (R : ℝ) :
    ∃ z, R < z ∧ 0 < z ∧ 0 < w z := by
  obtain ⟨a, ha, hR, hqa⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_gt_atTop R).and hq)).exists
  obtain ⟨b, hab, hqb⟩ :=
    ((eventually_gt_atTop a).and (lim.eventually_lt_const hqa)).exists
  obtain ⟨u, hu, hgu⟩ := slope_hit dq ha hab
  have hneg : g u < 0 := by
    rw [hgu]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hqb) (sub_pos.mpr hab)
  obtain ⟨c, hbc, hc, hqc⟩ :=
    ((eventually_gt_atTop b).and
      ((eventually_gt_atTop (b + q b / (-g u))).and hq)).exists
  obtain ⟨v, hv, hgv⟩ := slope_hit dq (ha.trans hab) hbc
  have hgv' : g u < g v := by
    have ht : q b < (c - b) * (-g u) :=
      (div_lt_iff₀ (neg_pos.mpr hneg)).mp (by linarith : q b / (-g u) < c - b)
    rw [hgv, lt_div_iff₀ (sub_pos.mpr hbc)]
    nlinarith
  have huv := hu.2.trans hv.1
  obtain ⟨z, hz, hwz⟩ := slope_hit dg (ha.trans hu.1) huv
  refine ⟨z, hR.trans (hu.1.trans hz.1), ha.trans (hu.1.trans hz.1), ?_⟩
  rw [hwz]
  exact div_pos (sub_pos.mpr hgv') (sub_pos.mpr huv)

/-- Application to the defect h(z) - z/5. No differentiation of a
little-o estimate is used. -/
theorem quintic_tail {h g w : ℝ → ℝ}
    (dh : ∀ x, 0 < x → HasDerivAt h (g x) x)
    (dg : ∀ x, 0 < x → HasDerivAt g (w x) x)
    (hq : ∀ᶠ x in atTop, 0 < h x - x/5)
    (lim : Tendsto (fun x => h x - x/5) atTop (𝓝 0)) (R : ℝ) :
    ∃ z, R < z ∧ 0 < z ∧ 0 < w z := by
  apply positive_second_cofinal (q := fun x => h x - x/5) (g := fun x => g x - 1/5)
    _ _ hq lim R
  · exact fun x hx => (dh x hx).sub ((hasDerivAt_id' x).div_const 5)
  · exact fun x hx => (dg x hx).sub_const (1/5)

/-- One negative second derivative follows from a strict deficit
below the tangent at zero, in particular from the weak cubic term. -/
theorem quintic_weak {h g w : ℝ → ℝ}
    (dh : ∀ x, 0 ≤ x → HasDerivAt h (g x) x)
    (dg : ∀ x, 0 ≤ x → HasDerivAt g (w x) x)
    (h0 : h 0 = 0) (g0 : g 0 = 9/40)
    (weak : ∃ x, 0 < x ∧ h x < (9/40) * x) :
    ∃ z, 0 < z ∧ w z < 0 := by
  obtain ⟨x,hx,hsmall⟩ := weak
  obtain ⟨u,hu,hgu⟩ := exists_hasDerivAt_eq_slope h g hx
    (fun t ht => (dh t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => dh t ht.1.le)
  have hlt : g u < g 0 := by
    rw [hgu, g0, h0, sub_zero, sub_zero, div_lt_iff₀ hx]
    exact hsmall
  obtain ⟨z,hz,hwz⟩ := exists_hasDerivAt_eq_slope g w hu.1
    (fun t ht => (dg t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => dg t ht.1.le)
  refine ⟨z,hz.1,?_⟩
  rw [hwz, sub_zero]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) hu.1

/-- An upward crossing includes a zero and strict signs in full one-sided
intervals. It does not require a simple zero. -/
def Rises (K : ℝ → ℝ) (x : ℝ) : Prop :=
  K x = 0 ∧ ∃ r : ℝ, 0 < r ∧
    (∀ y ∈ Ioo (x-r) x, K y < 0) ∧
    (∀ y ∈ Ioo x (x+r), 0 < K y)

/-- The last negative point in a bracket is understood as a supremum.
Analyticity is used only to rule out accumulating zeros at that point. -/
theorem bracket_rise {K : ℝ → ℝ} {a b : ℝ}
    (hK : AnalyticOnNhd ℝ K (Ioi 0))
    (ha : 0 < a) (hab : a < b) (hKa : K a < 0) (hKb : 0 < K b) :
    ∃ x ∈ Ioo a b, Rises K x := by
  let S := {t | t ∈ Icc a b ∧ K t < 0}
  have hSa : a ∈ S := ⟨⟨le_rfl, hab.le⟩, hKa⟩
  have hSne : S.Nonempty := ⟨a, hSa⟩
  have hbnd : b ∈ upperBounds S := fun _ ht => ht.1.2
  have hbdd : BddAbove S := ⟨b, hbnd⟩
  let x := sSup S
  have hax : a ≤ x := le_csSup hbdd hSa
  have hxb : x ≤ b := csSup_le hSne hbnd
  have hpos : 0 < x := ha.trans_le hax
  have hxK : AnalyticAt ℝ K x := hK x hpos
  have hnonpos : K x ≤ 0 := by
    have hm : MapsTo K S (Iic (0 : ℝ)) := fun _ ht => ht.2.le
    exact isClosed_Iic.closure_subset
      (hxK.continuousAt.continuousWithinAt.mem_closure (csSup_mem_closure hSne hbdd) hm)
  have hxb' : x < b := lt_of_le_of_ne hxb (fun he => by
    rw [he] at hnonpos
    exact hKb.not_ge hnonpos)
  have hx0 : K x = 0 := by
    by_contra hne
    have hlt : K x < 0 := lt_of_le_of_ne hnonpos hne
    have hnear : ∀ᶠ t in 𝓝 x, K t < 0 := hxK.continuousAt.eventually (gt_mem_nhds hlt)
    obtain ⟨δ,hδ,hclose⟩ := Metric.eventually_nhds_iff.mp hnear
    obtain ⟨t,hxt,ht⟩ := exists_between (lt_min hxb' (show x < x+δ by linarith))
    have hSt : t ∈ S := by
      refine ⟨⟨hax.trans hxt.le, (lt_min_iff.mp ht).1.le⟩, hclose ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxt)]
      linarith [(lt_min_iff.mp ht).2]
    exact hxt.not_ge (le_csSup hbdd hSt)
  have hax' : a < x := lt_of_le_of_ne hax (fun he => by
    rw [he, hx0] at hKa
    exact lt_irrefl _ hKa)
  have hpunct : ∀ᶠ t in 𝓝[≠] x, K t ≠ 0 := by
    refine hxK.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro hz
    have heq := hK.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_Ioi hpos hz
    exact hKa.ne (heq ha)
  obtain ⟨δ,hδ,hne⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hpunct)
  obtain ⟨r,hr,hr'⟩ := exists_between
    (lt_min hδ (lt_min (sub_pos.mpr hax') (sub_pos.mpr hxb')))
  obtain ⟨hrδ,hr''⟩ := lt_min_iff.mp hr'
  obtain ⟨hra,hrb⟩ := lt_min_iff.mp hr''
  refine ⟨x, ⟨hax',hxb'⟩, hx0, r,hr, ?_, ?_⟩
  · rintro y ⟨hy,hyx⟩
    by_contra! hky
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup hSne (show y < sSup S from hyx)
    have hzx : z < x := lt_of_le_of_ne (le_csSup hbdd hz) (fun he => by
      have hk := hz.2
      rw [he, hx0] at hk
      exact lt_irrefl _ hk)
    have hcont : ContinuousOn K (Icc y z) := fun t ht =>
      (hK t (show 0 < t by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨t,ht,hkt⟩ := intermediate_value_Icc' hyz.le hcont
      (show (0 : ℝ) ∈ Icc (K z) (K y) from ⟨hz.2.le,hky⟩)
    have htx : t < x := ht.2.trans_lt hzx
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htx)]
      linarith [ht.1]
    exact hne hdist (show t ≠ x from htx.ne) hkt
  · rintro y ⟨hxy,hy⟩
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
      linarith
    have hnonneg : 0 ≤ K y := by
      by_contra! hneg
      have hyS : y ∈ S := ⟨⟨hax.trans hxy.le, by linarith⟩, hneg⟩
      exact hxy.not_ge (le_csSup hbdd hyS)
    exact lt_of_le_of_ne hnonneg (hne hdist (show y ≠ x from hxy.ne')).symm

/-- The two zeros are ordered and their one-sided sign changes are opposite. -/
def TwoChanges (K : ℝ → ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ x < y ∧ Rises K x ∧ Rises (fun t => -K t) y

theorem two_changes_of_tail {K : ℝ → ℝ} {a b L : ℝ}
    (hK : AnalyticOnNhd ℝ K (Ioi 0))
    (ha : 0 < a) (hab : a < b) (hKa : K a < 0) (hKb : 0 < K b)
    (hlim : Tendsto K atTop (𝓝 L)) (hL : L < 0) :
    TwoChanges K := by
  obtain ⟨c,hbc,hc⟩ :=
    ((eventually_gt_atTop b).and (hlim.eventually_lt_const hL)).exists
  obtain ⟨x,hx,hcross⟩ := bracket_rise hK ha hab hKa hKb
  have hneg : AnalyticOnNhd ℝ (fun t => -K t) (Ioi 0) :=
    fun t ht => (hK t ht).neg
  obtain ⟨y,hy,hfall⟩ := bracket_rise hneg (ha.trans hab) hbc
    (neg_neg_of_pos hKb) (neg_pos.mpr hc)
  exact ⟨x,y,ha.trans hx.1, hx.2.trans hy.1,hcross,hfall⟩

/-- Directional second derivative at (A,B)=(1,-1). -/
def second (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (deriv (fun t => F (1 + t*x) (-1 + t*y))) 0

/-- The mixed entry is recovered from the diagonal direction. -/
def mixed (F : ℝ → ℝ → ℝ) : ℝ :=
  (second F 1 1 - second F 1 0 - second F 0 1)/2

def detH (F : ℝ → ℝ → ℝ) : ℝ :=
  second F 1 0 * second F 0 1 - mixed F ^ 2

def StrictConvexH (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
    0 < second F 1 0 * x^2 + 2 * mixed F * x * y + second F 0 1 * y^2

theorem convex_of_leading_det {F : ℝ → ℝ → ℝ}
    (ha : 0 < second F 1 0) (hd : 0 < detH F) : StrictConvexH F := by
  intro x y hxy
  by_cases hy : y = 0
  · have hx := hxy.resolve_right (not_not.mpr hy)
    simp only [hy, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_pos ha (sq_pos_of_ne_zero hx)
  · have he :
        second F 1 0 *
          (second F 1 0 * x^2 + 2*mixed F*x*y + second F 0 1 * y^2) =
          (second F 1 0*x + mixed F*y)^2 + detH F*y^2 := by
      unfold detH
      ring
    exact pos_of_mul_pos_right (he.symm ▸
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))) ha.le

set_option maxHeartbeats 800000 in
/-- Differentiate h(η B²/A)/η twice on an arbitrary line instead of
assuming a formula for its Hessian. Only the local scaling law is needed. -/
theorem quintic_second {h g w : ℝ → ℝ} {η : ℝ} {F : ℝ → ℝ → ℝ}
    (dh : ∀ x, 0 ≤ x → HasDerivAt h (g x) x)
    (dg : ∀ x, 0 ≤ x → HasDerivAt g (w x) x)
    (hη : 0 < η)
    (hF : ∀ A B, 0 < A → B < 0 → F A B = h (η * B^2 / A) / η)
    (x y : ℝ) :
    second F x y = 2*g η*(x+y)^2 + η*w η*(x+2*y)^2 := by
  let a := fun t : ℝ => 1 + t*x
  let b := fun t : ℝ => -1 + t*y
  let n := fun t : ℝ => η * (b t * b t)
  let n₁ := fun t : ℝ => η * (y * b t + b t * y)
  let z := fun t : ℝ => n t / a t
  let z₁ := fun t : ℝ => (n₁ t * a t - n t * x) / (a t * a t)
  have da : ∀ t, HasDerivAt a x t := by
    intro t
    simpa [a] using (((hasDerivAt_id' t).mul_const x).const_add (1 : ℝ))
  have db : ∀ t, HasDerivAt b y t := by
    intro t
    simpa [b] using (((hasDerivAt_id' t).mul_const y).const_add (-1 : ℝ))
  have dn : ∀ t, HasDerivAt n (n₁ t) t :=
    fun t => ((db t).mul (db t)).const_mul η
  have dn₁ : HasDerivAt n₁ (η*(y*y+y*y)) 0 :=
    (((db 0).const_mul y).add ((db 0).mul_const y)).const_mul η
  have dz : ∀ t, 0 < a t → HasDerivAt z (z₁ t) t := by
    intro t ht
    have hd := (dn t).fun_div (da t) ht.ne'
    rw [pow_two] at hd
    exact hd
  have ha : 0 < a 0 := by simp [a]
  have hb : b 0 < 0 := by simp [b]
  have hz : z 0 = η := by simp [z,n,a,b]
  have hz₁ : z₁ 0 = -η * (x+2*y) := by simp [z₁,n,n₁,a,b]; ring
  have dz₁ : HasDerivAt z₁ (2*η*(x+y)^2) 0 := by
    have hd := ((dn₁.mul (da 0)).sub ((dn 0).mul_const x)).div ((da 0).mul (da 0))
      (mul_ne_zero ha.ne' ha.ne')
    convert! hd using 1
    simp [a,b,n,n₁]
    ring
  have hab : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a t ∧ b t < 0 :=
    ((da 0).continuousAt.eventually (lt_mem_nhds ha)).and
      ((db 0).continuousAt.eventually (gt_mem_nhds hb))
  have hlocal : (fun t => F (a t) (b t)) =ᶠ[𝓝 (0 : ℝ)] fun t => h (z t) / η := by
    filter_upwards [hab] with t ht
    simpa only [z,n,pow_two] using hF (a t) (b t) ht.1 ht.2
  have hlocal' : deriv (fun t => h (z t) / η) =ᶠ[𝓝 (0 : ℝ)]
      fun t => g (z t) * z₁ t / η := by
    filter_upwards [hab] with t ht
    have hzt : 0 ≤ z t := div_nonneg (mul_nonneg hη.le (mul_self_nonneg (b t))) ht.1.le
    exact (((dh (z t) hzt).comp t (dz t ht.1)).div_const η).deriv
  change deriv (deriv (fun t => F (a t) (b t))) 0 = _
  rw [hlocal.deriv.deriv_eq, hlocal'.deriv_eq]
  have hzt : 0 ≤ z 0 := hz.symm ▸ hη.le
  have hd := ((((dg (z 0) hzt).comp 0 (dz 0 ha)).mul dz₁).div_const η).deriv
  change deriv (fun t => g (z t) * z₁ t / η) 0 = _ at hd
  rw [hd, Function.comp_apply, hz, hz₁]
  field_simp
  ring

theorem quintic_det {h g w : ℝ → ℝ} {η : ℝ} {F : ℝ → ℝ → ℝ}
    (dh : ∀ x, 0 ≤ x → HasDerivAt h (g x) x)
    (dg : ∀ x, 0 ≤ x → HasDerivAt g (w x) x)
    (hη : 0 < η)
    (hF : ∀ A B, 0 < A → B < 0 → F A B = h (η * B^2 / A) / η) :
    detH F = 2*η*g η*w η := by
  unfold detH mixed
  simp only [quintic_second dh dg hη hF]
  ring

/-- Uniform extension through p=0, simultaneously at two fixed strengths.
The continuity required here is just that of three directional second
derivatives in the coefficient p, for each fixed positive η. -/
theorem extend_to_septic {h g w : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ}
    (dh : ∀ x, 0 ≤ x → HasDerivAt h (g x) x)
    (dg : ∀ x, 0 ≤ x → HasDerivAt g (w x) x)
    (gp : ∀ x, 0 < x → 0 < g x)
    (h0 : h 0 = 0) (g0 : g 0 = 9/40)
    (weak : ∃ x, 0 < x ∧ h x < (9/40) * x)
    (hq : ∀ᶠ x in atTop, 0 < h x - x/5)
    (lim : Tendsto (fun x => h x - x/5) atTop (𝓝 0))
    (base : ∀ η, 0 < η → ∀ A B, 0 < A → B < 0 →
      G 0 η A B = h (η * B^2 / A) / η)
    (hc : ∀ η, 0 < η → ∀ x y, ContinuousAt (fun p => second (G p η) x y) 0) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ 0 < δ ∧
      ∀ p ∈ Ioo (0 : ℝ) δ, detH (G p a) < 0 ∧ 0 < detH (G p b) ∧
        StrictConvexH (G p b) := by
  obtain ⟨a,ha,hwa⟩ := quintic_weak dh dg h0 g0 weak
  obtain ⟨b,hab,hb,hwb⟩ := quintic_tail
    (fun x hx => dh x hx.le) (fun x hx => dg x hx.le) hq lim a
  have hDa : detH (G 0 a) < 0 := by
    rw [quintic_det dh dg ha (base a ha)]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) ha) (gp a ha)) hwa
  have hDb : 0 < detH (G 0 b) := by
    rw [quintic_det dh dg hb (base b hb)]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hb) (gp b hb)) hwb
  have hbb : 0 < second (G 0 b) 1 0 := by
    rw [quintic_second dh dg hb (base b hb)]
    have := gp b hb
    positivity
  have contD (η : ℝ) (hη : 0 < η) : ContinuousAt (fun p => detH (G p η)) 0 := by
    have c := hc η hη
    exact ((c 1 0).mul (c 0 1)).sub
      (((((c 1 1).sub (c 1 0)).sub (c 0 1)).div_const (2 : ℝ)).pow 2)
  have good : ∀ᶠ p in 𝓝 (0 : ℝ), detH (G p a) < 0 ∧ 0 < detH (G p b) ∧
      0 < second (G p b) 1 0 :=
    ((contD a ha).eventually (gt_mem_nhds hDa)).and
      (((contD b hb).eventually (lt_mem_nhds hDb)).and
      ((hc b hb 1 0).eventually (lt_mem_nhds hbb)))
  obtain ⟨δ,hδ,hgood⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨a,b,δ,ha,hab,hδ,?_⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := hgood (show dist p (0 : ℝ) < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp.1]
    exact hp.2)
  exact ⟨h₁,h₂,convex_of_leading_det h₃ h₂⟩

/-- Use the physical strengths a/T and b/T, where T is the positive
scale b_phys²/a_phys. The denominator may involve arbitrary gradients. -/
theorem scaled_changes {G : ℝ → ℝ → ℝ → ℝ → ℝ} {p T a b L : ℝ}
    {K P Q : ℝ → ℝ}
    (hp : 0 < p) (hT : 0 < T) (ha : 0 < a) (hab : a < b)
    (hDa : detH (G p a) < 0) (hDb : 0 < detH (G p b))
    (scale : ∀ ε, 0 < ε → K ε = p^2 * detH (G p (ε*T)) / (1+(P ε)^2+(Q ε)^2)^2)
    (hK : AnalyticOnNhd ℝ K (Ioi 0))
    (hlim : Tendsto K atTop (𝓝 L)) (hL : L < 0) :
    TwoChanges K := by
  have ha' := div_pos ha hT
  have hb' := div_pos (ha.trans hab) hT
  apply two_changes_of_tail hK ha' ((div_lt_div_iff_of_pos_right hT).mpr hab) _ _ hlim hL
  · rw [scale _ ha', div_mul_cancel₀ _ hT.ne']
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hDa) (by positivity)
  · rw [scale _ hb', div_mul_cancel₀ _ hT.ne']
    exact div_pos (mul_pos (by positivity) hDb) (by positivity)

/-- Weak cubic asymptotics give a strict deficit at some positive point. -/
theorem weak_of_limit {h : ℝ → ℝ}
    (hw : Tendsto (fun x => (h x - (9/40)*x) / x^3)
      (𝓝[>] (0 : ℝ)) (𝓝 (-81/2048000))) :
    ∃ x, 0 < x ∧ h x < (9/40)*x := by
  obtain ⟨x,hx,h⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (hw.eventually_lt_const (show (-81/2048000 : ℝ) < 0 by norm_num))).exists
  have h' := (div_lt_iff₀ (show (0 : ℝ) < x^3 by positivity)).mp h
  exact ⟨x,hx,by linarith⟩

/-- A positive leading coefficient on any positive vanishing scale
suffices. For the quintic the scale is z to the power -1/3. -/
theorem strong_of_limit {h r : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hr : ∀ᶠ x in atTop, 0 < r x)
    (hr0 : Tendsto r atTop (𝓝 0))
    (hs : Tendsto (fun x => (h x - x/5) / r x) atTop (𝓝 L)) :
    (∀ᶠ x in atTop, 0 < h x - x/5) ∧
      Tendsto (fun x => h x - x/5) atTop (𝓝 0) := by
  constructor
  · filter_upwards [hr, hs.eventually_const_lt hL] with t ht hq
    simpa only [zero_mul] using (lt_div_iff₀ ht).mp hq
  · have hp := hs.mul hr0
    rw [mul_zero] at hp
    refine hp.congr' ?_
    filter_upwards [hr] with t ht
    exact div_mul_cancel₀ _ ht.ne'

/-- Under the normalized fold hypotheses, every sufficiently small positive
septic coefficient gives two strict changes of the physical curvature.
The upper bound on p and the two normalized strengths are uniform.
The slope functions in the graph-curvature denominator can be arbitrary. -/
theorem analytic_switch {h g w r : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ → ℝ} {L : ℝ}
    (dh : ∀ x, 0 ≤ x → HasDerivAt h (g x) x)
    (dg : ∀ x, 0 ≤ x → HasDerivAt g (w x) x)
    (gp : ∀ x, 0 < x → 0 < g x)
    (h0 : h 0 = 0) (g0 : g 0 = 9/40)
    (weak : Tendsto (fun x => (h x - (9/40)*x) / x^3)
      (𝓝[>] (0 : ℝ)) (𝓝 (-81/2048000)))
    (hL : 0 < L) (hr : ∀ᶠ x in atTop, 0 < r x)
    (hr0 : Tendsto r atTop (𝓝 0))
    (strong : Tendsto (fun x => (h x - x/5) / r x) atTop (𝓝 L))
    (base : ∀ η, 0 < η → ∀ A B, 0 < A → B < 0 →
      G 0 η A B = h (η * B^2 / A) / η)
    (hc : ∀ η, 0 < η → ∀ x y, ContinuousAt (fun p => second (G p η) x y) 0) :
    ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ 0 < δ ∧
      ∀ p ∈ Ioo (0 : ℝ) δ, detH (G p a) < 0 ∧ 0 < detH (G p b) ∧
        StrictConvexH (G p b) ∧
        ∀ (T : ℝ) (K P Q : ℝ → ℝ) (k : ℝ), 0 < T →
          (∀ ε, 0 < ε → K ε = p^2 * detH (G p (ε*T)) / (1+(P ε)^2+(Q ε)^2)^2) →
          AnalyticOnNhd ℝ K (Ioi 0) → Tendsto K atTop (𝓝 k) → k < 0 → TwoChanges K := by
  obtain ⟨hp,ht⟩ := strong_of_limit hL hr hr0 strong
  obtain ⟨a,b,δ,ha,hab,hδ,he⟩ := extend_to_septic dh dg gp h0 g0
    (weak_of_limit weak) hp ht base hc
  refine ⟨a,b,δ,ha,hab,hδ,?_⟩
  intro p hsmall
  obtain ⟨h₁,h₂,h₃⟩ := he p hsmall
  refine ⟨h₁,h₂,h₃,?_⟩
  intro T K P Q k hT hscale hK hk hneg
  exact scaled_changes hsmall.1 hT ha hab h₁ h₂ hscale hK hk hneg

/-- A separate entry point from the two interval enclosures, where one
does not need any quintic asymptotic or a perturbation radius argument.
The numerical bounds themselves remain external hypotheses. -/
theorem box_switch {G : ℝ → ℝ → ℝ → ℝ → ℝ} {A B δ k : ℝ} {K P Q : ℝ → ℝ}
    (hA : 0 < A) (hB : B < 0) (hp : -B / A^2 ≤ δ)
    (box : ∀ p ∈ Icc (0 : ℝ) δ,
      detH (G p 8) < 0 ∧ 0 < second (G p 28) 1 0 ∧ 0 < detH (G p 28))
    (scale : ∀ ε, 0 < ε → K ε =
      (-B / A^2)^2 * detH (G (-B/A^2) (ε*(B^2/A))) / (1+(P ε)^2+(Q ε)^2)^2)
    (hK : AnalyticOnNhd ℝ K (Ioi 0)) (hlim : Tendsto K atTop (𝓝 k)) (hk : k < 0) :
    StrictConvexH (G (-B/A^2) 28) ∧ TwoChanges K := by
  have hp' : 0 < -B/A^2 := div_pos (neg_pos.mpr hB) (by positivity)
  have hT : 0 < B^2/A := div_pos (sq_pos_of_ne_zero hB.ne) hA
  obtain ⟨h₁,h₂,h₃⟩ := box _ ⟨hp'.le,hp⟩
  exact ⟨convex_of_leading_det h₂ h₃,
    scaled_changes hp' hT (by norm_num) (by norm_num) h₁ h₃ scale hK hlim hk⟩

#print axioms quintic_tail
#print axioms quintic_weak
#print axioms bracket_rise
#print axioms quintic_second
#print axioms extend_to_septic
#print axioms scaled_changes
#print axioms analytic_switch
#print axioms box_switch
end Septic.Fold.Gauss

