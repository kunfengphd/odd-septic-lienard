import MMomentLocal

/-! Lift strict positivity from a single section value to an arbitrary
weighted arc. The weight may vanish at both ends of the interval. -/
open Set MeasureTheory
noncomputable section
namespace Rotor.MMoment

def data (a b : ℝ) (w Z : ℝ → ℝ) (j : ℕ) : ℝ :=
  (∫ s in a..b, w s * Z s ^ j) / (∫ s in a..b, w s) / (2*(j:ℝ)+1)

structure ArcData (a b T : ℝ) (w Z : ℝ → ℝ) : Prop where
  span : a < b
  weight : ContinuousOn w (Icc a b)
  argument : ContinuousOn Z (Icc a b)
  wpos : ∀ s ∈ Ioo a b, 0 < w s
  zpos : ∀ s ∈ Ioo a b, Z s ∈ Ioc 0 T

structure Positive (T : ℝ) (m : ℕ → ℝ) : Prop where
  normalize : m 0 = 1
  direct : ∀ r q, ∀ u : Vec q, u ≠ 0 → 0 < form m r u
  bounded : ∀ r q, ∀ u : Vec q, u ≠ 0 → 0 < form (slack T m) r u

variable {a b T : ℝ} {w Z : ℝ → ℝ} {q : ℕ} {u : Vec q}

theorem ArcData.mass (h : ArcData a b T w Z) : 0 < ∫ t in a..b, w t := by
  obtain ⟨s,hs⟩ := Set.nonempty_Ioo.mpr h.span
  exact integral_positive h.span h.weight (fun i hi => (h.wpos i hi).le) ⟨s,hs,h.wpos s hs⟩

theorem ArcData.weighted (h : ArcData a b T w Z) {f : ℝ → ℕ → ℝ}
    (hf : ∀ j, Continuous (fun z => f z j)) (r : ℕ)
    (hp : ∀ z ∈ Ioc 0 T, 0 < form (f z) r u) :
    0 < form (fun j => (∫ t in a..b, w t * f (Z t) j) / (∫ t in a..b, w t)) r u := by
  have hc (j : ℕ) : ContinuousOn (fun t => w t * f (Z t) j) (Icc a b) :=
    h.weight.mul ((hf j).comp_continuousOn h.argument)
  let A := ∫ t in a..b, w t
  have hd : 0 < A := h.mass
  have he (j : ℕ) : (∫ t in a..b, w t * f (Z t) j) / A =
      A⁻¹ * (∫ t in a..b, w t * f (Z t) j) := by ring
  change 0 < form (fun j => (∫ t in a..b, w t * f (Z t) j) / A) r u
  simp_rw [he]
  rw [form_scale,form_integral h.span hc]
  apply mul_pos (inv_pos.mpr hd)
  have hv (s : ℝ) (hs : s ∈ Ioo a b) : 0 < form (fun j => w s * f (Z s) j) r u := by
    rw [form_scale]
    exact mul_pos (h.wpos s hs) (hp _ (h.zpos s hs))
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr h.span
  refine integral_positive h.span ?_ (fun s hs => (hv s hs).le) ⟨t,ht,hv t ht⟩
  unfold form
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _
    fun j _ => (hc _).mul continuousOn_const

theorem data_integral (a b : ℝ) (w Z : ℝ → ℝ) (i : ℕ) :
    data a b w Z i = (∫ s in a..b, w s * single (Z s) i) / (∫ s in a..b, w s) := by
  simp only [data,single,← mul_div_assoc,intervalIntegral.integral_div]
  ring

theorem ArcData.slack_integral (h : ArcData a b T w Z) (i : ℕ) :
    slack T (data a b w Z) i =
      (∫ s in a..b, w s * slack T (single (Z s)) i) / (∫ s in a..b, w s) := by
  have hc (j : ℕ) : ContinuousOn (fun s => w s * single (Z s) j) (Icc a b) :=
    h.weight.mul ((h.argument.pow _).div_const _)
  have he (s : ℝ) : w s * slack T (single (Z s)) i =
      T * (w s * single (Z s) i) - w s * single (Z s) (i+1) := by unfold slack; ring
  simp_rw [he]
  have hT : ContinuousOn (fun s => T * (w s * single (Z s) i)) (Icc a b) :=
    continuousOn_const.mul (hc i)
  rw [intervalIntegral.integral_sub
    (hT.intervalIntegrable_of_Icc h.span.le)
    ((hc (i+1)).intervalIntegrable_of_Icc h.span.le),intervalIntegral.integral_const_mul,
    slack,data_integral,data_integral]
  ring

theorem ArcData.positive (h : ArcData a b T w Z) : Positive T (data a b w Z) := by
  constructor
  · simp [data,h.mass.ne']
  · intro r q u hu
    rw [show data a b w Z = _ from funext (data_integral a b w Z)]
    exact h.weighted (f := single) (fun _ => by unfold single; fun_prop) r
      (fun _ hz => single_pos hz.1 hu r)
  · intro r q u hu
    rw [show slack T (data a b w Z) = _ from funext h.slack_integral]
    exact h.weighted (f := fun z => slack T (single z)) (fun _ => by unfold slack single; fun_prop) r
      (fun _ hz => single_slack_pos hz hu r)

end Rotor.MMoment
