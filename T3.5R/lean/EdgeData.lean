import DFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Local data for an edge at which a nonzero analytic profile joins
a zero branch. The index k is n-2 in the application to odd tails. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Edge

structure Data (k : ℕ) (d : ℝ) (f B : ℝ → ℝ) : Prop where
  order : 0 < k
  scale : 0 < d
  analytic : AnalyticAt ℝ f 0
  positive : 0 < f 0
  right : ∀ᶠ a in 𝓝[≥] (0:ℝ), B a = 0
  left : ∀ᶠ ρ in 𝓝[>] (0:ℝ), B (-(d*ρ^k)) = d*ρ^(k+1)*f ρ

def coordinate (k : ℕ) (d a : ℝ) := (max (-a/d) 0)^((k:ℝ)⁻¹)
def axis (k : ℕ) (d ρ : ℝ) := -(d*ρ^k)
def model (k : ℕ) (d : ℝ) (f : ℝ → ℝ) (ρ : ℝ) := d*ρ^(k+1)*f ρ
def slope (k : ℕ) (f : ℝ → ℝ) (ρ : ℝ) :=
  -(((k:ℝ)+1)*f ρ + ρ*deriv f ρ) / (k:ℝ)
def response (k : ℕ) (f : ℝ → ℝ) (ρ : ℝ) := ρ * slope k f ρ

variable {k : ℕ} {a d ρ : ℝ} {f B : ℝ → ℝ}

theorem coordinate_cont (hk : 0 < k) (d : ℝ) : Continuous (coordinate k d) := by
  have h : 0 ≤ (k:ℝ)⁻¹ := by positivity
  unfold coordinate
  fun_prop

theorem coordinate_off (hk : 0 < k) (hd : 0 < d) (ha : 0 ≤ a) :
    coordinate k d a = 0 := by
  unfold coordinate
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hd.le)]
  exact Real.zero_rpow (by positivity)

theorem coordinate_on (k : ℕ) (hd : 0 < d) (ha : a < 0) :
    0 < coordinate k d a :=
  Real.rpow_pos_of_pos ((div_pos (neg_pos.mpr ha) hd).trans_le (le_max_left _ _)) _

theorem coordinate_inv (hk : 0 < k) (hd : 0 < d) (hρ : 0 ≤ ρ) :
    coordinate k d (axis k d ρ) = ρ := by
  unfold coordinate axis
  rw [neg_neg,mul_div_cancel_left₀ _ hd.ne',max_eq_left (pow_nonneg hρ _),
    Real.pow_rpow_inv_natCast hρ hk.ne']

theorem axis_inv (hk : 0 < k) (hd : 0 < d) (ha : a < 0) :
    axis k d (coordinate k d a) = a := by
  unfold coordinate axis
  rw [max_eq_left (div_pos (neg_pos.mpr ha) hd).le,
    Real.rpow_inv_natCast_pow (div_pos (neg_pos.mpr ha) hd).le hk.ne',
    mul_div_cancel₀ _ hd.ne',neg_neg]

theorem coordinate_limit (hk : 0 < k) (hd : 0 < d) :
    Tendsto (coordinate k d) (𝓝 0) (𝓝 0) := by
  simpa only [coordinate_off hk hd le_rfl] using (coordinate_cont hk d).tendsto 0

theorem axis_limit (hk : 0 < k) (d : ℝ) : Tendsto (axis k d) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (axis k d) := by unfold axis; fun_prop
  simpa only [axis,zero_pow hk.ne',mul_zero,neg_zero] using hc.tendsto 0

theorem Data.zero (h : Data k d f B) : B 0 = 0 :=
  h.right.self_of_nhdsWithin self_mem_Ici

theorem Data.local_model (h : Data k d f B) :
    ∀ᶠ a in 𝓝 0, B a = model k d f (coordinate k d a) := by
  filter_upwards [eventually_nhdsWithin_iff.mp h.right,
    (coordinate_limit h.order h.scale).eventually (eventually_nhdsWithin_iff.mp h.left)]
    with a hr hl
  rcases le_or_gt 0 a with ha|ha
  · rw [hr ha,coordinate_off h.order h.scale ha]
    simp [model]
  have hv : B (axis k d (coordinate k d a)) = model k d f (coordinate k d a) :=
    hl (coordinate_on k h.scale ha)
  rwa [axis_inv h.order h.scale ha] at hv

theorem Data.local_slope (h : Data k d f B) :
    ∀ᶠ a in 𝓝 0, B a = a * (-(coordinate k d a * f (coordinate k d a))) := by
  filter_upwards [h.local_model] with a ha
  rw [ha]
  rcases le_or_gt 0 a with hr|hr
  · rw [coordinate_off h.order h.scale hr]
    simp [model]
  have he := axis_inv h.order h.scale hr
  unfold axis at he
  unfold model
  rw [pow_succ]
  linear_combination (coordinate k d a * f (coordinate k d a)) * (-he)

theorem Data.deriv_zero (h : Data k d f B) : HasDerivAt B 0 0 := by
  have hr := coordinate_limit h.order h.scale
  have ht := (hr.mul (h.analytic.continuousAt.tendsto.comp hr)).neg
  rw [zero_mul,neg_zero] at ht
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nhdsWithin_le_nhds h.local_slope,self_mem_nhdsWithin] with a ha hn
  have hn' : a ≠ 0 := hn
  simp only [zero_add,h.zero,sub_zero,ha,smul_eq_mul,inv_mul_cancel_left₀ hn',
    Function.comp_apply]

end Rotor.Edge
end
