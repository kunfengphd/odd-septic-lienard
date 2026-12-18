import OddMain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! When the linearization is a focus or center, every positive peak
is realized by two transverse axis hits. The small-peak estimate follows
by measuring the angle only in the right half-plane. -/

open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.OddBarrier

variable {β : Law} {k r A : ℝ} {x y : ℝ → ℝ}

theorem angular_bound {u v z : ℝ} (hu : 0 < u) (hz : |z| ≤ k*u) (hk : 0 ≤ k) :
    1 / (1 + (v/u)^2) * ((-u*u - v*(v-z))/u^2) + (2-k)/2 ≤ 0 := by
  have h₁ : v*z ≤ |v| * (k*u) := by
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hz (abs_nonneg v)))
  have h₂ := mul_nonneg hk (sq_nonneg (u-|v|))
  rw [sub_sq,sq_abs] at h₂
  have H : 0 < u^2 + v^2 := by positivity
  have he : 1 / (1 + (v/u)^2) * ((-u*u - v*(v-z))/u^2) =
      (-u*u - v*(v-z))/(u^2+v^2) := by
    field_simp
  rw [he,← le_neg_iff_add_nonpos_right,div_le_iff₀ H]
  linarith only [h₁,h₂]

theorem Run.angle (h : Run β x y r) (hk : 0 ≤ k) (hk' : k < 2)
    (hf : ∀ z ∈ Icc 0 (x 0), |β z| ≤ k*z) : r ≤ Real.pi / ((2-k)/2) := by
  let g := fun s => Real.arctan (y s/x s) + ((2-k)/2)*s
  have dg (s : ℝ) (hs : s ∈ Icc 0 r) :
      HasDerivAt g (1 / (1 + (y s/x s)^2) *
        ((-x s*x s - y s*(y s-β (x s)))/x s^2) + (2-k)/2) s := by
    have hp := h.sol s hs
    simpa only [mul_one] using
      (hp.dy.fun_div hp.dx (h.pos s hs).ne').arctan.fun_add
        ((hasDerivAt_id' s).const_mul ((2-k)/2))
  have hm : AntitoneOn g (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun s hs => (dg s hs).continuousAt.continuousWithinAt)
    · exact fun s hs => (dg s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(dg s hs').deriv]
      exact angular_bound (h.pos s hs') (hf _ ⟨(h.pos s hs').le,h.le_peak hs'⟩) hk
  have he := hm (left_mem_Icc.mpr h.time) (right_mem_Icc.mpr h.time) h.time
  unfold g at he
  apply (le_div_iff₀ (half_pos (sub_pos.mpr hk'))).mpr
  linarith only [he,Real.arctan_lt_pi_div_two (y 0/x 0),Real.neg_pi_div_two_lt_arctan (y r/x r)]

theorem small_arrival (hA : 0 < A) (hk : 0 ≤ k) (hk' : k < 2)
    (hf : ∀ z ∈ Icc 0 A, |β z| ≤ k*z) : Arrives β A := by
  let M := -k*A-1
  let K := Icc 0 A ×ˢ Icc (M-A^2) (β A)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  apply finite_arrival (v := Real.pi / ((2-k)/2)) hK hA
  intro x y s h hx
  have hm (z) (hz : z ∈ Icc 0 (x 0)) : M + 1 ≤ β z := by
    rw [hx] at hz
    unfold M
    linarith only [(abs_le.mp (hf z hz)).1,mul_le_mul_of_nonneg_left hz.2 hk]
  have hb := h.bounds hm
  rw [h.turn,hx] at hb
  exact ⟨hb,h.angle hk hk' (by rw [hx]; exact hf)⟩

end Rotor.OddBarrier

namespace Rotor.OddOrbit
open OddRoots

variable {μ : Model} {t : ℝ}

theorem R_continuous (l : AnalyticFlow.Tail) : Continuous (OddRoots.R l) := by
  induction l with
  | nil => exact continuous_const
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    exact (continuous_const.mul (continuous_id.pow _)).add ih

theorem R_zero {l : AnalyticFlow.Tail} (hl : High l) : OddRoots.R l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    have h : 3 ≤ j := hl (j,d) (by simp)
    have H : High l := fun jd hj => hl jd (List.mem_cons_of_mem _ hj)
    rw [OddRoots.R,ih H,zero_pow (by omega : j ≠ 0),mul_zero,add_zero]

/-- In the focus range the natural height domain is the full positive ray. -/
theorem live_focus (hl : High μ.tail) (hc : |μ.ε * μ.c| < 2) (ht : 0 < t) :
    live μ t := by
  obtain ⟨k,hk,hk'⟩ := exists_between hc
  have hk₀ := (abs_nonneg _).trans hk.le
  let g := fun x : ℝ =>
    μ.ε * (OddRoots.R μ.tail (x^2) + μ.a*x^4 + μ.b*x^2 + μ.c)
  have h : Continuous g := by
    have hR := R_continuous μ.tail
    unfold g
    fun_prop
  have h₀ : |g 0| < k := by simpa [g,R_zero hl] using hk
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff.mp
    (h.abs.continuousAt.eventually (gt_mem_nhds h₀))
  have hf (z : ℝ) (hz : z ∈ Icc 0 (d/2)) : |law μ z| ≤ k*z := by
    have hz' : dist z 0 < d := by rw [Real.dist_eq,sub_zero,abs_of_nonneg hz.1]; linarith [hz.2]
    have he : law μ z = g z * z := by
      change force μ z = _
      rw [force_factored]
      unfold g
      ring
    rw [he,abs_mul,abs_of_nonneg hz.1]
    exact mul_le_mul_of_nonneg_right (hh hz').le hz.1
  have h₁ := OddBarrier.small_arrival (half_pos hd) hk₀ hk' hf
  have h₂ := OddBarrier.small_arrival (β := -(law μ)) (half_pos hd) hk₀ hk'
    (fun z hz => by simpa using hf z hz)
  let v := (d/2)^2/2
  have hv : 0 < v := by unfold v; positivity
  have hs : Real.sqrt (2*v) = d/2 := by
    rw [show 2*v = (d/2)^2 by unfold v;ring,Real.sqrt_sq (half_pos hd).le]
  have hv' : live μ v := live_of_shots hv (by rw [hs]; exact h₁) (by rw [hs]; exact h₂)
  rcases lt_or_ge v t with hvt|hvt
  · exact hv'.higher hvt
  have hx := Real.sqrt_pos.mpr (mul_pos two_pos ht)
  have he := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvt two_pos.le)).trans_eq hs
  have hf' := fun z (hz : z ∈ Icc 0 (Real.sqrt (2*t))) =>
    hf z (Icc_subset_Icc le_rfl he hz)
  exact live_of_shots ht (OddBarrier.small_arrival hx hk₀ hk' hf')
    (OddBarrier.small_arrival hx hk₀ hk' (fun z hz => by simpa using hf' z hz))

theorem live_of_small (h : Admissible μ) (hc : |μ.ε * μ.c| < 1) (ht : 0 < t) : live μ t :=
  live_focus h.1 (hc.trans one_lt_two) ht

theorem live_of_zero (h : Admissible μ) (hc : μ.c = 0) (ht : 0 < t) : live μ t :=
  live_focus h.1 (by simp [hc]) ht

end Rotor.OddOrbit
end
