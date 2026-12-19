import SyncExampleFree
import JoinAll
import SkewExtraResult

/-! Supplementary consequences for the two-mode example.
The statements about uniqueness concern only nonnegative times.
The arc checks below use the same summaries as `Rotor.Join.all_verified`. -/

open Real Set MeasureTheory Filter
noncomputable section
namespace Rotor.Supplement
open Trap

variable {a b c B : ℝ} {f g : ℝ → ℝ}

/-- No restriction on the post-impact velocity is needed for well-posedness. -/
theorem forward (par : Calibration a b c B) (hf : Load f) (hg : Load g) (v : ℝ) :
    ∃ x p w y, Physical a b c f g v x p w y ∧
      ∀ X P W Y, Physical a b c f g v X P W Y → ∀ t ≥ 0,
        x t = X t ∧ p t = P t ∧ w t = W t ∧ y t = Y t := by
  obtain ⟨x,p,w,y,h⟩ := has_physical par.box hf hg v
  exact ⟨x,p,w,y,h,fun _ _ _ _ k _ ht => h.unique k hf hg ht⟩

/-- The same assertion for the translated initial data and the total forces. -/
theorem forward_sync (par : Calibration a b c B) (hf : Load f) (hg : Load g) (A φ v : ℝ) :
    ∃ x p w y, Sync.Physical A φ a b c (Sync.first A φ f) (Sync.second A φ g) v x p w y ∧
      ∀ X P W Y, Sync.Physical A φ a b c (Sync.first A φ f) (Sync.second A φ g) v X P W Y →
        ∀ t ≥ 0, x t = X t ∧ p t = P t ∧ w t = W t ∧ y t = Y t := by
  obtain ⟨x,p,w,y,h⟩ := has_physical par.box hf hg v
  have j := Sync.restore_sync A φ h
  exact ⟨_,_,_,_,j,fun _ _ _ _ k _ ht => Sync.unique hf hg j k ht⟩

/-- Modal and time scales, the projected unbalance budget in nm,
and the first-mode force coefficient in the matched example. -/
theorem scales :
    (8000/60:ℝ)/50 = 8/3 ∧ (175/50:ℝ)^2 = 12.25 ∧
    20*(100*π)/1000 = 2*π ∧ (8000/60:ℝ)*0.15 = 20 ∧
    1000*20*(0.0025:ℝ)/(8/3)^2 = 7.03125 ∧
    (0.015:ℝ)*(8/3)*(3/40) = 0.003 ∧
    36*35.2/(100*π) < 5 ∧ 35.2/(100*π) < 0.15 := by
  refine ⟨by norm_num,by norm_num,by ring,by norm_num,by norm_num,by norm_num,?_,?_⟩
  all_goals
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Real.pi_gt_d2]

theorem harmonic_loads (φ : ℝ) :
    Load (fun t => 0.0025*cos (Sync.angle φ t)) ∧
    Load (fun t => 0.0025*sin (Sync.angle φ t)) := by
  refine ⟨⟨?_,Eventually.of_forall fun t => ?_⟩,⟨?_,Eventually.of_forall fun t => ?_⟩⟩
  · apply Continuous.measurable
    unfold Sync.angle
    fun_prop
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 0.0025)]
    exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)
  · apply Continuous.measurable
    unfold Sync.angle
    fun_prop
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 0.0025)]
    exact mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)

def nominal (b : ℝ) := damp (-6.890625) b 0.05

theorem damping_data (x : ℝ) :
    nominal 12 x - nominal 10.954931640625 x = 0.045*(12-10.954931640625)*x^2 ∧
    nominal 12 0 = nominal 10.954931640625 0 ∧
    (20:ℝ)*1.5 = 30 ∧ nominal 12 1.5 < 0 ∧ nominal 10.954931640625 1.5 < 0 := by
  unfold nominal damp
  exact ⟨by ring,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem aux_bound {w y q : ℝ} (hq : |q| ≤ 0.0475) :
    auxRate w y q ≤ -0.35*auxE w y + 0.095*√(auxE w y) := by
  have h₁ : |y+0.175*w| ≤ √(auxE w y) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    unfold auxE
    exact le_add_of_nonneg_right (by positivity)
  have h₂ := mul_le_mul hq h₁ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₂
  unfold auxRate
  linarith [(le_abs_self _).trans h₂]

theorem second_speed {w y : ℝ} (he : auxE w y ≤ 0.0784) : |y| < 0.3 := by
  unfold auxE at he
  have hw : |w| ≤ 0.081 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (w-0.081),sq_nonneg (w+0.081),
      sq_nonneg (y+0.175*w)]
  have hz : |y+0.175*w| ≤ 0.28 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg w,sq_nonneg (y+0.175*w-0.28),
      sq_nonneg (y+0.175*w+0.28)]
  rw [abs_le] at hw hz
  rw [abs_lt]
  constructor <;> linarith

/-- At a fixed time, subtract the two first-mode accelerations,
including the same prescribed forcing F in both equations. -/
theorem translated (D : ℝ → ℝ) (X V H F u p y δ : ℝ) :
    (-(X+u)-D (X+u)*(V+p)+0.015*(H+y)+(F+δ)) - (-X-D X*V+0.015*H+F) =
    -u-(D (X+u)*p+(D (X+u)-D X)*V)+0.015*y+δ := by ring

/-- First variation of the translated damping along any displacement/velocity increment. -/
theorem first_variation (a b c X V u p : ℝ) :
    HasDerivAt (fun r : ℝ => damp a b c (X+r*u)*(V+r*p)-damp a b c X*V)
      (damp a b c X*p+deriv (damp a b c) X*V*u) 0 := by
  have hd : Differentiable ℝ (damp a b c) := by unfold damp; fun_prop
  have hx := (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add X)
  have hv := (((hasDerivAt_id' (0:ℝ)).mul_const p).const_add V)
  have hx' := ((hd (X+0*u)).hasDerivAt.comp 0 hx)
  convert (hx'.mul hv).sub_const (damp a b c X*V) using 1 <;>
    first | rfl | (simp only [Function.comp_apply,zero_mul,add_zero,one_mul]; ring)

open Cert Cert.Log

def summaries (m : Model) : List Summary := (records.map Prod.fst).filter fun s => s.m == m

/-- The signed target of each arc is the signed start of its successor.
The last entry repeats the terminal radius. -/
def linked (j : ℕ) (src dst : ℤ) : List Summary → Bool
  | [] => false
  | [s] => decide (s.index = j ∧ s.src = src ∧ s.src = dst ∧ s.dst = dst)
  | s::r::tail => decide (s.index = j ∧ s.src = src) && linked (j+1) s.dst dst (r::tail)

def rowData (m : Model) (n steps : ℕ) (src dst : ℤ) : Bool :=
  let row := summaries m
  decide (row.length = n ∧ (row.map Summary.count).sum = steps) && linked 1 src dst row

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
theorem row_totals :
    rowData .outerA 1 203 220000000 220000000 = true ∧
    rowData .lowerA 15 3022 (-188000000) (-210000000) = true ∧
    rowData .smallA 35 7061 175800000 50000000 = true ∧
    rowData .smallB 25 5051 220000000 50000000 = true := by decide +kernel

/-- Signed margins exceed 60 units of 10⁻⁸. A lower arc uses the
negative of the lower bound on its positive stopping radius. -/
theorem stop_margin (a : Summary × List ℕ) (ha : a ∈ records) :
    a.1.turn.hi * E8 + 60*S < a.1.dst*S := by
  have h : records.all (fun p => decide (p.1.turn.hi * E8 + 60*S < p.1.dst*S)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

theorem smallA_example {v r : ℝ} (hv : s_smallA_01.axisVel.covers v)
    (hr : s_smallA_01.stopRad.covers r) :
    1.75996 < v ∧ r < 1.75685 ∧ 11.05 < 2*π*v ∧ r < 1.7569 := by
  have h₁ : 175996*S < 100000*s_smallA_01.axisVel.lo := by decide +kernel
  have h₂ : 100000*s_smallA_01.stopRad.hi < 175685*S := by decide +kernel
  have h₃ : 1.75996 < v := by
    apply lt_of_mul_lt_mul_right _ Spos'.le
    have l : (s_smallA_01.axisVel.lo:ℝ) ≤ v*S := hv.1
    have : 175996*(S:ℝ) < 100000*s_smallA_01.axisVel.lo := by exact_mod_cast h₁
    linarith
  have h₄ : r < 1.75685 := by
    apply lt_of_mul_lt_mul_right _ Spos'.le
    have l : r*S ≤ (s_smallA_01.stopRad.hi:ℝ) := hr.2
    have : 100000*(s_smallA_01.stopRad.hi:ℝ) < 175685*S := by exact_mod_cast h₂
    linarith
  exact ⟨h₃,h₄,by linarith [mul_lt_mul_of_pos_right Real.pi_gt_d2 (show 0 < v by linarith)],
    by linarith⟩

/-- Friction enters only the first-mode acceleration. Its differential
at the zero state depends on c alone. -/
theorem rest_friction (a b c u p : ℝ) :
    HasDerivAt (fun r : ℝ => damp a b c (r*u)*(r*p)) (0.015*c*p) 0 := by
  simpa [damp] using first_variation a b c 0 0 u p

/-- The two nominal calibrations at the impact speed in the introduction. -/
theorem nominal_contrast {v : ℝ} (hv : 2*π*|v| = 12) (hf : Load f) (hg : Load g) :
    Response (-6.890625) 10.954931640625 0.05 f g v (fun m => 42 ≤ m ∧ m ≤ 44) ∧
    Response (-6.890625) 12 0.05 f g v (fun m => m ≤ 10) := by
  have A : Calibration (-6.890625) 10.954931640625 0.05 10.954931640625 := by
    constructor <;> norm_num
  have B' : Calibration (-6.890625) 12 0.05 12 := by constructor <;> norm_num
  refine ⟨((Join.verified _ _ _ f g v hf hg).1 A).2 ?_,
    (Join.verified _ _ _ f g v hf hg).2 B' ?_⟩
  · norm_num [Shock, hv]
  · norm_num [Set.mem_Icc, hv]

theorem first_energy {x v : ℝ → ℝ} {t D u : ℝ} (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-x t-D*v t+u) t) :
    HasDerivAt (fun s => x s ^ 2 + v s ^ 2) (-2*D*v t ^ 2 + 2*u*v t) t := by
  apply ((hx.pow 2).add (hv.pow 2)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Dividing by p+P gives the stated identity even at joint rest,
where Lean evaluates the ratio as zero. -/
theorem difference_law {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (D g U u : ℝ) :
    2*p*((-D*p-u)-(-g*P-U)) + (2*D*p/(p+P))*(p^2-P^2) =
      2*p*((g-D)*P+U-u) := by
  by_cases h : p+P = 0
  · rw [show p = 0 by linarith]
    ring
  field_simp
  ring

theorem strip_polynomials (p : Box a b c) {x : ℝ} (hx : x^2 ≤ 4.84) :
    (x^2-3)^2*(7*x^2+7.495)+14.77*x^2-67.415 ≤ damp a b c x/0.015 ∧
    damp a b c x/0.015 ≤ -0.52*(x^2)^2+36.03*x^2+0.06 ∧
    0.04+x^2*(32.8-34.505*x^2) ≤ damp a b c x/0.015 := by
  have ha := mul_le_mul_of_nonneg_right p.ha (show 0 ≤ x^4 by positivity)
  have hb := mul_le_mul_of_nonneg_right p.hb (sq_nonneg x)
  rw [show damp a b c x/0.015 = 7*x^6 + 5*a*x^4 + 3*b*x^2 + c by unfold damp; ring]
  refine ⟨?_,?_,?_⟩
  · linarith only [ha,hb,p.hc,sq_nonneg x]
  · linarith only [p.hc',mul_le_mul_of_nonneg_right p.ha' (show 0 ≤ x^4 by positivity),
      mul_le_mul_of_nonneg_right p.hb' (sq_nonneg x),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ x^4 by positivity)]
  · linarith only [ha,hb,p.hc,sq_nonneg x,show 0 ≤ x^6 by positivity]

theorem positive_strip (p : Box a b c) {x : ℝ} (hx : x^2 ≤ 0.25) : 0 < damp a b c x := by
  have hl := (strip_polynomials p (x := x) (by linarith)).2.2
  have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 32.8-34.505*x^2 by linarith)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.015)] at hl
  linarith

/-- The two decimal polynomial bounds for the clock, with the paper's
choice of capture radius squared. -/
theorem clock_small {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 0.2) {x : ℝ}
    (he : 0.23 ≤ x^2+p^2) :
    0 < 7.34*p^3+2.0063*p^2-1.0032*p+0.113976 ∧
    7.34*p^3+2.0063*p^2-1.0032*p+0.113976 ≤
      (5*p-1)*(p+0.3)^2 + 0.9*(p*(p+0.3)+x^2-(2.6*p+0.007)*|x|) := by
  constructor
  · linarith only [mul_nonneg (show 0 ≤ p+0.2 by linarith) (sq_nonneg (p-0.1)),
      sq_nonneg (p-0.195),sq_nonneg (p-0.196)]
  have h : |x| ≤ x^2+0.25 := by linarith [sq_nonneg (|x|-0.5),sq_abs x]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 2.6*p+0.007 by linarith),
    mul_nonneg (show 0 ≤ 1-(2.6*p+0.007) by linarith) (sub_nonneg.mpr he)]

theorem clock_large {p : ℝ} (hp : 0.2 ≤ p) (x : ℝ) :
    0 < 5*p^3+1.379*p^2+0.11181*p-0.090011025 ∧
    5*p^3+1.379*p^2+0.11181*p-0.090011025 ≤
      (5*p-1)*(p+0.3)^2 + 0.9*(p*(p+0.3)+x^2-(2.6*p+0.007)*|x|) := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg p),sq_nonneg (p-0.2),hp]
  linarith only [sq_nonneg (|x|-(2.6*p+0.007)/2),sq_abs x]

theorem B_strict (p : Calibration a b c 12) : a^2/4 < b := by
  have ha : a^2 ≤ (6.901:ℝ)^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr
      (abs_le.mpr ⟨p.box.ha,by linarith [p.box.ha']⟩)
  linarith [abs_le.mp p.hb]

/-- The intermediate pointwise inequality in the unforced decay proof. -/
theorem decay_estimate {q K : ℝ} (hq : 0.0006 ≤ q) (hu : q ≤ K) (x y w z : ℝ) :
    let N := Skew.weight K
    let bound := (3+2*0.015^2-2*(N-K)*q)*x^2 - (1-1/12.25)*z^2 +
      (2*12.25+1+2*0.35^2+2*0.015^2-2*N*0.35)*w^2
    Skew.R K q x y w z + Skew.V x y w z ≤ bound ∧ bound ≤ 0 := by
  have h₁ : 0 ≤ q := by linarith
  have h₂ : 0 ≤ K := h₁.trans hu
  have h₃ := mul_le_mul_of_nonneg_right hu (mul_nonneg h₁ (sq_nonneg x))
  have h₄ := mul_le_mul_of_nonneg_right hq (sq_nonneg x)
  dsimp only
  unfold Skew.R Skew.weight Skew.V Skew.D
  constructor
  · linarith only [sq_nonneg (y-q*x+0.015*w),sq_nonneg (q*x+0.015*w),
      sq_nonneg (z-0.35*w-0.015*x),sq_nonneg (0.35*w-0.015*x),h₃]
  linarith only [h₄,mul_nonneg h₂ (mul_nonneg h₁ (sq_nonneg x)),
    mul_nonneg h₂ (sq_nonneg w),sq_nonneg x,sq_nonneg w,sq_nonneg z]

end Rotor.Supplement
end

#print axioms Rotor.Supplement.forward
#print axioms Rotor.Supplement.forward_sync
#print axioms Rotor.Supplement.scales
#print axioms Rotor.Supplement.harmonic_loads
#print axioms Rotor.Supplement.damping_data
#print axioms Rotor.Supplement.aux_bound
#print axioms Rotor.Supplement.second_speed
#print axioms Rotor.Supplement.translated
#print axioms Rotor.Supplement.first_variation
#print axioms Rotor.Supplement.row_totals
#print axioms Rotor.Supplement.stop_margin
#print axioms Rotor.Supplement.smallA_example
#print axioms Rotor.Supplement.rest_friction
#print axioms Rotor.Supplement.nominal_contrast
#print axioms Rotor.Supplement.first_energy
#print axioms Rotor.Supplement.difference_law
#print axioms Rotor.Supplement.strip_polynomials
#print axioms Rotor.Supplement.positive_strip
#print axioms Rotor.Supplement.clock_small
#print axioms Rotor.Supplement.clock_large
#print axioms Rotor.Supplement.B_strict
#print axioms Rotor.Supplement.decay_estimate
