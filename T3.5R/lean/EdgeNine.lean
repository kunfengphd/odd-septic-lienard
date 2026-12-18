import DTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Ninth-degree example. The complete upper bound is obtained from
an explicit global minimizer of the cubic z³−Az, for every ε>0. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Ninth
open OddOrbit DGlobal

def tail : AnalyticFlow.Tail := [(4,1)]

theorem third (z : ℝ) : OddJet.P₃ tail z = 216*z := by
  have h : OddJet.T tail = fun x : ℝ => 9*x^4 := by
    funext x
    norm_num [tail,OddJet.T]
  have h₁ : deriv (OddJet.T tail) = fun x => 36*x^3 := by
    rw [h]
    funext x
    exact (((hasDerivAt_id' x).pow 4).const_mul 9).deriv.trans (by norm_num; ring)
  have h₂ : deriv (deriv (OddJet.T tail)) = fun x => 108*x^2 := by
    rw [h₁]
    funext x
    exact (((hasDerivAt_id' x).pow 3).const_mul 36).deriv.trans (by norm_num; ring)
  unfold OddJet.P₃
  rw [h₂]
  exact (((hasDerivAt_id' z).pow 2).const_mul 108).deriv.trans (by norm_num; ring)

def system {ε : ℝ} (he : 0 < ε) (a b c : ℝ) : Model :=
  ⟨tail,ε,a,b,c,he,fun z hz => by rw [third]; positivity⟩

variable {ε A b c C γ : ℝ} {μ : Model}

theorem coefficients (he : 0 < ε) (a b c : ℝ) : coeff (system he a b c) :=
  ⟨4,1,[],rfl,by decide,one_ne_zero,by simp⟩

theorem polynomial (he : 0 < ε) (A b c x : ℝ) :
    force (system he (-A) b c) x = ε * (x^9 - A*x^5 + b*x^3 + c*x) := by
  simp only [force,AnalyticFlow.friction,AnalyticFlow.high,knobs,system,tail]
  ring

theorem cubic (he : 0 < ε) (A b c z : ℝ) :
    HB (system he (-A) b c) z = z^3 - A*z := by
  norm_num [HB,system,tail,polyB]
  ring

def criticalPoint (A : ℝ) := Real.sqrt A / Real.sqrt 3
def ceiling (A : ℝ) := 2/(3*Real.sqrt 3) * A^((3:ℝ)/2)
def constant : ℝ := (5:ℝ)/9 * Real.sqrt (80/189)

theorem cubed (hA : 0 ≤ A) : A^((3:ℝ)/2) = (Real.sqrt A)^3 := by
  rw [show (3:ℝ)/2 = (1/2:ℝ)*↑(3:ℕ) by norm_num,Real.rpow_mul hA,
    Real.rpow_natCast,Real.sqrt_eq_rpow]

theorem point_sq (hA : 0 ≤ A) : 3*(criticalPoint A)^2 = A := by
  unfold criticalPoint
  rw [div_pow,Real.sq_sqrt hA,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem ceiling_eq (hA : 0 ≤ A) : ceiling A = 2*(criticalPoint A)^3 := by
  unfold ceiling criticalPoint
  rw [cubed hA,div_pow,pow_succ (Real.sqrt 3) 2,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem factor_cubic (hA : 0 ≤ A) (z : ℝ) :
    z^3 - A*z + ceiling A =
      (z - criticalPoint A)^2 * (z + 2*criticalPoint A) := by
  rw [ceiling_eq hA]
  linear_combination z * point_sq hA

theorem minimum (he : 0 < ε) (hA : 0 < A) (b c : ℝ) :
    HB (system he (-A) b c) (criticalPoint A) = -ceiling A ∧
    ∀ z ≥ 0, -ceiling A ≤ HB (system he (-A) b c) z := by
  constructor
  · rw [cubic]
    have hf := factor_cubic hA.le (criticalPoint A)
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul] at hf
    linarith
  intro z hz
  rw [cubic]
  have hv : 0 ≤ z^3 - A*z + ceiling A := by
    rw [factor_cubic hA.le]
    unfold criticalPoint
    positivity
  linarith

theorem frontier_bound {B : ℝ} (he : 0 < ε) (hA : 0 < A)
    (hf : Frontier (system he (-A) b c) B) : 0 < B ∧ B < ceiling A := by
  obtain ⟨hp,⟨z,hz,_,hb⟩,_⟩ := hf.negative (neg_neg_of_pos hA)
  exact ⟨hp,hb.trans_le (by linarith [(minimum he hA b c).2 z hz])⟩

theorem explicit_bound (he : 0 < ε) (hA : 0 < A) (b c : ℝ) :
    ∃! B, Frontier (system he (-A) b c) B ∧
      0 < B ∧ B < 2/(3*Real.sqrt 3)*A^((3:ℝ)/2) := by
  obtain ⟨B,hB,huniq⟩ := (coefficients he (-A) b c).exists_frontier
  exact ⟨B,⟨hB,frontier_bound he hA hB⟩,fun _ hv => huniq _ hv.1⟩

end Rotor.Ninth
end
