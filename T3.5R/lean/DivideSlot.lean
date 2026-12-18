import VarEnergy
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Division by a coordinate in a convergent real power series.
The coefficient of degree n is a sum of n+1 multilinear maps. -/
open Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace Rotor.Divide

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
abbrev Space (P : Type) := ℝ × P

def clearFirst : Space P →L[ℝ] Space P :=
  (0 : Space P →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ P)

def cut (m : ℕ) (i : ℕ) : Space P →L[ℝ] Space P :=
  if i < m then clearFirst else ContinuousLinearMap.id ℝ _

theorem cut_le (m i : ℕ) : ‖cut (P := P) m i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp only [one_mul,cut]
  split
  · change ‖((0,x.2) : ℝ × P)‖ ≤ ‖x‖
    simp only [Prod.norm_def,norm_zero]
    exact max_le_max (norm_nonneg _) le_rfl
  · exact le_rfl

def slot (f : Space P [×n+1]→L[ℝ] ℝ) (i : Fin (n+1)) :
    Space P [×n]→L[ℝ] ℝ :=
  (f.curryMid i (1,0)).compContinuousLinearMap fun j => cut i.val (i.succAbove j).val

theorem slot_le (f : Space P [×n+1]→L[ℝ] ℝ) (i : Fin (n+1)) : ‖slot f i‖ ≤ ‖f‖ := by
  refine ((f.curryMid i (1,0)).norm_compContinuousLinearMap_le _).trans ?_
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  · simpa [Prod.norm_def] using (f.curryMid i).le_opNorm ((1,0) : Space P)
  · exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => cut_le _ _)

def step (f : Space P [×n+1]→L[ℝ] ℝ) (x : Space P) (m : ℕ) : ℝ :=
  f fun i => (cut m i.val) x

theorem step_sub (f : Space P [×n+1]→L[ℝ] ℝ) (x : Space P) (i : Fin (n+1)) :
    step f x i.val - step f x (i.val+1) = x.1 * slot f i (fun _ => x) := by
  let v := fun j : Fin n => (cut i.val (i.succAbove j).val) x
  have h₁ : step f x i.val = f.curryMid i x v := by
    rw [ContinuousMultilinearMap.curryMid_apply]
    apply congrArg f
    funext j
    induction j using i.succAboveCases
    · simp [cut]
    · simp [v]
  have h₂ : step f x (i.val+1) = f.curryMid i (0,x.2) v := by
    rw [ContinuousMultilinearMap.curryMid_apply]
    apply congrArg f
    funext j
    induction j using i.succAboveCases
    · simp [cut,clearFirst]
    · rename_i j
      have hne : (i.succAbove j).val ≠ i.val := fun he => i.succAbove_ne j (Fin.ext he)
      simp [v,cut,show (i.succAbove j).val < i.val + 1 ↔
        (i.succAbove j).val < i.val by omega]
  have h₃ : x - ((0,x.2) : Space P) = x.1 • ((1,0) : Space P) := by ext <;> simp
  have he := congrArg (fun y => f.curryMid i y v) h₃
  rw [h₁,h₂]
  simpa only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul] using! he

def quotient (p : FormalMultilinearSeries ℝ (Space P) ℝ) :
    FormalMultilinearSeries ℝ (Space P) ℝ :=
  fun n => ∑ i : Fin (n+1), slot (p (n+1)) i

theorem telescope (p : FormalMultilinearSeries ℝ (Space P) ℝ) (x : Space P) (n : ℕ) :
    p (n+1) (fun _ => x) - p (n+1) (fun _ => (0,x.2)) =
      x.1 * quotient p n (fun _ => x) := by
  let f := p (n+1)
  have he := Finset.sum_range_sub' (step f x) (n+1)
  rw [← Fin.sum_univ_eq_sum_range] at he
  have h₀ : step f x 0 = f (fun _ => x) := by simp [step,cut]
  have h₁ : step f x (n+1) = f (fun _ => (0,x.2)) := by
    unfold step
    apply congrArg f
    funext i
    simp [cut,i.isLt,clearFirst]
  rw [h₀,h₁] at he
  rw [← he,quotient,sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => step_sub f x i

theorem positive (p : FormalMultilinearSeries ℝ (Space P) ℝ) (h : 0 < p.radius) :
    0 < (quotient p).radius := by
  obtain ⟨C,r,hC,hr,hb⟩ := p.le_mul_pow_of_radius_pos h
  let a : ℝ≥0 := ⟨(2*r)⁻¹,by positivity⟩
  have hpos : 0 < a := by change 0 < (2*r)⁻¹; positivity
  refine (ENNReal.coe_pos.mpr hpos).trans_le ((quotient p).le_radius_of_bound (C*r) ?_)
  intro n
  have hn : ‖quotient p n‖ ≤ ((n:ℝ)+1)*‖p (n+1)‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => slot_le (p (n+1)) i)).trans ?_)
    simp
  have hh : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  calc
    _ ≤ (2:ℝ)^n * (C*r^(n+1)) * ((2*r)⁻¹)^n :=
      mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul hh (hb _) (norm_nonneg _) (by positivity)))
        (by positivity)
    _ = C*r := by
      rw [pow_succ,inv_pow,mul_pow]
      field_simp

end Rotor.Divide
end
