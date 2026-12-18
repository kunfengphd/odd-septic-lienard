import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Moment forms. The interval representation comes with an extra
uniform variable so support of the moment measure is not postulated. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.MMoment

abbrev Vec (q : ℕ) := Fin (q+1) → ℝ
def slack (T : ℝ) (m : ℕ → ℝ) (i : ℕ) : ℝ := T*m i - m (i+1)
def hankel (m : ℕ → ℝ) (r q : ℕ) : Matrix (Fin (q+1)) (Fin (q+1)) ℝ :=
  Matrix.of fun i j => m (r+i.val+j.val)
def form (m : ℕ → ℝ) (r : ℕ) {q : ℕ} (u : Vec q) : ℝ :=
  ∑ i, ∑ j, m (r+i.val+j.val) * (u i*u j)
def value {q : ℕ} (u : Vec q) (y : ℝ) := ∑ i, u i * y ^ i.val

variable {m : ℕ → ℝ} {q r : ℕ} {u : Vec q} {a b z T : ℝ}

theorem form_posDef (h : ∀ u : Vec q, u ≠ 0 → 0 < form m r u) :
    (hankel m r q).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [hankel,Matrix.conjTranspose_apply,Matrix.of_apply,star_trivial]
    congr 1
    omega
  intro x hx
  convert! h x hx using 1
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,hankel,
    Matrix.of_apply,form,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_power (r : ℕ) (u : Vec q) (x c : ℝ) :
    form (fun i => c*x^i) r u = c*x^r*(value u x)^2 := by
  simp only [form,value,sq,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_scale (m : ℕ → ℝ) (r : ℕ) (u : Vec q) (c : ℝ) :
    form (fun i => c * m i) r u = c * form m r u := by
  simp only [form,Finset.mul_sum,mul_assoc]

theorem form_slack (T : ℝ) (m : ℕ → ℝ) (r : ℕ) (u : Vec q) :
    form (slack T m) r u = T * form m r u - form m (r+1) u := by
  simp only [form,slack,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show r + i.val + j.val + 1 = r+1+i.val+j.val by omega]
  ring

theorem value_some (hu : u ≠ 0) (hz : 0 < z) :
    ∃ t ∈ Ioo (0:ℝ) 1, value u (z*t^2) ≠ 0 := by
  let P : Polynomial ℝ := ∑ i, Polynomial.C (u i) * Polynomial.X ^ i.val
  have hp (x : ℝ) : P.eval x = value u x := by
    simp [P,Polynomial.eval_finsetSum,value]
  have hm : StrictMonoOn (fun t : ℝ => z*t^2) (Ioo (0:ℝ) 1) :=
    fun i hi j _ hij => mul_lt_mul_of_pos_left (by nlinarith [hi.1]) hz
  by_contra! hall
  have hzero : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.infinite_image_iff hm.injOn).2 (Set.Ioo_infinite zero_lt_one)).mono
    rintro _ ⟨i,hi,rfl⟩
    simp only [Set.mem_ofPred_eq,hp,hall i hi,Polynomial.eval_zero]
  apply hu
  funext i
  have hcoeff : P.coeff i.val = u i := by
    simp [P,Polynomial.finsetSum_coeff,Fin.val_inj]
  simpa [hzero] using hcoeff.symm

theorem integral_positive {g : ℝ → ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h₀ : ∀ t ∈ Ioo a b, 0 ≤ g t) (h₁ : ∃ t ∈ Ioo a b, 0 < g t) :
    0 < ∫ s in a..b, g s := by
  obtain ⟨t,ht,hpos⟩ := h₁
  apply intervalIntegral.integral_pos hab hg _ ⟨t,Ioo_subset_Icc_self ht,hpos⟩
  intro x hx
  rcases hx.2.eq_or_lt with he|he
  · subst x
    have hm : b ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact right_mem_Icc.mpr hab.le
    have := mem_closure_iff_nhdsWithin_neBot.mp hm
    exact ge_of_tendsto ((hg b (right_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self)
      (eventually_mem_nhdsWithin.mono h₀)
  exact h₀ x ⟨hx.1,he⟩

theorem form_integral {f : ℕ → ℝ → ℝ} (hab : a < b)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b)) (r : ℕ) (u : Vec q) :
    form (fun i => ∫ t in a..b, f i t) r u =
      ∫ t in a..b, form (fun i => f i t) r u := by
  have h (i j : Fin (q+1)) : IntervalIntegrable
      (fun t => f (r+i.val+j.val) t * (u i*u j)) volume a b :=
    ((hf _).mul continuousOn_const).intervalIntegrable_of_Icc hab.le
  simp only [form,← intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ?_)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum (fun j _ => h i j)]
  convert! IntervalIntegrable.sum Finset.univ (fun j _ => h i j) using 1
  ext t
  simp only [Finset.sum_apply]

end Rotor.MMoment
