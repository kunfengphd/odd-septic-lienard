import SharpOddSigns

/-! The two coercive profiles at the boundary of the positive-fold domain.
The quotient R(z)/z is represented by its polynomial extension. -/
open Set Filter Rotor.AnalyticFlow
noncomputable section
namespace Rotor.DGlobal
open OddOrbit Polynomial

def coeff (μ : Model) := ∃ (N : ℕ) (d : ℝ) (l : Tail),
  μ.tail = (N,d)::l ∧ 3 ≤ N ∧ d ≠ 0 ∧ ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N

def polyB (a : ℝ) : Tail → Polynomial ℝ
  | [] => C a * X^1
  | (j,d)::l => C d * X^(j-1) + polyB a l

def HB (μ : Model) (z : ℝ) := (polyB μ.a μ.tail).eval z
def HC (μ : Model) (z : ℝ) := OddRoots.R μ.tail z + μ.a*z^2 + μ.b*z

structure Profile (H : ℝ → ℝ) : Prop where
  cont : Continuous H
  zero : H 0 = 0
  grow : Tendsto H atTop atTop

variable {l : Tail} {N : ℕ} {a z : ℝ} {μ : Model}

theorem coeff.adm (h : coeff μ) : Admissible μ := by
  obtain ⟨_,_,_,he,hn,hd,hl⟩ := h
  exact admissible_cons he hn hd hl

theorem evalB (h : OddRoots.High l) (a z : ℝ) :
    z * (polyB a l).eval z = OddRoots.R l z + a*z^2 ∧ (polyB a l).eval 0 = 0 := by
  induction l with
  | nil => simp [polyB,OddRoots.R]; ring
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    have hj : 3 ≤ j := h (j,d) (by simp)
    obtain ⟨he,hz⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    constructor
    · rw [polyB,eval_add,mul_add,he,eval_mul,eval_C,eval_pow,eval_X,OddRoots.R,
        show z^j = z^(j-1)*z by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    · simp [polyB,hz,zero_pow (show j-1 ≠ 0 by omega)]

theorem small_deg (hn : 3 ≤ N) (hl : ∀ jd ∈ l, jd.1 < N) :
    (polyB a l).degree < ↑(N-1) := by
  induction l with
  | nil => exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < N-1 by omega))
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    have hj : j < N := hl (j,d) (by simp)
    rw [polyB]
    apply (degree_add_le _ _).trans_lt
    exact max_lt ((degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (show j-1 < N-1 by omega))) (ih fun k hk => hl k (List.mem_cons_of_mem _ hk))

theorem polyB_cont (a : ℝ) (l : Tail) : Continuous (fun z => (polyB a l).eval z) := by
  induction l with
  | nil => simp [polyB]; fun_prop
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    simp only [polyB,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    exact (continuous_const.mul (continuous_id.pow _)).add ih

theorem coeff.profileB (h : coeff μ) : Profile (HB μ) := by
  refine ⟨polyB_cont _ _,(evalB h.adm.1 μ.a 0).2,?_⟩
  obtain ⟨N,d,l,he,hn,hd,hl⟩ := h
  have hs := μ.shape
  rw [he] at hs
  have hp := OddRoots.leading_positive hd hn hl hs
  have hlt : (polyB μ.a l).degree < (C d * X^(N-1)).degree := by
    rw [degree_C_mul_X_pow _ hd]
    exact small_deg hn (fun k hk => (hl k hk).2)
  unfold HB
  rw [he]
  apply (polyB μ.a ((N,d)::l)).tendsto_atTop_iff_leadingCoeff_nonneg.mpr
  rw [polyB,leadingCoeff_add_of_degree_lt' hlt,leadingCoeff_C_mul_X_pow,
    degree_add_eq_left_of_degree_lt hlt,degree_C_mul_X_pow _ hd]
  exact ⟨WithBot.coe_lt_coe.mpr (show 0 < N-1 by omega),hp.le⟩

theorem cross (h : Admissible μ) (z : ℝ) : HC μ z = z * (HB μ z + μ.b) := by
  unfold HC HB
  rw [mul_add,(evalB h.1 μ.a z).1,mul_comm z μ.b]

theorem coeff.profileC (h : coeff μ) : Profile (HC μ) := by
  rw [show HC μ = fun z => z * (HB μ z + μ.b) from funext (cross h.adm)]
  refine ⟨continuous_id.mul (h.profileB.cont.add continuous_const),zero_mul _,?_⟩
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (1:ℝ),h.profileB.grow.eventually_ge_atTop
    (|B| - μ.b)] with z hz hz'
  exact (le_abs_self B).trans (by nlinarith [abs_nonneg B])

end Rotor.DGlobal
end
