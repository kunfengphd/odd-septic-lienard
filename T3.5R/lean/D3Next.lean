import D3Global
import WLeadABC

/-! The first correction from the next odd monomial.
The parameter η = εdρ^n has vanishing derivative at zero. -/
open Filter Real intervalIntegral
open scoped Topology
noncomputable section
namespace Rotor.WLead
open VarFlow OddOrbit

variable {μ : Model} {n : ℕ} {d z : ℝ}

def coefficient (l : AnalyticFlow.Tail) (j : ℕ) :=
  ((l.filter fun p => p.1 == j).map Prod.snd).sum

theorem add_term (l : Tail) (j i : ℕ) (D w a b c : ℝ) (hz : 0 < z) :
    H ((j,D,i)::l) (0,w,a,b,c,z) =
      D*w^i * ((π*z/2)*lam j*z^j) + H l (0,w,a,b,c,z) := by
  rw [H_zero,H_zero,(energy_derivative _ w a b c hz).deriv,
    (energy_derivative _ w a b c hz).deriv]
  have he (s : ℝ) :
      powerLoss ((j,D,i)::l) (w,0,a,b,c) (wave z s) =
        D*w^i * (wave z s^2 * wave z s^(2*j)) + powerLoss l (w,0,a,b,c) (wave z s) := by
    simp only [powerLoss,high,pow_succ]
    ring
  have hm : (∫ s in -(π/2)..π/2, wave z s^2 * wave z s^(2*j)) =
      π*z/2 * lam j * z^j := by
    unfold wave
    rw [harmonic_moment,Real.sq_sqrt hz.le]
    ring
  simp only [he]
  rw [integral_add,intervalIntegral.integral_const_mul,hm]
  · apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  · apply Continuous.intervalIntegrable
    have h := loss_continuous l
    exact h.comp (continuous_const.prodMk (by fun_prop))

theorem power_zero (j n : ℕ) :
    HasDerivAt (fun w : ℝ => w^(j-n)) (if j = n+1 then 1 else 0) 0 := by
  by_cases he : j = n+1
  · subst j
    simpa using hasDerivAt_id' (0:ℝ)
  rw [ite_eq_right he]
  rcases le_or_gt j n with hj|hj
  · simp only [Nat.sub_eq_zero_of_le hj,pow_zero]
    exact hasDerivAt_const _ _
  · simpa [zero_pow (show j-n-1 ≠ 0 by omega)] using! (hasDerivAt_id' (0:ℝ)).pow (j-n)

theorem tail_derivative (l : AnalyticFlow.Tail) (n : ℕ) (d a b c : ℝ) (hz : 0 < z) :
    HasDerivAt (fun w => H (scaled l n d) (0,w,a,b,c,z))
      (coefficient l (n+1)/d * ((π*z/2)*lam (n+1)*z^(n+1))) 0 := by
  induction l with
  | nil =>
    have he : (fun w => H (scaled [] n d) (0,w,a,b,c,z)) =
        fun _ : ℝ => H [] (0,0,a,b,c,z) := by
      funext w
      rw [H_zero,H_zero,(energy_derivative _ w a b c hz).deriv,
        (energy_derivative _ 0 a b c hz).deriv]
      rfl
    rw [he]
    simpa [coefficient] using hasDerivAt_const (0:ℝ) (H [] (0,0,a,b,c,z))
  | cons p l ih =>
    obtain ⟨j,D⟩ := p
    have he (w : ℝ) : H (scaled ((j,D)::l) n d) (0,w,a,b,c,z) =
        D/d*w^(j-n) * ((π*z/2)*lam j*z^j) + H (scaled l n d) (0,w,a,b,c,z) :=
      add_term _ _ _ _ _ _ _ _ hz
    simp only [he]
    apply ((((power_zero j n).const_mul (D/d)).mul_const _).add ih).congr_deriv
    by_cases hj : j = n+1
    · subst j
      simp [coefficient,add_div,add_mul]
    · simp [coefficient,hj]

theorem weakSection_derivative (μ : Model) (d b : ℝ) (hn : 3 ≤ n) (hz : 0 < z) :
    deriv (fun ρ => weakSection μ n d ((ρ,b),z)) 0 =
      coefficient μ.tail (n+1)/d * ((π*z/2)*lam (n+1)*z^(n+1)) := by
  let l := scaled μ.tail n d
  let x : ℝ × Spec := (0,0,-1,b,0,z)
  let v : ℝ × Spec := (0,1,0,0,0,0)
  let D := fderiv ℝ (H l) x
  have dg := (H_analytic l 0 (-1) b 0 hz).differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun ρ => (ρ,(-1:ℝ),b,(0:ℝ),z)) ((1,0,0,0,0) : Spec) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 ((-1:ℝ),b,(0:ℝ),z))
  have η : HasDerivAt (fun ρ : ℝ => μ.ε*d*ρ^n) 0 0 := by
    simpa [zero_pow (show n-1 ≠ 0 by omega)] using
      (((hasDerivAt_id' (0:ℝ)).pow n).const_mul (μ.ε*d))
  have h₁ : HasDerivAt (fun ρ => weakSection μ n d ((ρ,b),z)) (D v) 0 :=
    dg.comp_hasDerivAt_of_eq 0 (η.prodMk hpath) (origin_args μ d hn b z).symm
  have h₂ : HasDerivAt (fun w => H l (0,w,-1,b,0,z)) (D v) 0 :=
    dg.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 (0:ℝ)).prodMk hpath) rfl
  exact h₁.deriv.trans (h₂.unique (tail_derivative μ.tail n d (-1) b 0 hz))

def correction (μ : Model) (n : ℕ) (d : ℝ) :=
  -(coefficient μ.tail (n+1)/d) * (lam (n+1)/lam 1) * zStar n^n

theorem Profile.correction_eq {B Z : ℝ → ℝ} (p : Profile μ n d B Z) (hn : 3 ≤ n) :
    deriv B 0 = correction μ n d := by
  have hz := zStar_pos hn
  have hl := lam_pos 1
  rw [p.response,weakSection_derivative μ d _ hn hz,
    (derivatives hn (kappa n) (zStar n)).2.2,correction,pow_succ]
  field_simp

end Rotor.WLead
end
