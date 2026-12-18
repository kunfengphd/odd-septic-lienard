import MMoment

/-! Strict degree growth and strict loss under independent uniform dilution.
For strict growth, the shifted maximizing vector alone improves the quotient.
This avoids differentiating a spectral maximum. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.MMoment

variable {m : ℕ → ℝ} {T : ℝ} {q : ℕ} {u : Vec q}

def shiftX (u : Vec q) : Vec (q+1) := Fin.cons (α := fun _ => ℝ) 0 u

theorem shiftX_ne (hu : u ≠ 0) : shiftX u ≠ 0 := by
  intro he
  apply hu
  funext i
  simpa only [shiftX,Fin.cons_succ,Pi.zero_apply] using congrFun he i.succ

theorem shiftX_form (m : ℕ → ℝ) (r : ℕ) (u : Vec q) :
    form m r (shiftX u) = form m (r+2) u := by
  unfold form
  rw [Fin.sum_univ_succ]
  simp only [shiftX,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,zero_mul,
    mul_zero,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_succ,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [show r+(i.val+1)+(j.val+1) = r+2+i.val+j.val by omega]

theorem shiftX_mix (m : ℕ → ℝ) (r : ℕ) (u : Vec q) :
    (∑ i, ∑ j, m (r+i.val+j.val) * (shiftX u i * extend u j)) =
      form m (r+1) u := by
  unfold form
  rw [Fin.sum_univ_succ]
  simp only [shiftX,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,zero_mul,
    mul_zero,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,mul_zero,add_zero]
  rw [show r+(i.val+1) = r+1+i.val by omega]

theorem shiftX_residual (m : ℕ → ℝ) (r : ℕ) (u : Vec q) (c : ℝ) :
    form m r (shiftX u - c • extend u) =
      form m (r+2) u - 2*c*form m (r+1) u + c^2*form m r u := by
  have rev : (∑ i, ∑ j, m (r+i.val+j.val) * (extend u i * shiftX u j)) =
      form m (r+1) u := by
    rw [Finset.sum_comm,← shiftX_mix]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show r+j.val+i.val = r+i.val+j.val by omega, mul_comm (extend u j)]
  rw [show 2*c*form m (r+1) u = c*form m (r+1) u + c*form m (r+1) u by ring]
  conv_rhs =>
    lhs
    rhs
    lhs
    rw [← shiftX_mix]
  conv_rhs =>
    lhs
    rhs
    rhs
    rw [← rev]
  rw [← shiftX_form m r u,← form_extend m r u]
  simp only [form,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem shiftX_residual_ne (hu : u ≠ 0) {c : ℝ} (hc : 0 < c) :
    shiftX u - c • extend u ≠ 0 := by
  obtain ⟨x,hx,hv⟩ := value_some hu hc
  let z := c*x^2
  have hz : z < c := mul_lt_of_lt_one_right hc (by nlinarith [hx.1,hx.2])
  have ev : value (extend u) z = value u z := by
    unfold value
    rw [Fin.sum_univ_castSucc]
    simp only [extend,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,zero_mul,add_zero]
  have sv : value (shiftX u) z = z * value u z := by
    unfold value
    rw [Fin.sum_univ_succ]
    simp only [shiftX,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,zero_mul,
      zero_add,pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  intro he
  have h : z*value u z = c*value u z := by
    rw [← sv,sub_eq_zero.mp he,← ev]
    simp only [value,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  exact hz.ne (mul_right_cancel₀ hv h)

theorem Positive.strict_max (h : Positive T m) : StrictMono (maximum m) := by
  apply strictMono_nat_of_lt_succ
  intro q
  obtain ⟨u,hu,he⟩ := (h.greatest q).1
  let c := maximum m q
  have hc : 0 < c := by
    unfold c
    rw [← he]
    exact div_pos (h.direct 1 _ u hu) (h.direct 0 _ u hu)
  have h₁ : form m 1 u = c * form m 0 u :=
    (div_eq_iff (h.direct 0 _ u hu).ne').mp he
  have hn := shiftX_residual_ne hu hc
  have h₂ := h.direct 0 _ _ hn
  have h₃ := h.direct 1 _ _ hn
  rw [shiftX_residual] at h₂ h₃
  apply lt_of_lt_of_le _ ((h.greatest (q+1)).2 ⟨shiftX u,shiftX_ne hu,rfl⟩)
  change c < ratio m (shiftX u)
  rw [ratio,lt_div_iff₀ (h.direct 0 _ _ (shiftX_ne hu)),shiftX_form,shiftX_form]
  change c * form m 2 u < form m 3 u
  change 0 < form m 2 u - 2*c*form m 1 u + c^2*form m 0 u at h₂
  change 0 < form m 3 u - 2*c*form m 2 u + c^2*form m 1 u at h₃
  rw [h₁] at h₂ h₃
  linarith only [h₃,mul_pos hc h₂]

def dilute (m : ℕ → ℝ) (j : ℕ) := m j / (2*(j:ℝ)+1)
def scaledVec (u : Vec q) (v : ℝ) : Vec q := fun i => u i * (v^2)^i.val

theorem scaledVec_ne (hu : u ≠ 0) {v : ℝ} (hv : 0 < v) : scaledVec u v ≠ 0 := by
  intro he
  apply hu
  funext i
  exact (mul_eq_zero.mp (show u i * (v^2)^i.val = 0 from congrFun he i)).resolve_right
    (by positivity)

theorem scaled_form (m : ℕ → ℝ) (u : Vec q) (v : ℝ) (r : ℕ) :
    form (fun j => m j * (v^2)^j) r u = (v^2)^r * form m r (scaledVec u v) := by
  simp only [form,scaledVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [pow_add]
  ring

theorem form_dilute (m : ℕ → ℝ) (r : ℕ) (u : Vec q) :
    form (dilute m) r u = ∫ v in (0:ℝ)..1, (v^2)^r * form m r (scaledVec u v) := by
  have he (j : ℕ) : dilute m j = (∫ v in (0:ℝ)..1, m j * (v^2)^j) := by
    rw [intervalIntegral.integral_const_mul]
    have hs : (∫ v in (0:ℝ)..1, (v^2)^j) = 1 / (2*(j:ℝ)+1) := by
      simpa [single] using uniform_single 1 j
    rw [hs,dilute]
    ring
  have he' : dilute m = fun j => (∫ v in (0:ℝ)..1, m j * (v^2)^j) := funext he
  have hc (j : ℕ) : ContinuousOn (fun v : ℝ => m j * (v^2)^j) (Icc 0 1) := by fun_prop
  rw [he',form_integral zero_lt_one hc]
  simp_rw [scaled_form]

theorem Positive.strict_compare (h : Positive T m) (hd : Positive T (dilute m)) (q : ℕ) :
    maximum (dilute m) q < maximum m q := by
  obtain ⟨u,hu,he⟩ := (hd.greatest q).1
  rw [← he,ratio,div_lt_iff₀ (hd.direct 0 q u hu),← sub_pos,form_dilute,form_dilute]
  let f (r : ℕ) (v : ℝ) := (v^2)^r * form m r (scaledVec u v)
  have hc (r : ℕ) : Continuous (f r) := by unfold f form scaledVec; fun_prop
  have h₀ : Continuous (fun v => maximum m q * f 0 v) := continuous_const.mul (hc 0)
  change 0 < maximum m q * (∫ v in (0:ℝ)..1, f 0 v) - (∫ v in (0:ℝ)..1, f 1 v)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (h₀.intervalIntegrable _ _) ((hc 1).intervalIntegrable _ _)]
  have hp (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < maximum m q * f 0 v - f 1 v := by
    have hn := scaledVec_ne hu hv.1
    have hm : ratio m (scaledVec u v) ≤ maximum m q := (h.greatest q).2 ⟨_,hn,rfl⟩
    have ht := (div_le_iff₀ (h.direct 0 _ _ hn)).mp hm
    have hlt : v^2 < 1 := by nlinarith [hv.1,hv.2]
    simp only [f,pow_zero,pow_one,one_mul,sub_pos]
    exact (mul_lt_of_lt_one_left (h.direct 1 _ _ hn) hlt).trans_le ht
  obtain ⟨s,hs⟩ := Set.nonempty_Ioo.mpr (show (0:ℝ) < 1 from zero_lt_one)
  exact integral_positive zero_lt_one (h₀.sub (hc 1)).continuousOn
    (fun v hv => (hp v hv).le) ⟨s,hs,hp s hs⟩

end Rotor.MMoment
