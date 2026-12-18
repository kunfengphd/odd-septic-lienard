import OddRootsCount

/-! The signs of the high tail, its leading coefficient, and the
nonnegative orthant of the fold problem follow from the same shape
condition. Powers may be missing and coefficients may have either sign. -/
open Set Filter Rotor.AnalyticFlow Rotor.OddJet
noncomputable section
namespace Rotor.OddRoots

def R : Tail → ℝ → ℝ
  | [], _ => 0
  | (j,d)::l, z => d * z^j + R l z

theorem high_eq (l : Tail) (x : ℝ) : high l x = x * R l (x^2) := by
  induction l with
  | nil => simp [high,R]
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    rw [high,R,ih,pow_add,pow_mul]
    ring

variable {l : Tail} {z : ℝ}

theorem vanishing (hl : High l) :
    T l 0 = 0 ∧ deriv (T l) 0 = 0 ∧ deriv (deriv (T l)) 0 = 0 := by
  have he : T l = fun z => (poly l).eval z := funext (fun x => (eval_poly _ _).symm)
  refine ⟨?_,?_,?_⟩
  · rw [← eval_poly,← Polynomial.coeff_zero_eq_eval_zero,low_coeff hl (by decide)]
  · rw [he,Polynomial.deriv,← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_derivative,low_coeff hl (by decide),zero_mul]
  · rw [← eval_two,← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_derivative,Polynomial.coeff_derivative,low_coeff hl (by decide),
      zero_mul,zero_mul]

theorem start {f g : ℝ → ℝ} (ct : Continuous f) (hz : 0 < z)
    (df : ∀ x > 0, HasDerivAt f (g x) x) (h0 : f 0 = 0) :
    ∃ x ∈ Ioo 0 z, g x = f z / z := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hz ct.continuousOn
    (fun y hy => df y hy.1)
  rw [h0,sub_zero,sub_zero] at he
  exact ⟨x,hx,he⟩

theorem start_pos {f g : ℝ → ℝ} (ct : Continuous f) (hz : 0 < z)
    (df : ∀ x > 0, HasDerivAt f (g x) x) (h0 : f 0 = 0)
    (hp : ∀ x > 0, 0 < g x) : 0 < f z := by
  obtain ⟨x,hx,he⟩ := start ct hz df h0
  exact (div_pos_iff_of_pos_right hz).mp ((hp x hx.1).trans_eq he)

theorem tail_signs (hl : High l) (hne : poly l ≠ 0) (h : ∀ z > 0, 0 ≤ P₃ l z) (hz : 0 < z) :
    0 < deriv (deriv (T l)) z ∧ 0 < deriv (T l) z ∧ 0 < T l z ∧ 0 < R l z := by
  obtain ⟨h₀,h₁,h₂⟩ := vanishing hl
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp (smooth_T l)
  obtain ⟨hd₁,hc₁⟩ := contDiff_infty_iff_deriv.mp hc
  have hd₂ := (contDiff_infty_iff_deriv.mp hc₁).1
  have hh (v : ℝ) (hv : 0 < v) : 0 < deriv (deriv (T l)) v := by
    obtain ⟨w,hw,hwv⟩ := exists_between hv
    obtain ⟨x,hx,he⟩ := start hc₁.continuous hw (fun x _ => (hd₂ x).hasDerivAt) h₂
    have hein : 0 ≤ deriv (deriv (T l)) w := by
      have h' := (le_div_iff₀ hw).mp ((h x hx.1).trans_eq he)
      rwa [zero_mul] at h'
    have hi := strictly hl hne h 0 0 0 hw hv hwv
    simp only [P₂,mul_zero,add_zero] at hi
    exact hein.trans_lt hi
  have h' (v : ℝ) (hv : 0 < v) : 0 < deriv (T l) v :=
    start_pos hc.continuous hv (fun x _ => (hd₁ x).hasDerivAt) h₁ hh
  have hT (v : ℝ) (hv : 0 < v) : 0 < T l v :=
    start_pos (smooth_T l).continuous hv (fun x _ => (hd x).hasDerivAt) h₀ h'
  refine ⟨hh z hz,h' z hz,hT z hz,?_⟩
  have hs := Real.sqrt_pos.mpr hz
  have hp := start_pos (smooth_high l 1).continuous hs (fun x _ => high_derivative l x)
    (high_zero l) (fun x hx => hT _ (pow_pos hx 2))
  rw [high_eq,Real.sq_sqrt hz.le] at hp
  exact pos_of_mul_pos_right hp hs.le

theorem top_positive (hl : High l) (hne : poly l ≠ 0) (h : ∀ z > 0, 0 ≤ P₃ l z) :
    0 < (poly l).leadingCoeff := by
  by_contra! bad
  have hd : 0 < (poly l).degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (lt_of_lt_of_le (by decide) (degree hl hne))
  have ht := (poly l).tendsto_atBot_iff_leadingCoeff_nonpos.mpr ⟨hd,bad⟩
  obtain ⟨x,hx,hx'⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_atBot 0)).exists
  rw [eval_poly] at hx'
  exact hx'.asymm (tail_signs hl hne h hx).2.2.1

theorem below_degree {N : ℕ} (h : ∀ jd ∈ l, jd.1 < N) :
    (poly l).degree < (N : WithBot ℕ) := by
  induction l with
  | nil => simp [poly]
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    have hj : j < N := h (j,d) (by simp)
    have h' := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    rw [poly]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr hj)) h')

theorem leading_positive {N : ℕ} {d : ℝ} (hd : d ≠ 0) (hN : 3 ≤ N)
    (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N) (h : ∀ z > 0, 0 ≤ P₃ ((N,d)::l) z) :
    0 < d := by
  have H : High ((N,d)::l) := by
    intro jd hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hN
    · exact (hl jd hj).1
  have hn := leading_witness hd (fun jd hj => (hl jd hj).2)
  have he := top_positive H hn h
  have hp : 0 < 2*(N:ℝ)+1 := by positivity
  have hs := below_degree (fun jd hj => (hl jd hj).2)
  have hlt : (poly l).degree <
      (Polynomial.C (d * (2*(N:ℝ)+1)) * Polynomial.X^N).degree := by
    rw [Polynomial.degree_C_mul_X_pow _ (mul_ne_zero hd hp.ne')]
    exact hs
  rw [poly,Polynomial.leadingCoeff_add_of_degree_lt' hlt,Polynomial.leadingCoeff_C_mul_X_pow] at he
  exact pos_of_mul_pos_left he hp.le

end Rotor.OddRoots

namespace Rotor.OddOrbit
open T35.SchwarzGlobal

/-- The all-nonnegative coefficient orthant has no physical zero. -/
theorem orthant_empty {μ : Model} (hl : OddRoots.High μ.tail) (hne : OddRoots.poly μ.tail ≠ 0)
    (ha : 0 ≤ μ.a) (hb : 0 ≤ μ.b) (hc : 0 ≤ μ.c) :
    marks (OddAxis.D μ.tail (knobs μ)) {s | live μ s} = ∅ := by
  have hp (x : ℝ) (hx : 0 < x) : 0 < P μ.tail μ.a μ.b μ.c x := by
    have hT := (OddRoots.tail_signs hl hne μ.shape hx).2.2.1
    unfold P
    positivity
  have hm : StrictMonoOn (phi μ) (Ici 0) := by
    change StrictMonoOn (heightLaw μ.tail μ.ε μ.a μ.b μ.c) (Ici 0)
    simpa only [zero_div] using OddRoots.height_tail μ.positive le_rfl hp
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨_,x,hx,hx'⟩ := live.loss_of_zero h.1 zero_lt_one (hm.mono Icc_subset_Ici_self)
    (marked_root h)
  exact hx'.not_ge ((phi_zero μ).symm.trans_le (hm self_mem_Ici hx.1.le hx.1).le)
end Rotor.OddOrbit
end
