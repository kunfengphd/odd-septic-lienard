import SkewExtraLyapunov

/-! Return to the physical variables and to every unforced initial state.
The externally stated theorem quantifies over the original four-dimensional
Carathéodory solutions and requires no boundedness or convergence hypotheses. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace Rotor.Skew
open Trap

variable {a b c t K : ℝ} {r s : ℝ → State}

def Y (a b c : ℝ) (q : State) := q.1.2 + gain a b c q.1.1*q.1.1 - 0.015*q.2.1
def Z (q : State) := q.2.2 + 0.35*q.2.1 + 0.015*q.1.1
def E (a b c : ℝ) (q : State) := V q.1.1 (Y a b c q) q.2.1 (Z q)
def strictE (a b c K : ℝ) (q : State) := L K q.1.1 (Y a b c q) q.2.1 (Z q)

theorem deriv_friction {x : ℝ → ℝ} {v : ℝ} (h : HasDerivAt x v t) (a b c : ℝ) :
    HasDerivAt (fun u => gain a b c (x u)*x u) (damp a b c (x t)*v) t := by
  have du := (((h.pow 6).add ((h.pow 4).const_mul a)).add
    ((h.pow 2).const_mul b)).add_const c
  apply ((du.const_mul 0.015).mul h).congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply,damp,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem translated (h : HasDerivAt r (rotor a b c (r t)) t) :
    Law a b c (fun u => (r u).1.1) (Y a b c ∘ r)
      (fun u => (r u).2.1) (Z ∘ r) t := by
  obtain ⟨hx,hv,hw,hh⟩ := deriv_split h
  refine ⟨hx.congr_deriv ?_,?_,hw.congr_deriv ?_,?_⟩
  · simp only [rotor,Function.comp_apply,Y]
    ring
  · apply ((hv.add (deriv_friction hx a b c)).sub (hw.const_mul 0.015)).congr_deriv
    simp only [rotor]
    ring
  · simp only [rotor,Function.comp_apply,Z]
    ring
  · apply ((hh.add (hw.const_mul 0.35)).add (hx.const_mul 0.015)).congr_deriv
    simp only [rotor]
    ring

theorem quantitative (p : Calibration a b c 12)
    (h : ∀ u ≥ 0, HasDerivAt r (rotor a b c (r u)) u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≥ 0, t * E a b c (r t) ≤ strictE a b c K (r 0) := by
  obtain ⟨K,hK,hb⟩ := gain_bound a b c (E a b c (r 0))
  have he := fun u hu => translated (h u hu)
  refine ⟨K,hK,fun t ht => time_bound p he hK ?_ ht⟩
  intro u hu
  exact hb _ _ _ _ (energy_bound p he hu)

theorem component_limit {f g : ℝ → ℝ} (h : Tendsto g atTop (𝓝 0))
    (hb : ∀ t, f t ^ 2 ≤ 13 * g t) : Tendsto f atTop (𝓝 0) := by
  have he : Tendsto (fun t => 13 * g t) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (13:ℝ)
  have hs := squeeze_zero (fun t => sq_nonneg (f t)) hb he
  apply (tendsto_zero_iff_abs_tendsto_zero f).mpr
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hs.sqrt

theorem rest (h : ∀ t ≥ 0, t * E a b c (r t) ≤ strictE a b c K (r 0)) :
    Tendsto r atTop (𝓝 0) := by
  have he : Tendsto (E a b c ∘ r) atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => strictE a b c K (r 0)/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero' (Eventually.of_forall fun t => V_nonneg _ _ _ _) _ hu
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [le_div_iff₀ ht,mul_comm]
    exact h t ht.le
  have hb (x y w z : ℝ) : x^2 ≤ 13*V x y w z ∧ y^2 ≤ 13*V x y w z ∧
      w^2 ≤ 13*V x y w z ∧ z^2 ≤ 13*V x y w z := by
    unfold V
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [sq_nonneg x,sq_nonneg y,sq_nonneg w,sq_nonneg z]
  have hx : Tendsto (fun t => (r t).1.1) atTop (𝓝 0) :=
    component_limit he (fun t => (hb _ _ _ _).1)
  have hy : Tendsto (Y a b c ∘ r) atTop (𝓝 0) :=
    component_limit he (fun t => (hb _ _ _ _).2.1)
  have hw : Tendsto (fun t => (r t).2.1) atTop (𝓝 0) :=
    component_limit he (fun t => (hb _ _ _ _).2.2.1)
  have hz : Tendsto (Z ∘ r) atTop (𝓝 0) :=
    component_limit he (fun t => (hb _ _ _ _).2.2.2)
  have hc : ContinuousAt (gain a b c) 0 := by unfold gain; fun_prop
  have hp : Tendsto (fun t => (r t).1.2) atTop (𝓝 0) := by
    have hu := (hy.add (hw.const_mul 0.015)).sub ((hc.tendsto.comp hx).mul hx)
    simpa only [Function.comp_def,Y,mul_zero,add_zero,sub_zero,
      sub_add_cancel,add_sub_cancel_right] using hu
  have hh : Tendsto (fun t => (r t).2.2) atTop (𝓝 0) := by
    have hu := (hz.sub (hx.const_mul 0.015)).sub (hw.const_mul 0.35)
    simpa only [Function.comp_def,Z,mul_zero,sub_zero,add_sub_cancel_right] using hu
  exact (hx.prodMk_nhds hp).prodMk_nhds (hw.prodMk_nhds hh)

theorem no_load : Load 0 :=
  ⟨measurable_const,Eventually.of_forall fun _ => by norm_num⟩

theorem no_shift : shift 0 0 = 0 := by
  funext t
  simp [shift,primitive]

theorem classical_path (p : Calibration a b c 12) (q : State) :
    ∃ r : ℝ → State, r 0 = q ∧ (∀ t ≥ 0, Actual a b c 0 0 r t) ∧
      ∀ t ≥ 0, HasDerivAt r (rotor a b c (r t)) t := by
  obtain ⟨r,hr⟩ := Shift.exists_all (rotor_c1 a b c) (shift_cont no_load no_load)
    (estimate p.box no_load no_load q)
  refine ⟨r,(hr 0 le_rfl).1,?_,?_⟩
  · intro t ht
    simpa only [no_shift,add_zero] using recover no_load no_load ht (hr t ht)
  intro t ht
  simpa only [Shift.Law,no_shift,Pi.zero_apply,add_zero] using
    (hr t ht).2 t (right_mem_Icc.mpr ht)

/-- In the entire B box, every physical initial state has a global forward
solution. All Carathéodory solutions with these data coincide and decay to
rest. The same constant bounds t times the translated energy for all of them. -/
theorem arbitrary_initial (p : Calibration a b c 12) (q : State) :
    ∃ (r : ℝ → State) (K : ℝ), 0 ≤ K ∧ r 0 = q ∧ (∀ t ≥ 0, Actual a b c 0 0 r t) ∧
      ∀ s : ℝ → State, s 0 = q → (∀ t ≥ 0, Actual a b c 0 0 s t) →
        EqOn s r (Ici 0) ∧ (∀ t ≥ 0, t*E a b c (s t) ≤ strictE a b c K q) ∧
        Tendsto s atTop (𝓝 0) := by
  obtain ⟨r,hr,hg,hd⟩ := classical_path p q
  obtain ⟨K,hK,hb⟩ := quantitative p hd
  refine ⟨r,K,hK,hr,hg,?_⟩
  intro s hs ht
  have eq : EqOn s r (Ici 0) := by
    intro t (hu : 0 ≤ t)
    exact System.unique (ht t hu) (hg t hu) no_load no_load
      (show s 0 = r 0 from hs.trans hr.symm) (right_mem_Icc.mpr hu)
  refine ⟨eq,?_,?_⟩
  · intro t hu
    rw [eq hu,← hr]
    exact hb t hu
  exact (rest hb).congr' ((eventually_ge_atTop 0).mono fun t hu => (eq hu).symm)

end Rotor.Skew
end
