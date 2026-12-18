import VarEnergy

/-! Analytic continuation of a stationary zero with one unfolding parameter. -/
open Filter
open scoped ContDiff Topology
noncomputable section
namespace Rotor.DoubleChart

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {F : P × ℝ → ℝ} {x : P} {t : ℝ}

def slope (F : P × ℝ → ℝ) (p : P × ℝ) := deriv (fun s => F (p.1,s)) p.2

omit [CompleteSpace P] in
theorem slope_smooth (h : ContDiffAt ℝ ω F (x,t)) :
    ContDiffAt ℝ ω (slope F) (x,t) := by
  have hd := h.fderiv_right (m := ω) (by simp)
  apply (hd.clm_apply (contDiffAt_const (c := ((0,1) : P × ℝ)))).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with z hz
  exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl).deriv

theorem solve (h : ContDiffAt ℝ ω F (x,t)) (hz : F (x,t) = 0)
    (hd : deriv (fun s => F (x,s)) t ≠ 0) :
    ∃ T : P → ℝ, T x = t ∧ ContDiffAt ℝ ω T x ∧
      ∀ᶠ p in 𝓝 (x,t), F p = 0 ↔ T p.1 = p.2 := by
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hs : HasFDerivAt (fun j => F (x,j))
      (fderiv ℝ F (x,t) ∘L .inr ℝ P ℝ) t :=
    HasFDerivAt.comp (g := F) t (h.differentiableAt hn).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t)
  have hi : (fderiv ℝ F (x,t) ∘L .inr ℝ P ℝ).IsInvertible := by
    rw [hs.unique (hs.differentiableAt.hasDerivAt.hasFDerivAt_equiv hd)]
    exact ContinuousLinearMap.isInvertible_equiv
  exact ⟨h.implicitFunction hn hi,h.implicitFunction_apply_self hn hi,
    h.contDiffAt_implicitFunction hn hi,by
      simpa only [hz] using h.eventually_apply_eq_iff_implicitFunction hn hi⟩

omit [CompleteSpace P] in
theorem envelope (h : ContDiffAt ℝ ω F (x,t)) (hs : slope F (x,t) = 0)
    {T : P → ℝ} (he : T x = t) (ht : ContDiffAt ℝ ω T x)
    {γ : ℝ → P} {s : ℝ} (hg : γ s = x) (ha : DifferentiableAt ℝ γ s) :
    deriv (fun w => F (γ w,T (γ w))) s = deriv (fun w => F (γ w,t)) s := by
  let D := fderiv ℝ F (x,t)
  have df := h.analyticAt.differentiableAt.hasFDerivAt
  have d₀ : HasDerivAt (fun u => F (x,u)) (D (0,1)) t :=
    df.comp_hasDerivAt_of_eq t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t)) rfl
  have dz : D (0,1) = 0 := d₀.deriv.symm.trans hs
  have dc := (DifferentiableAt.comp s
    (show DifferentiableAt ℝ T (γ s) by rw [hg]; exact ht.analyticAt.differentiableAt) ha).hasDerivAt
  have d₁ : HasDerivAt (fun w => F (γ w,T (γ w))) (D (deriv γ s,deriv (T ∘ γ) s)) s :=
    df.comp_hasDerivAt_of_eq s (ha.hasDerivAt.prodMk dc) (by simp [hg,he])
  have d₂ : HasDerivAt (fun w => F (γ w,t)) (D (deriv γ s,0)) s :=
    df.comp_hasDerivAt_of_eq s (ha.hasDerivAt.prodMk (hasDerivAt_const s t)) (by simp [hg])
  have split : ((deriv γ s,deriv (T ∘ γ) s) : P × ℝ) =
      (deriv γ s,0) + deriv (T ∘ γ) s • ((0,1) : P × ℝ) := by ext <;> simp
  rw [d₁.deriv,d₂.deriv,split,map_add,map_smul,dz,smul_zero,add_zero]

theorem implicit_slope {G : ℝ × ℝ → ℝ} {u b : ℝ} {B : ℝ → ℝ}
    (h : ContDiffAt ℝ ω G (u,b)) (hd : deriv (fun s => G (u,s)) b ≠ 0)
    (he : B u = b) (ha : ContDiffAt ℝ ω B u)
    (hz : ∀ᶠ w in 𝓝 u, G (w,B w) = 0) :
    deriv B u = -deriv (fun w => G (w,b)) u / deriv (fun s => G (u,s)) b := by
  let D := fderiv ℝ G (u,b)
  have df := h.analyticAt.differentiableAt.hasFDerivAt
  have d₁ : HasDerivAt (fun w => G (w,b)) (D (1,0)) u :=
    df.comp_hasDerivAt_of_eq u ((hasDerivAt_id' u).prodMk (hasDerivAt_const u b)) rfl
  have d₂ : HasDerivAt (fun w => G (u,w)) (D (0,1)) b :=
    df.comp_hasDerivAt_of_eq b ((hasDerivAt_const b u).prodMk (hasDerivAt_id' b)) rfl
  have d₃ : HasDerivAt (fun w => G (w,B w)) (D (1,deriv B u)) u :=
    df.comp_hasDerivAt_of_eq u ((hasDerivAt_id' u).prodMk
      ha.analyticAt.differentiableAt.hasDerivAt) (by simp [he])
  have eq := d₃.unique ((hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq hz)
  have split : ((1,deriv B u) : ℝ × ℝ) = (1,0) + deriv B u • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  rw [split,map_add,map_smul,smul_eq_mul] at eq
  rw [eq_div_iff hd,d₁.deriv,d₂.deriv]
  linarith only [eq]

abbrev Args := (ℝ × ℝ) × ℝ

theorem branch {F : Args → ℝ} {u b t : ℝ}
    (h : ContDiffAt ℝ ω F ((u,b),t)) (hz : F ((u,b),t) = 0)
    (hs : deriv (fun s => F ((u,b),s)) t = 0)
    (htt : deriv (deriv (fun s => F ((u,b),s))) t ≠ 0)
    (hb : deriv (fun v => F ((u,v),t)) b ≠ 0) :
    ∃ B Z : ℝ → ℝ, B u = b ∧ Z u = t ∧ AnalyticAt ℝ B u ∧ AnalyticAt ℝ Z u ∧
      deriv B u = -deriv (fun w => F ((w,b),t)) u / deriv (fun v => F ((u,v),t)) b ∧
      ∀ᶠ w in 𝓝 u, F ((w,B w),Z w) = 0 ∧ deriv (fun s => F ((w,B w),s)) (Z w) = 0 := by
  obtain ⟨T,he,ht,hu⟩ := solve (slope_smooth h) hs htt
  let G := fun p : ℝ × ℝ => F (p,T p)
  have hc : ContDiffAt ℝ ω (fun p => (p,T p)) (u,b) := contDiffAt_id.prodMk ht
  have hg : ContDiffAt ℝ ω G (u,b) := ContDiffAt.comp (g := F) (u,b)
    (by rw [he]; exact h) hc
  have h₁ : deriv (fun w => G (w,b)) u = deriv (fun w => F ((w,b),t)) u :=
    envelope h hs he ht (γ := fun w => (w,b)) rfl (by fun_prop)
  have h₂ : deriv (fun s => G (u,s)) b = deriv (fun v => F ((u,v),t)) b :=
    envelope h hs he ht (γ := fun v => (u,v)) rfl (by fun_prop)
  have hne := h₂.trans_ne hb
  obtain ⟨B,hB,hBa,hBz⟩ := solve hg (by simpa [G,he] using hz) hne
  have hj : ContDiffAt ℝ ω (fun w => (w,B w)) u := contDiffAt_id.prodMk hBa
  have hj' : Tendsto (fun w => (w,B w)) (𝓝 u) (𝓝 (u,b)) := by
    rw [← hB]; exact hj.continuousAt
  have hz' : ∀ᶠ w in 𝓝 u, G (w,B w) = 0 := by
    filter_upwards [hj'.eventually hBz] with w hw using hw.mpr rfl
  have hk : Tendsto (fun p => (p,T p)) (𝓝 (u,b)) (𝓝 ((u,b),t)) := by
    rw [← he]; exact hc.continuousAt
  refine ⟨B,fun w => T (w,B w),hB,by simp only [hB,he],hBa.analyticAt,
    (ContDiffAt.comp (g := T) u (by rw [hB]; exact ht) hj).analyticAt,?_,?_⟩
  · rw [implicit_slope hg hne hB hBa hz',h₁,h₂]
  · filter_upwards [hz',hj'.eventually (hk.eventually hu)] with w hw hw'
    exact ⟨hw,hw'.mpr rfl⟩

end Rotor.DoubleChart
end
