import SharpOddB

/-! Variation determinant for a monomial perturbation, or for the
homogeneous peak-height equation when the source coefficient is zero. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.MGrad
open OddOrbit

def Z (μ : Model) (t s : ℝ) := Xp μ s t ^ 2
def drift (μ : Model) (t s : ℝ) := DBeam.slope μ (Xp μ s t)

structure Family (μ : Model) (t a κ : ℝ) (n : ℕ) (x y : ℝ → ℝ → ℝ) : Prop where
  baseX : ∀ s ∈ Icc (L μ t) (R μ t), x s a = Xp μ s t
  baseY : ∀ s ∈ Icc (L μ t) (R μ t), y s a = Yp μ s t
  smoothX : ∀ s ∈ Icc (L μ t) (R μ t), ContDiffAt ℝ 2 (Function.uncurry x) (s,a)
  smoothY : ∀ s ∈ Icc (L μ t) (R μ t), ContDiffAt ℝ 2 (Function.uncurry y) (s,a)
  flow : ∀ s ∈ Icc (L μ t) (R μ t), ∀ᶠ b in 𝓝 a,
    HasDerivAt (fun i => x i b)
      (y s b - (force μ (x s b) + κ*((b-a)*(x s b)^(2*n+1)))) s ∧
    HasDerivAt (fun i => y i b) (-x s b) s

def det (μ : Model) (t a : ℝ) (x y : ℝ → ℝ → ℝ) (s : ℝ) :=
  (Yp μ s t - force μ (Xp μ s t)) * deriv (y s) a + Xp μ s t * deriv (x s) a

variable {μ : Model} {t a κ s : ℝ} {n : ℕ} {x y : ℝ → ℝ → ℝ}

theorem varies {g : ℝ → ℝ} (h : DifferentiableAt ℝ g a) (n : ℕ) :
    HasDerivAt (fun b => force μ (g b) + κ*((b-a)*(g b)^(2*n+1)))
      (DBeam.slope μ (g a) * deriv g a + κ * (g a)^(2*n+1)) a := by
  have d := (DBeam.dforce μ (g a)).comp a h.hasDerivAt
  have d' := (((hasDerivAt_id' a).sub_const a).mul (h.hasDerivAt.pow (2*n+1))).const_mul κ
  convert! d.add d' using 1
  simp

theorem Family.variation (h : Family μ t a κ n x y) (hs : s ∈ Icc (L μ t) (R μ t)) :
    HasDerivAt (fun i => deriv (x i) a)
      (deriv (y s) a - (drift μ t s * deriv (x s) a + κ*(Xp μ s t)^(2*n+1))) s ∧
    HasDerivAt (fun i => deriv (y i) a) (-deriv (x s) a) s := by
  have hx := h.smoothX s hs
  have hy := h.smoothY s hs
  have hc := (hasFDerivAt_prodMk_right (𝕜 := ℝ) s a).differentiableAt
  have dx : DifferentiableAt ℝ (x s) a := DifferentiableAt.comp
    (g := Function.uncurry x) a (hx.differentiableAt (by norm_num)) hc
  have dy : DifferentiableAt ℝ (y s) a := DifferentiableAt.comp
    (g := Function.uncurry y) a (hy.differentiableAt (by norm_num)) hc
  have hx' : (fun b => deriv (fun i => x i b) s) =ᶠ[𝓝 a]
      fun b => y s b - (force μ (x s b) + κ*((b-a)*(x s b)^(2*n+1))) :=
    (h.flow s hs).mono fun _ hh => hh.1.deriv
  have hy' : (fun b => deriv (fun i => y i b) s) =ᶠ[𝓝 a] fun b => -x s b :=
    (h.flow s hs).mono fun _ hh => hh.2.deriv
  have h₁ := (dy.hasDerivAt.sub (varies (μ := μ) (κ := κ) dx n)).congr_of_eventuallyEq hx'
  have h₂ := dx.hasDerivAt.neg.congr_of_eventuallyEq hy'
  rw [h.baseX s hs] at h₁
  exact ⟨(Septic.Inverse.mixed_partial hx).congr_deriv h₁.deriv,
    (Septic.Inverse.mixed_partial hy).congr_deriv h₂.deriv⟩

def DetLaw (μ : Model) (t κ : ℝ) (n : ℕ) (W : ℝ → ℝ) :=
  ∀ s ∈ Icc (L μ t) (R μ t),
    HasDerivAt W (-drift μ t s*W s - κ*Z μ t s*(Z μ t s)^n) s

theorem Family.law (h : Family μ t a κ n x y) (hp : live μ t) :
    DetLaw μ t κ n (det μ t a x y) := by
  intro j hj
  have hd := hp.ode hj
  obtain ⟨hx,hy⟩ := h.variation hj
  have hvel := hd.dy.sub ((DBeam.dforce μ (Xp μ j t)).comp j hd.dx)
  convert! (hvel.mul hy).add (hd.dx.mul hx) using 1
  simp only [det,drift,Z,Pi.sub_apply,Function.comp_apply,pow_add,pow_mul]
  ring

theorem Family.endpoint (h : Family μ t a κ n x y)
    (hs : s ∈ Icc (L μ t) (R μ t)) (zero : Xp μ s t = 0)
    {τ : ℝ → ℝ} (τ₀ : τ a = s) (hτ : DifferentiableAt ℝ τ a) :
    HasDerivAt (fun b => (y (τ b) b)^2 / 2) (det μ t a x y s) a := by
  have hn : DifferentiableAt ℝ (Function.uncurry y) (τ a,a) := by
    rw [τ₀]
    exact (h.smoothY _ hs).differentiableAt (by norm_num)
  have hd : HasDerivAt (fun i => y i a) 0 (τ a) := by
    rw [τ₀]
    have dy := (h.flow s hs).self_of_nhds.2
    rw [h.baseX _ hs,zero,neg_zero] at dy
    exact dy
  have ho := Septic.Endpoint.moving_derivative hn.hasFDerivAt hτ.hasDerivAt hd
  rw [zero_mul,add_zero,τ₀] at ho
  apply ((ho.pow 2).div_const (2:ℝ)).congr_deriv
  change (2:ℝ) * (y (τ a) a)^(2-1) * deriv (y s) a / 2 = _
  simp only [τ₀,h.baseY s hs,det,zero,force_zero]
  ring

theorem Family.gap (h : Family μ t a κ n x y) (hp : live μ t)
    {l r : ℝ → ℝ} (hl : l a = L μ t) (hr : r a = R μ t)
    (dl : DifferentiableAt ℝ l a) (dr : DifferentiableAt ℝ r a) :
    HasDerivAt (fun b => ((y (l b) b)^2 - (y (r b) b)^2)/2)
      (det μ t a x y (L μ t) - det μ t a x y (R μ t)) a := by
  have e := hp.excursion
  have hle := (e.left.trans e.right).le
  have du := h.endpoint (left_mem_Icc.mpr hle) e.start hl dl
  have dv := h.endpoint (right_mem_Icc.mpr hle) e.finish hr dr
  simpa only [sub_div] using du.fun_sub dv

end Rotor.MGrad
end
