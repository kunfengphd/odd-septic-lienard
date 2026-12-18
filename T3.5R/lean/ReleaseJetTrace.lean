import ReleaseJetSmooth

/-! The affine calibration and the two limiting Hessians. -/
open Set Filter Asymptotics
open scoped Topology NNReal ContDiff
noncomputable section
namespace Rotor.ReleaseJet

def xi (S : Param → ℝ) (x : Point) := S x.1 - x.2
def base (C : Param → ℝ) (ν Ω c : ℝ) (x : Point) := Ω + (c-C x.1)/ν
def a₁ : Point := ((1,0),0)
def a₂ : Point := ((0,1),0)
def a₃ : Point := (0,1)
def det3 (H : Point → Point → ℝ) :=
  H a₁ a₁*(H a₂ a₂*H a₃ a₃ - H a₂ a₃*H a₃ a₂) -
  H a₁ a₂*(H a₂ a₁*H a₃ a₃ - H a₂ a₃*H a₃ a₁) +
  H a₁ a₃*(H a₂ a₁*H a₃ a₂ - H a₂ a₂*H a₃ a₁)

def det2 (C : Param → ℝ) (p : Param) :=
  let A := fderiv ℝ (fderiv ℝ C) p
  A (1,0) (1,0) * A (0,1) (0,1) - A (1,0) (0,1) * A (0,1) (1,0)

variable {C S : Param → ℝ} {B τ f : Point → ℝ} {p : Param} {ν Ω c : ℝ} {x : Point}

theorem base_smooth (hc : ContDiffAt ℝ ω C x.1) :
    ContDiffAt ℝ ω (base C ν Ω c) x :=
  contDiffAt_const.add ((contDiffAt_const.sub (hc.comp x contDiffAt_fst)).div_const ν)

theorem xi_smooth (hq : ContDiffAt ℝ ω S x.1) :
    ContDiffAt ℝ ω (xi S) x :=
  (hq.comp x contDiffAt_fst).sub contDiffAt_snd

theorem xi_vertical (hq : ContDiffAt ℝ ω S x.1) :
    fderiv ℝ (xi S) x a₃ = -1 := by
  have h := (hq.analyticAt.differentiableAt.hasFDerivAt.comp x hasFDerivAt_fst).sub
    hasFDerivAt_snd
  change HasFDerivAt (xi S) _ x at h
  rw [h.fderiv]
  simp [a₃]

theorem eval_deriv (hf : ContDiffAt ℝ ω f x) (v : Point) :
    HasFDerivAt (fun z => fderiv ℝ f z v)
      ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have H := (hf.fderiv_right (m := ω) (by simp)).analyticAt.differentiableAt.hasFDerivAt
  simpa using H.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))

theorem hess_base (hc : ContDiffAt ℝ ω C x.1) (u v : Point) :
    hess (base C ν Ω c) x u v =
      -(fderiv ℝ (fderiv ℝ C) x.1 u.1 v.1) / ν := by
  have he : (fun z => fderiv ℝ (base C ν Ω c) z v) =ᶠ[𝓝 x]
      fun z => -(fderiv ℝ C z.1 v.1) * ν⁻¹ := by
    filter_upwards [continuousAt_fst.eventually (hc.eventually (by simp))] with z hz
    have H := (((hz.analyticAt.differentiableAt.hasFDerivAt.comp z hasFDerivAt_fst).const_sub
      c).mul_const ν⁻¹).const_add Ω
    have e : base C ν Ω c = fun z => Ω + (c - C z.1) * ν⁻¹ := by
      ext; simp [base,div_eq_mul_inv]
    simp only [Function.comp_def] at H
    rw [e,H.fderiv]
    simp [mul_comm]
  have h := (hc.fderiv_right (m := ω) (by simp)).analyticAt.differentiableAt.hasFDerivAt
  have H := ((((h.comp x hasFDerivAt_fst).clm_apply
    (hasFDerivAt_const v.1 x (𝕜 := ℝ))).neg).mul_const ν⁻¹).congr_of_eventuallyEq he
  have e := (eval_deriv (base_smooth hc (ν := ν) (Ω := Ω) (c := c)) v).unique H
  simpa [hess,div_eq_mul_inv,mul_comm] using
    congrArg (fun D : Point →L[ℝ] ℝ => D u) e

def active (C S : Param → ℝ) (B : Point → ℝ) (ν Ω c : ℝ) :=
  plus (base C ν Ω c) (xi S) B

theorem active_hess (hc : ContDiffAt ℝ ω C p) (hq : ContDiffAt ℝ ω S p)
    (hb : ContDiffAt ℝ ω B (p,S p)) (u v : Point) :
    hess (active C S B ν Ω c) (p,S p) u v =
    hess (base C ν Ω c) (p,S p) u v + 2*B (p,S p) *
      fderiv ℝ (xi S) (p,S p) u * fderiv ℝ (xi S) (p,S p) v :=
  hess_plus (base_smooth hc) (xi_smooth hq) hb (sub_self _) u v

theorem determinant (hc : ContDiffAt ℝ ω C p) (hq : ContDiffAt ℝ ω S p)
    (hb : ContDiffAt ℝ ω B (p,S p)) :
    det3 (hess (active C S B ν Ω c) (p,S p)) = 2 * B (p,S p) / ν^2 * det2 C p := by
  have he := xi_vertical (x := (p,S p)) hq
  have hf := hess_base (x := (p,S p)) (ν := ν) (Ω := Ω) (c := c) hc
  unfold det3
  simp only [active_hess hc hq hb,hf,he]
  simp [a₁,a₂,a₃,det2,div_eq_mul_inv]
  ring

theorem remainder (hq : ContDiffAt ℝ ω S p) (hb : ContDiffAt ℝ ω B (p,S p))
    (he : ∀ᶠ z in 𝓝 (p,S p), τ z = f z + (max (xi S z) 0)^2 * B z) :
    (fun z => τ z - f z - (max (xi S z) 0)^2*B (z.1,S z.1))
      =O[𝓝 (p,S p)] (fun z => (max (xi S z) 0)^3) := by
  obtain ⟨d,hd,_,h⟩ := divide_graph hq hb
  let K := |d (p,S p)| + 1
  apply IsBigO.of_bound K
  have hl : |d (p,S p)| < K := by unfold K; linarith
  filter_upwards [he,h,hd.continuousAt.abs.eventually (gt_mem_nhds hl)] with z ez dz kz
  rw [ez,add_sub_cancel_left,← mul_sub,dz,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total (xi S z) 0 with hz|hz
  · simp [max_eq_right hz]
  rw [max_eq_left hz,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (pow_nonneg hz _),abs_sub_comm]
  have hh : |S z.1 - z.2| = xi S z := abs_of_nonneg hz
  rw [hh]
  calc
    _ = |d z| * xi S z ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt kz) (pow_nonneg hz _)

end Rotor.ReleaseJet
end
