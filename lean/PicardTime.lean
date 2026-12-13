module
public import Inverse
public import Uniqueness
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
/-!
# The normalized-time Picard equation as a Banach-space implicit equation

The length h is a parameter. At h = 0 the solution path is constant and
the partial derivative with respect to the path is the identity, so the
implicit function theorem applies without a Neumann-series estimate.
-/
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Septic.Time
open Septic.Physical
noncomputable section

abbrev Clock := ↥(Icc (-1:ℝ) 1)
abbrev Trace := C(Clock, ℝ)
abbrev Path := Trace × Trace
abbrev Point := ℝ × ℝ
abbrev Params := ℝ × Point

def clip (s : ℝ) : Clock :=
  ⟨min (max s (-1)) 1, le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩

theorem clip_val {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) : (clip s).val = s := by
  simp [clip,max_eq_left hs.1,min_eq_left hs.2]

theorem clip_cont : Continuous clip :=
  Continuous.subtype_mk (by fun_prop) _

def read (u : Trace) (s : ℝ) : ℝ := u (clip s)

theorem read_cont (u : Trace) : Continuous (read u) := u.continuous.comp clip_cont

theorem primitive_deriv (u : Trace) (s : ℝ) :
    HasDerivAt (fun w => ∫ p in (0:ℝ)..w, read u p) (read u s) s :=
  intervalIntegral.integral_hasDerivAt_right ((read_cont u).intervalIntegrable _ _)
    (read_cont u).stronglyMeasurable.stronglyMeasurableAtFilter (read_cont u).continuousAt

def primitive (u : Trace) : Trace :=
  ⟨fun w => ∫ p in (0:ℝ)..w.val, read u p,
    (continuous_iff_continuousAt.mpr (fun w => (primitive_deriv u w).continuousAt)).comp
      continuous_subtype_val⟩

theorem primitive_bound (u : Trace) : ‖primitive u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro w
  calc
    ‖primitive u w‖ ≤ ‖u‖ * |w.val - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun p _ => u.norm_coe_le_norm (clip p))
    _ ≤ ‖u‖ := by
      rw [sub_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr w.property)

def integrate : Trace →L[ℝ] Trace :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := by
        intro f g
        ext w
        exact intervalIntegral.integral_add ((read_cont f).intervalIntegrable _ _)
          ((read_cont g).intervalIntegrable _ _)
      map_smul' := by
        intro r f
        ext w
        exact intervalIntegral.integral_smul r (read f) }
    1 primitive_bound

def constant (p : Point) : Path :=
  (p.1 • (1:Trace),p.2 • (1:Trace))

def liftField (ε a b c : ℝ) (u : Path) : Path :=
  (u.2 - ε • (u.1 ^ 7 + a • u.1 ^ 5 + b • u.1 ^ 3 + c • u.1), -u.1)

def increment (ε a b c : ℝ) (u : Path) : Path :=
  (integrate (liftField ε a b c u).1,integrate (liftField ε a b c u).2)

def residual (ε a b c : ℝ) (p : Params × Path) : Path :=
  p.2 - constant p.1.2 - p.1.1 • increment ε a b c p.2

theorem smooth_residual (ε a b c : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (residual ε a b c) := by
  have hl : ContDiff ℝ n (liftField ε a b c) := by unfold liftField;fun_prop
  have hu : ContDiff ℝ n (increment ε a b c) :=
    (integrate.contDiff.comp hl.fst).prodMk (integrate.contDiff.comp hl.snd)
  have hc : ContDiff ℝ n constant := by unfold constant;fun_prop
  unfold residual
  exact (contDiff_snd.sub (hc.comp contDiff_fst.snd)).sub
    (contDiff_fst.fst.smul (hu.comp contDiff_snd))

theorem small_paths (ε a b c : ℝ) (z : Point) {n : ℕ∞ω} (hn : n ≠ 0) :
    ∃ S : Params → Path, ContDiffAt ℝ n S (0,z) ∧
      ∀ᶠ p in 𝓝 ((0,z) : Params), S p = constant p.2 + p.1 • increment ε a b c (S p) := by
  let R := residual ε a b c
  let q : Params := (0,z)
  let p := (q,constant z)
  have hR : ContDiffAt ℝ n R p := (smooth_residual ε a b c n).contDiffAt
  have hd : HasFDerivAt (fun u => R (q,u))
      (fderiv ℝ R p ∘L .inr ℝ Params Path) (constant z) :=
    HasFDerivAt.comp (g := R) _ (hR.differentiableAt hn).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q _)
  have hi : (fderiv ℝ R p ∘L .inr ℝ Params Path).IsInvertible := by
    have he : (fun u => R (q,u)) = fun u => u - constant z := by
      funext u
      simp [R,q,residual]
    rw [he] at hd
    rw [hd.unique ((hasFDerivAt_id (𝕜 := ℝ) (constant z)).sub_const _)]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ Path)
  let S := hR.implicitFunction hn hi
  refine ⟨S,hR.contDiffAt_implicitFunction hn hi,?_⟩
  filter_upwards [hR.eventually_apply_implicitFunction hn hi] with w hw
  change S w - constant w.2 - w.1 • increment ε a b c (S w) = R p at hw
  rw [show R p = 0 by simp [R,p,q,residual],sub_eq_zero] at hw
  exact (sub_eq_iff_eq_add'.mp hw)

variable {ε a b c h s t d : ℝ} {z : Point} {U V : Path}

def value (u : Path) (s : ℝ) : Point := (read u.1 s, read u.2 s)

theorem value_smooth (n : ℕ∞ω) (s : ℝ) :
    ContDiff ℝ n (fun u : Path => value u s) := by
  let L : Trace →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (clip s)
  exact (L.contDiff.comp contDiff_fst).prodMk (L.contDiff.comp contDiff_snd)

theorem value_lift (U : Path) (s : ℝ) :
    value (liftField ε a b c U) s = field ε a b c (value U s) := by
  simp [field,F,value,read,liftField]
  ring

theorem increment_deriv (U : Path) (hs : s ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (value (increment ε a b c U)) (field ε a b c (value U s)) s := by
  rw [← value_lift]
  apply HasDerivAt.congr_of_eventuallyEq
    ((primitive_deriv (liftField ε a b c U).1 s).prodMk
    (primitive_deriv (liftField ε a b c U).2 s))
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with w hw
  change ((∫ p in (0:ℝ)..(clip w).val, read (liftField ε a b c U).1 p),
    (∫ p in (0:ℝ)..(clip w).val, read (liftField ε a b c U).2 p)) = _
  rw [clip_val hw]

def Equation (ε a b c h : ℝ) (z : Point) (U : Path) :=
  U = constant z + h • increment ε a b c U

theorem Equation.value_eq (he : Equation ε a b c h z U) :
    value U s = z + h • value (increment ε a b c U) s := by
  conv => lhs;rw [show U = _ from he]
  simp [value,read,constant,Prod.smul_mk]
  rfl

theorem Equation.start (he : Equation ε a b c h z U) : value U 0 = z := by
  rw [he.value_eq]
  have h0 : (clip 0).val = 0 := clip_val (by norm_num)
  have hi : value (increment ε a b c U) 0 = 0 := by
    change ((∫ p in (0:ℝ)..(clip 0).val, read (liftField ε a b c U).1 p),
      (∫ p in (0:ℝ)..(clip 0).val, read (liftField ε a b c U).2 p)) = _
    rw [h0, intervalIntegral.integral_same, intervalIntegral.integral_same]
    rfl
  rw [hi,smul_zero,add_zero]

theorem Equation.deriv (he : Equation ε a b c h z U) (hs : s ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (value U) (h • field ε a b c (value U s)) s := by
  exact ((increment_deriv (ε := ε) (a := a) (b := b) (c := c) U hs).const_smul h
    |>.const_add z).congr_of_eventuallyEq (Eventually.of_forall fun _ => he.value_eq)

/-- A rescaled path on a common unit interval. -/
theorem Equation.scale (he : Equation ε a b c h z U)
    (hs : s ∈ Ioo (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun q => value U (s*q)) ((s*h) • field ε a b c (value U (s*t))) t := by
  have hi : s*t ∈ Ioo (-1:ℝ) 1 := by
    rcases le_total s 0 with hp | hp
    · constructor <;> nlinarith [hs.1,ht.1,ht.2]
    · constructor <;> nlinarith [hs.2,ht.1,ht.2]
  have hh : HasDerivAt (fun q => s*q) s t := by
    simpa using (hasDerivAt_id' t).const_mul s
  rw [mul_smul]
  exact (he.deriv hi).scomp t hh

theorem Equation.agree (he : Equation ε a b c h z U) (hf : Equation ε a b c d z V)
    (hs : s ∈ Ioo (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) (hm : s*h = t*d) :
    value U s = value V t := by
  let I := Icc (0:ℝ) 1
  let f := fun q => value U (s*q)
  let g := fun q => value V (t*q)
  let W := fun p => (s*h) • field ε a b c p
  have hf' (q) (hq : q ∈ I) : HasDerivAt f (W (f q)) q := he.scale hs hq
  have hg' (q) (hq : q ∈ I) : HasDerivAt g (W (g q)) q := by
    unfold W
    rw [hm]
    exact hf.scale ht hq
  have fc : ContinuousOn f I := fun q hq => (hf' q hq).continuousAt.continuousWithinAt
  have gc : ContinuousOn g I := fun q hq => (hg' q hq).continuousAt.continuousWithinAt
  have hc : IsCompact (f '' I ∪ g '' I) :=
    (isCompact_Icc.image_of_continuousOn fc).union (isCompact_Icc.image_of_continuousOn gc)
  have hw : ContDiff ℝ 1 W :=
    (show ContDiff ℝ 1 (fun _ : Point => s*h) from contDiff_const).smul (field_C1 ε a b c)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hw.locallyLipschitz.locallyLipschitzOn
  have h0 : f 0 = g 0 := by simp [f,g,he.start,hf.start]
  have eq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => W)
    (s := fun _ => f '' I ∪ g '' I) (fun _ _ => hK)
    fc (fun j hj => (hf' j (Ico_subset_Icc_self hj)).hasDerivWithinAt)
    (fun j hj => Or.inl (mem_image_of_mem f (Ico_subset_Icc_self hj)))
    gc (fun j hj => (hg' j (Ico_subset_Icc_self hj)).hasDerivWithinAt)
    (fun j hj => Or.inr (mem_image_of_mem g (Ico_subset_Icc_self hj))) h0
  simpa [f,g] using eq (right_mem_Icc.mpr zero_le_one)

theorem Equation.physical (he : Equation ε a b c d z U) (hd : 0 < d)
    (ht : t ∈ Ioo (-d) d) :
    HasDerivAt (fun q => value U (q/d)) (field ε a b c (value U (t/d))) t := by
  have hm : t/d ∈ Ioo (-1:ℝ) 1 := ⟨(lt_div_iff₀ hd).mpr (by simpa using ht.1),
    (div_lt_iff₀ hd).mpr (by simpa using ht.2)⟩
  have H := (he.deriv hm).scomp t ((hasDerivAt_id' t).div_const d)
  rw [← mul_smul,div_mul_cancel₀ _ hd.ne',one_smul] at H
  exact H

/-- For small times and nearby initial data the solution is jointly smooth.
Two parameterizations serve different roles. Evaluation at the fixed
normalized time 1/2 gives smooth dependence, while varying the normalized
time on a fixed path gives the physical ODE. -/
theorem local_flow (ε a b c : ℝ) (z : Point) {n : ℕ∞ω} (hn : n ≠ 0) :
    ∃ Φ : Params → Point, ContDiffAt ℝ n Φ (0,z) ∧
      ∀ᶠ p in 𝓝 ((0,z) : Params), Φ (0,p.2) = p.2 ∧
        HasDerivAt (fun q => Φ (q,p.2)) (field ε a b c (Φ p)) p.1 := by
  obtain ⟨S,hS,he⟩ := small_paths ε a b c z hn
  change ∀ᶠ p in 𝓝 ((0,z) : Params), Equation ε a b c p.1 p.2 (S p) at he
  let T : Params → Params := fun p => (2*p.1,p.2)
  let Φ : Params → Point := fun p => value (S (T p)) (1/2)
  have ht : ContDiffAt ℝ n T (0,z) := by unfold T;fun_prop
  have hT : T (0,z) = (0,z) := by simp [T]
  have hST : ContDiffAt ℝ n (S ∘ T) (0,z) :=
    ContDiffAt.comp _ (by rw [hT];exact hS) ht
  refine ⟨Φ,(value_smooth n (1/2)).contDiffAt.comp _ hST,?_⟩
  have he' : ∀ᶠ p in 𝓝 ((0,z) : Params), Equation ε a b c (2*p.1) p.2 (S (T p)) :=
    ht.continuousAt.tendsto.eventually (by rw [hT];exact he)
  have h0 : ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ p in 𝓝 ((s,z) : Params),
      Equation ε a b c p.1 p.2 (S p) :=
    (show ContinuousAt (fun j : ℝ => (j,z)) 0 by fun_prop).tendsto.eventually
      (eventually_eventually_nhds.mpr he)
  have hpos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd'⟩ := (hpos.and (h0.filter_mono nhdsWithin_le_nhds)).exists
  have hd'' : ∀ᶠ p in 𝓝 ((0,z) : Params), Equation ε a b c d p.2 (S (d,p.2)) :=
    (show ContinuousAt (fun p : Params => (d,p.2)) (0,z) by fun_prop).tendsto.eventually hd'
  have hi : ∀ᶠ p in 𝓝 ((0,z) : Params), p.1 ∈ Ioo (-d) d :=
    continuousAt_fst.eventually (Ioo_mem_nhds (neg_neg_of_pos hd) hd)
  have eq : ∀ᶠ p in 𝓝 ((0,z) : Params), Φ p = value (S (d,p.2)) (p.1/d) := by
    filter_upwards [he',hd'',hi] with p h₁ h₂ hp
    apply h₁.agree h₂ (by norm_num)
    · exact ⟨(lt_div_iff₀ hd).mpr (by simpa using hp.1),
        (div_lt_iff₀ hd).mpr (by simpa using hp.2)⟩
    · rw [div_mul_cancel₀ _ hd.ne']
      ring
  have eq0 : ∀ᶠ p in 𝓝 ((0,z) : Params), Φ (0,p.2) = value (S (d,p.2)) (0/d) :=
    (show ContinuousAt (fun p : Params => ((0:ℝ),p.2)) (0,z) by fun_prop).tendsto.eventually eq
  filter_upwards [hd'',hi,eq0,eventually_eventually_nhds.mpr eq] with p hd₁ hp hp₀ hpeq
  refine ⟨by rw [hp₀,zero_div,hd₁.start],?_⟩
  rw [hpeq.self_of_nhds]
  exact (hd₁.physical hd hp).congr_of_eventuallyEq
    ((show ContinuousAt (fun j : ℝ => (j,p.2)) p.1 by fun_prop).tendsto.eventually hpeq)

end
end Septic.Time
end
