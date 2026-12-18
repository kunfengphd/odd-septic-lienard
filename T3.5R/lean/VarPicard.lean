import AnalyticEnergy

/-!
Analytic solution charts for the odd Lienard family of arbitrary finite degree.
A scalar parameter w varies the high coefficients polynomially.
All five parameters vary jointly with time and initial position.  The proof
extends the normalized Picard construction and compact subdivision in
Septic.Time to the augmented equation and the analytic regularity index.
A list [(j,d,i), ...] contributes the monomials d w^i x^(2j+1).
-/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Rotor.VarFlow
open Septic.Time (Trace integrate primitive_deriv clip clip_val)

abbrev Tail := List (ℕ × ℝ × ℕ)
abbrev Knobs := ℝ × AnalyticFlow.Knobs
abbrev Point := Knobs × ℝ × ℝ
abbrev Path := Knobs × Trace × Trace
abbrev Params := ℝ × Point

def static (l : AnalyticFlow.Tail) : Tail := l.map fun z => (z.1,z.2,0)
def beam (l : AnalyticFlow.Tail) (j : ℕ) : Tail := (j,1,1)::static l
def fixTail (l : Tail) (w : ℝ) : AnalyticFlow.Tail :=
  l.map fun z => (z.1,z.2.1*w^z.2.2)

def high : Tail → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (j,d,i)::l, w, x => d*w^i * x^(2*j+1) + high l w x

def highT : Tail → ℝ → Trace → Trace
  | [], _, _ => 0
  | (j,d,i)::l, w, x => (d*w^i) • x^(2*j+1) + highT l w x

theorem high_read (l : Tail) (w : ℝ) (x : Trace) (s : ℝ) :
    Septic.Time.read (highT l w x) s = high l w (Septic.Time.read x s) := by
  induction l with
  | nil => simp [Septic.Time.read, high, highT]
  | cons jd l ih =>
    rcases jd with ⟨j,d,i⟩
    unfold Septic.Time.read at *
    simp [high, highT, ih]

theorem smooth_high (l : Tail) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : ℝ × ℝ => high l p.1 p.2) := by
  induction l with
  | nil => exact contDiff_const
  | cons jd l ih =>
    rcases jd with ⟨j,d,i⟩
    exact ((contDiff_const.mul (contDiff_fst.pow i)).mul (contDiff_snd.pow (2*j+1))).add ih

theorem smooth_highT (l : Tail) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : ℝ × Trace => highT l p.1 p.2) := by
  induction l with
  | nil => exact contDiff_const
  | cons jd l ih =>
    rcases jd with ⟨j,d,i⟩
    exact (((show ContDiff ℝ n (fun _ : ℝ × Trace => d) from contDiff_const).mul
      (contDiff_fst.pow i)).smul (contDiff_snd.pow (2*j+1))).add ih

def friction (l : Tail) (k : Knobs) (x : ℝ) : ℝ :=
  k.2.1 * (high l k.1 x + k.2.2.1*x^5 + k.2.2.2.1*x^3 + k.2.2.2.2*x)

theorem smooth_friction (l : Tail) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : Knobs × ℝ => friction l p.1 p.2) := by
  have hh : ContDiff ℝ n (fun p : Knobs × ℝ => high l p.1.1 p.2) :=
    (smooth_high l n).comp (contDiff_fst.fst.prodMk contDiff_snd)
  unfold friction
  fun_prop

def field (l : Tail) (p : Point) : Point := (0, p.2.2 - friction l p.1 p.2.1, -p.2.1)

theorem field_C1 (l : Tail) : ContDiff ℝ 1 (field l) := by
  have hh : ContDiff ℝ 1 (fun p : Point => high l p.1.1 p.2.1) :=
    (smooth_high l 1).comp (contDiff_fst.fst.prodMk contDiff_snd.fst)
  unfold field friction
  fun_prop

def constant (p : Point) : Path := (p.1, Septic.Time.constant p.2)

def liftField (l : Tail) (u : Path) : Trace × Trace :=
  (u.2.2 - u.1.2.1 • (highT l u.1.1 u.2.1 + u.1.2.2.1 • u.2.1^5 +
        u.1.2.2.2.1 • u.2.1^3 + u.1.2.2.2.2 • u.2.1), -u.2.1)

def increment (l : Tail) (u : Path) : Path :=
  (0, integrate (liftField l u).1, integrate (liftField l u).2)

def residual (l : Tail) (p : Params × Path) : Path :=
  p.2 - constant p.1.2 - p.1.1 • increment l p.2

theorem smooth_residual (l : Tail) (n : ℕ∞ω) : ContDiff ℝ n (residual l) := by
  have hh : ContDiff ℝ n (fun p : Path => highT l p.1.1 p.2.1) :=
    (smooth_highT l n).comp (contDiff_fst.fst.prodMk contDiff_snd.fst)
  have hl : ContDiff ℝ n (liftField l) := by unfold liftField;fun_prop
  have hu : ContDiff ℝ n (increment l) :=
    contDiff_const.prodMk ((integrate.contDiff.comp hl.fst).prodMk (integrate.contDiff.comp hl.snd))
  have hc : ContDiff ℝ n constant := by unfold constant Septic.Time.constant;fun_prop
  unfold residual
  exact (contDiff_snd.sub (hc.comp contDiff_fst.snd)).sub
    (contDiff_fst.fst.smul (hu.comp contDiff_snd))

theorem small_paths (l : Tail) (z : Point) {n : ℕ∞ω} (hn : n ≠ 0) :
    ∃ S : Params → Path, ContDiffAt ℝ n S (0,z) ∧
      ∀ᶠ p in 𝓝 ((0,z) : Params), S p = constant p.2 + p.1 • increment l (S p) := by
  let R := residual l
  let q : Params := (0,z)
  let p := (q,constant z)
  have hR : ContDiffAt ℝ n R p := (smooth_residual l n).contDiffAt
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
  change S w - constant w.2 - w.1 • increment l (S w) = R p at hw
  rw [show R p = 0 by simp [R,p,q,residual],sub_eq_zero] at hw
  exact (sub_eq_iff_eq_add'.mp hw)

variable {l : Tail} {h s t d : ℝ} {z : Point} {U V : Path}

def value (u : Path) (s : ℝ) : Point := (u.1, Septic.Time.value u.2 s)

theorem value_smooth (n : ℕ∞ω) (s : ℝ) :
    ContDiff ℝ n (fun u : Path => value u s) :=
  contDiff_fst.prodMk ((Septic.Time.value_smooth n s).comp contDiff_snd)

theorem increment_deriv (U : Path) (hs : s ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (value (increment l U)) (field l (value U s)) s := by
  have hvec : field l (value U s) =
      ((0 : Knobs), Septic.Time.read (liftField l U).1 s, Septic.Time.read (liftField l U).2 s) := by
    have hh := high_read l U.1.1 U.2.1 s
    unfold Septic.Time.read at hh
    simp [field,friction,value,Septic.Time.value,Septic.Time.read,liftField,hh,mul_add]
  rw [hvec]
  apply HasDerivAt.congr_of_eventuallyEq
    ((hasDerivAt_const s (0:Knobs)).prodMk ((primitive_deriv (liftField l U).1 s).prodMk
    (primitive_deriv (liftField l U).2 s)))
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with w hw
  change ((0:Knobs),(∫ p in (0:ℝ)..(clip w).val, Septic.Time.read (liftField l U).1 p),
    (∫ p in (0:ℝ)..(clip w).val, Septic.Time.read (liftField l U).2 p)) = _
  rw [clip_val hw]

def Equation (l : Tail) (h : ℝ) (z : Point) (U : Path) :=
  U = constant z + h • increment l U

theorem Equation.value_eq (he : Equation l h z U) :
    value U s = z + h • value (increment l U) s := by
  conv => lhs;rw [show U = _ from he]
  simp [value,Septic.Time.value,Septic.Time.read,constant,Septic.Time.constant,Prod.smul_mk]
  rfl

theorem Equation.start (he : Equation l h z U) : value U 0 = z := by
  rw [he.value_eq]
  have h0 : (clip 0).val = 0 := clip_val (by norm_num)
  have hi : value (increment l U) 0 = 0 := by
    change ((0:Knobs),(∫ p in (0:ℝ)..(clip 0).val, Septic.Time.read (liftField l U).1 p),
      (∫ p in (0:ℝ)..(clip 0).val, Septic.Time.read (liftField l U).2 p)) = _
    rw [h0, intervalIntegral.integral_same, intervalIntegral.integral_same]
    rfl
  rw [hi,smul_zero,add_zero]

theorem Equation.deriv (he : Equation l h z U) (hs : s ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (value U) (h • field l (value U s)) s := by
  exact ((increment_deriv (l := l) U hs).const_smul h
    |>.const_add z).congr_of_eventuallyEq (Eventually.of_forall fun _ => he.value_eq)

/-- A rescaled path on a common unit interval. -/
theorem Equation.scale (he : Equation l h z U)
    (hs : s ∈ Ioo (-1:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun q => value U (s*q)) ((s*h) • field l (value U (s*t))) t := by
  have hi : s*t ∈ Ioo (-1:ℝ) 1 := by
    rcases le_total s 0 with hp | hp
    · constructor <;> nlinarith [hs.1,ht.1,ht.2]
    · constructor <;> nlinarith [hs.2,ht.1,ht.2]
  have hh : HasDerivAt (fun q => s*q) s t := by
    simpa using (hasDerivAt_id' t).const_mul s
  rw [mul_smul]
  exact (he.deriv hi).scomp t hh

theorem Equation.agree (he : Equation l h z U) (hf : Equation l d z V)
    (hs : s ∈ Ioo (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1) (hm : s*h = t*d) :
    value U s = value V t := by
  let I := Icc (0:ℝ) 1
  let f := fun q => value U (s*q)
  let g := fun q => value V (t*q)
  let W := fun p => (s*h) • field l p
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
    (show ContDiff ℝ 1 (fun _ : Point => s*h) from contDiff_const).smul (field_C1 l)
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

theorem Equation.physical (he : Equation l d z U) (hd : 0 < d)
    (ht : t ∈ Ioo (-d) d) :
    HasDerivAt (fun q => value U (q/d)) (field l (value U (t/d))) t := by
  have hm : t/d ∈ Ioo (-1:ℝ) 1 := ⟨(lt_div_iff₀ hd).mpr (by simpa using ht.1),
    (div_lt_iff₀ hd).mpr (by simpa using ht.2)⟩
  have H := (he.deriv hm).scomp t ((hasDerivAt_id' t).div_const d)
  rw [← mul_smul,div_mul_cancel₀ _ hd.ne',one_smul] at H
  exact H

/-- For small times and nearby initial data the solution is jointly smooth.
Two parameterizations serve different roles. Evaluation at the fixed
normalized time 1/2 gives smooth dependence, while varying the normalized
time on a fixed path gives the physical ODE. -/
theorem local_flow (l : Tail) (z : Point) {n : ℕ∞ω} (hn : n ≠ 0) :
    ∃ Φ : Params → Point, ContDiffAt ℝ n Φ (0,z) ∧
      ∀ᶠ p in 𝓝 ((0,z) : Params), Φ (0,p.2) = p.2 ∧
        HasDerivAt (fun q => Φ (q,p.2)) (field l (Φ p)) p.1 := by
  obtain ⟨S,hS,he⟩ := small_paths l z hn
  change ∀ᶠ p in 𝓝 ((0,z) : Params), Equation l p.1 p.2 (S p) at he
  let T : Params → Params := fun p => (2*p.1,p.2)
  let Φ : Params → Point := fun p => value (S (T p)) (1/2)
  have ht : ContDiffAt ℝ n T (0,z) := by unfold T;fun_prop
  have hT : T (0,z) = (0,z) := by simp [T]
  have hST : ContDiffAt ℝ n (S ∘ T) (0,z) :=
    ContDiffAt.comp _ (by rw [hT];exact hS) ht
  refine ⟨Φ,(value_smooth n (1/2)).contDiffAt.comp _ hST,?_⟩
  have he' : ∀ᶠ p in 𝓝 ((0,z) : Params), Equation l (2*p.1) p.2 (S (T p)) :=
    ht.continuousAt.tendsto.eventually (by rw [hT];exact he)
  have h0 : ∀ᶠ s in 𝓝 (0:ℝ), ∀ᶠ p in 𝓝 ((s,z) : Params),
      Equation l p.1 p.2 (S p) :=
    (show ContinuousAt (fun j : ℝ => (j,z)) 0 by fun_prop).tendsto.eventually
      (eventually_eventually_nhds.mpr he)
  have hpos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hd'⟩ := (hpos.and (h0.filter_mono nhdsWithin_le_nhds)).exists
  have hd'' : ∀ᶠ p in 𝓝 ((0,z) : Params), Equation l d p.2 (S (d,p.2)) :=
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

variable {r : ℝ} {f g : ℝ → Point} {Φ : Params → Point}

def Along (l : Tail) (f : ℝ → Point) (s : ℝ) :=
  HasDerivAt f (field l (f s)) s

def Segment (l : Tail) (s : ℝ) (z : Point) (f : ℝ → Point) :=
  f 0 = z ∧ ∀ j ∈ uIcc 0 s, Along l f j

def available (l : Tail) (p : Params) := ∃ f, Segment l p.1 p.2 f

def state (l : Tail) (p : Params) :=
  (Classical.epsilon (Segment l p.1 p.2)) p.1

theorem Segment.unique (h : Segment l s z f) (k : Segment l s z g) :
    f s = g s := by
  let I := uIcc 0 s
  have fc : ContinuousOn f I := fun q hq => (h.2 q hq).continuousAt.continuousWithinAt
  have gc : ContinuousOn g I := fun q hq => (k.2 q hq).continuousAt.continuousWithinAt
  have hc : IsCompact (f '' I ∪ g '' I) :=
    (isCompact_uIcc.image_of_continuousOn fc).union (isCompact_uIcc.image_of_continuousOn gc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (field_C1 l).locallyLipschitz.locallyLipschitzOn
  have h0 : f 0 = g 0 := h.1.trans k.1.symm
  have hf := h.2
  have hg := k.2
  unfold I at fc gc hK
  rcases le_total 0 s with hp | hp
  · rw [uIcc_of_le hp] at fc gc hK hf hg
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field l)
      (s := fun _ => f '' Icc 0 s ∪ g '' Icc 0 s) (fun _ _ => hK)
      fc (fun j hj => (hf j (Ico_subset_Icc_self hj)).hasDerivWithinAt)
      (fun j hj => Or.inl (mem_image_of_mem f (Ico_subset_Icc_self hj)))
      gc (fun j hj => (hg j (Ico_subset_Icc_self hj)).hasDerivWithinAt)
      (fun j hj => Or.inr (mem_image_of_mem g (Ico_subset_Icc_self hj))) h0
      (right_mem_Icc.mpr hp)
  · rw [uIcc_of_ge hp] at fc gc hK hf hg
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => field l)
      (s := fun _ => f '' Icc s 0 ∪ g '' Icc s 0) (fun _ _ => hK)
      fc (fun j hj => (hf j (Ioc_subset_Icc_self hj)).hasDerivWithinAt)
      (fun j hj => Or.inl (mem_image_of_mem f (Ioc_subset_Icc_self hj)))
      gc (fun j hj => (hg j (Ioc_subset_Icc_self hj)).hasDerivWithinAt)
      (fun j hj => Or.inr (mem_image_of_mem g (Ioc_subset_Icc_self hj))) h0
      (left_mem_Icc.mpr hp)

theorem Segment.eval (h : Segment l s z f) : state l (s,z) = f s :=
  Segment.unique (Classical.epsilon_spec (p := Segment l s z) ⟨f,h⟩) h

theorem Segment.restrict (h : Segment l s z f) (ht : t ∈ uIcc 0 s) :
    Segment l t z f := ⟨h.1,fun j hj => h.2 j (uIcc_subset_uIcc left_mem_uIcc ht hj)⟩

def splice (f g : ℝ → Point) (r : ℝ) (p : ℝ) : Point := if p ≤ r then f p else g p

theorem along_within {S : Set ℝ} (h : Along l f s) (he : EqOn g f S) (hs : s ∈ S) :
    HasDerivWithinAt g (field l (g s)) S s := by
  rw [he hs]
  exact h.hasDerivWithinAt.congr_of_mem he hs

theorem splice_eq (h : f r = g r) (hl : s ≤ r) (hu : r ≤ t)
    (hf : ∀ j ∈ Icc s r, Along l f j)
    (hg : ∀ j ∈ Icc r t, Along l g j) :
    (splice f g r s = f s ∧ splice f g r t = g t) ∧
      ∀ j ∈ Icc s t, Along l (splice f g r) j := by
  have left : EqOn (splice f g r) f (Iic r) := fun _ hp => ite_eq_left hp
  have right : EqOn (splice f g r) g (Ici r) := by
    intro p hp
    unfold splice
    split
    · next hpr => rw [le_antisymm hpr hp,h]
    · rfl
  refine ⟨⟨left hl,right hu⟩,?_⟩
  intro p hp
  rcases lt_trichotomy p r with hpr | rfl | hpr
  · exact (along_within (hf p ⟨hp.1,hpr.le⟩) left hpr.le).hasDerivAt (Iic_mem_nhds hpr)
  · have L := along_within (hf p ⟨hl,le_rfl⟩) left (mem_Iic.mpr le_rfl)
    have R := along_within (hg p ⟨le_rfl,hu⟩) right (mem_Ici.mpr le_rfl)
    have D := L.union R
    rw [Iic_union_Ici] at D
    exact D.hasDerivAt univ_mem
  · exact (along_within (hg p ⟨hpr.le,hp.2⟩) right hpr.le).hasDerivAt (Ici_mem_nhds hpr)

theorem Segment.extend (h : Segment l s z f) (hg : g s = f s)
    (hp : (0 ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ 0))
    (he : ∀ j ∈ uIcc s t, Along l g j) :
    available l (t,z) ∧ state l (t,z) = g t := by
  have hf := h.2
  rcases hp with ⟨hs,ht⟩ | ⟨ht,hs⟩
  · rw [uIcc_of_le hs] at hf
    rw [uIcc_of_le ht] at he
    obtain ⟨⟨hl,hr⟩,hsol⟩ := splice_eq hg.symm hs ht hf he
    have hn : Segment l t z (splice f g s) :=
      ⟨hl.trans h.1,by rw [uIcc_of_le (hs.trans ht)];exact hsol⟩
    exact ⟨⟨_,hn⟩,hn.eval.trans hr⟩
  · rw [uIcc_of_ge hs] at hf
    rw [uIcc_of_ge ht] at he
    obtain ⟨⟨hl,hr⟩,hsol⟩ := splice_eq hg ht hs he hf
    have hn : Segment l t z (splice g f s) :=
      ⟨hr.trans h.1,by rw [uIcc_of_ge (ht.trans hs)];exact hsol⟩
    exact ⟨⟨_,hn⟩,hn.eval.trans hl⟩

def Box (l : Tail) (d : ℝ) (z : Point) (Φ : Params → Point) :=
  ∀ᶠ w in 𝓝 z, ∀ j ∈ Ioo (-d) d, Φ (0,w) = w ∧ ContDiffAt ℝ ω Φ (j,w) ∧
    Along l (fun p => Φ (p,w)) j

theorem uniform_box (l : Tail) {K : Set Point} (hk : IsCompact K) :
    ∃ d > 0, ∀ w ∈ K, ∃ Φ, Box l d w Φ := by
  have ev : ∀ᶠ d in 𝓝 (0:ℝ), ∀ w ∈ K, ∃ Φ, Box l d w Φ := by
    apply hk.eventually_forall_of_forall_eventually
    intro w _
    obtain ⟨Φ,hΦ,h⟩ := local_flow l w (n := ω) (by simp)
    have H := h.and (hΦ.eventually (by simp))
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp H
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hU
    have hw := eventually_eventually_nhds.mpr (eventually_mem_set.mpr hV)
    filter_upwards [continuousAt_fst.eventually (eventually_lt_nhds hδ),
      continuousAt_snd.eventually hw] with p hp hq
    refine ⟨Φ,?_⟩
    filter_upwards [hq] with q hq'
    intro j hj
    have hj' : j ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_lt_neg hp).trans hj.1,hj.2.trans hp⟩
    have hv := hUV (show (j,q) ∈ U ×ˢ V from ⟨hδ' hj',hq'⟩)
    exact ⟨hv.1.1,hv.2,hv.1.2⟩
  have hn : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  exact (hn.and (ev.filter_mono nhdsWithin_le_nhds)).exists

def Ready (l : Tail) (s : ℝ) (z : Point) :=
  ContDiffAt ℝ ω (fun w => state l (s,w)) z ∧
    ∀ᶠ w in 𝓝 z, available l (s,w)

def Good (l : Tail) (s : ℝ) (z : Point) :=
  ContDiffAt ℝ ω (state l) (s,z) ∧
    ∀ᶠ p in 𝓝 ((s,z) : Params), available l p ∧
      Along l (fun q => state l (q,p.2)) p.1

theorem zero_segment (l : Tail) (z : Point) : available l (0,z) := by
  obtain ⟨g,hg,δ,hδ,h⟩ :=
    ((field_C1 l).contDiffAt (x := z)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨g,hg,?_⟩
  change ∀ j ∈ uIcc (0:ℝ) 0, Along l g j
  rw [uIcc_self]
  rintro _ rfl'
  rw [mem_singleton_iff.mp rfl']
  exact h 0 ⟨by linarith,by linarith⟩

theorem state_zero (l : Tail) (z : Point) : state l (0,z) = z := by
  obtain ⟨g,hg⟩ := zero_segment l z
  exact hg.eval.trans hg.1

theorem ready_zero (l : Tail) (z : Point) : Ready l 0 z := by
  refine ⟨?_,Eventually.of_forall (zero_segment l)⟩
  simp only [state_zero]
  exact contDiffAt_id

theorem Good.ready (h : Good l s z) : Ready l s z := by
  have ht : ContDiffAt ℝ ω (fun w => (s,w)) z := by fun_prop
  exact ⟨ContDiffAt.comp (g := state l) _ h.1 ht,
    ht.continuousAt.tendsto.eventually (h.2.mono fun _ hp => hp.1)⟩

theorem shifted (h : Along l f (s-t)) : Along l (fun j => f (j-t)) s := by
  have hd : HasDerivAt (fun j => j-t) 1 s := (hasDerivAt_id' s).sub_const t
  have he := HasDerivAt.scomp_of_eq s h hd rfl
  rw [one_smul] at he
  exact he

theorem Ready.advance (h : Ready l s z) (hd : 0 < d)
    (H : Box l d (state l (s,z)) Φ)
    (ht : |t-s| < d) (hs : s = 0 ∨ 0 ≤ s ∧ s < t ∨ t < s ∧ s ≤ 0) :
    Good l t z := by
  let R := fun w => state l (s,w)
  let P := fun p : Params => (p.1-s,R p.2)
  have hR : ContDiffAt ℝ ω R z := h.1
  have hp : ContDiffAt ℝ ω P (t,z) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk
      (ContDiffAt.comp (g := R) (f := Prod.snd) (t,z) hR contDiffAt_snd)
  have hi : t-s ∈ Ioo (-d) d := abs_lt.mp ht
  have he : ∀ᶠ p in 𝓝 ((t,z) : Params), (0 ≤ s ∧ s ≤ p.1) ∨ (p.1 ≤ s ∧ s ≤ 0) := by
    rcases hs with rfl | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Eventually.of_forall fun _ => (le_total _ _).imp (fun a => ⟨le_rfl,a⟩) (fun a => ⟨a,le_rfl⟩)
    · have hlt : ∀ᶠ p in 𝓝 ((t,z) : Params), s < p.1 :=
        continuousAt_fst.eventually (eventually_gt_nhds hb)
      exact hlt.mono fun _ hj => Or.inl ⟨ha,hj.le⟩
    · have hlt : ∀ᶠ p in 𝓝 ((t,z) : Params), p.1 < s :=
        continuousAt_fst.eventually (eventually_lt_nhds ha)
      exact hlt.mono fun _ hj => Or.inr ⟨hj.le,hb⟩
  have hj : ∀ᶠ p in 𝓝 ((t,z) : Params), p.1-s ∈ Ioo (-d) d :=
    (continuousAt_fst.sub continuousAt_const).eventually (isOpen_Ioo.eventually_mem hi)
  have hn : ∀ᶠ p in 𝓝 ((t,z) : Params), available l p ∧
      state l p = Φ (P p) ∧ Along l (fun j => Φ (j-s,R p.2)) p.1 := by
    filter_upwards [he,hj,continuousAt_snd.eventually h.2,
      continuousAt_snd.eventually (hR.continuousAt.eventually H)] with p hor hi' hw hv
    obtain ⟨g,hg⟩ := hw
    have h0 : Φ (s-s,R p.2) = g s := by
      rw [sub_self,(hv _ hi').1]
      exact hg.eval
    have sub : ∀ j ∈ uIcc s p.1, j-s ∈ Ioo (-d) d := by
      intro j hj'
      rcases le_total s p.1 with hle | hle
      · rw [uIcc_of_le hle] at hj'
        exact ⟨by linarith [hj'.1],by linarith [hj'.2,hi'.2]⟩
      · rw [uIcc_of_ge hle] at hj'
        exact ⟨by linarith [hj'.1,hi'.1],by linarith [hj'.2]⟩
    have ext := hg.extend (g := fun j => Φ (j-s,R p.2)) h0 hor
      (fun j hj' => shifted (f := fun q => Φ (q,R p.2)) (hv _ (sub j hj')).2.2)
    exact ⟨ext.1,ext.2,shifted (f := fun q => Φ (q,R p.2)) (hv _ hi').2.2⟩
  have eq : state l =ᶠ[𝓝 ((t,z) : Params)] Φ ∘ P := hn.mono fun _ hw => hw.2.1
  refine ⟨(ContDiffAt.comp (g := Φ) (f := P) (t,z) (H.self_of_nhds _ hi).2.1 hp).congr_of_eventuallyEq eq,?_⟩
  filter_upwards [hn,eventually_eventually_nhds.mpr eq] with p hw hq
  refine ⟨hw.1,?_⟩
  change HasDerivAt (fun q => state l (q,p.2)) (field l (state l p)) p.1
  rw [hw.2.1]
  have hder : HasDerivAt (fun q => Φ (q-s,R p.2)) (field l (Φ (P p))) p.1 := hw.2.2
  have hmatch : (fun q => state l (q,p.2)) =ᶠ[𝓝 p.1] (fun q => Φ (q-s,R p.2)) :=
    (show ContinuousAt (fun q => (q,p.2)) p.1 by fun_prop).tendsto.eventually hq
  exact hder.congr_of_eventuallyEq hmatch

theorem Segment.smooth (h : Segment l s z f) :
    ContDiffAt ℝ ω (state l) (s,z) ∧
    ∀ᶠ p in 𝓝 ((s,z) : Params), available l p ∧
      Along l (fun q => state l (q,p.2)) p.1 := by
  have hc : ContinuousOn f (uIcc 0 s) := fun j hj => (h.2 j hj).continuousAt.continuousWithinAt
  obtain ⟨d,hd,H⟩ := uniform_box l (isCompact_uIcc.image_of_continuousOn hc)
  have B (j) (hj : j ∈ uIcc 0 s) : ∃ Φ, Box l d (state l (j,z)) Φ := by
    rw [(h.restrict hj).eval]
    exact H _ (mem_image_of_mem f hj)
  obtain ⟨Φ,hΦ⟩ := B _ left_mem_uIcc
  have small (t : ℝ) (ht : |t| ≤ d/2) : Good l t z :=
    (ready_zero l z).advance hd hΦ (by rw [sub_zero];linarith) (Or.inl rfl)
  have iter (n : ℕ) : ∀ t ∈ uIcc 0 s, |t| ≤ n*(d/2) → Good l t z := by
    induction n with
    | zero =>
      intro t _ ht
      rw [Nat.cast_zero,zero_mul] at ht
      exact small _ (by linarith)
    | succ n ih =>
      intro t ht hn
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      by_cases hp : |t| ≤ d/2
      · exact small _ hp
      rw [not_le] at hp
      rcases le_total 0 t with h₁ | h₁
      · rw [abs_of_nonneg h₁] at hn hp
        have hj : t - d/2 ∈ uIcc 0 s := by
          apply uIcc_subset_uIcc left_mem_uIcc ht
          rw [uIcc_of_le h₁]
          exact ⟨by linarith,by linarith⟩
        obtain ⟨Ψ,hΨ⟩ := B _ hj
        exact (ih _ hj (by rw [abs_of_pos (by linarith : 0 < t - d/2)];linarith)).ready.advance
          hd hΨ (abs_lt.mpr ⟨by linarith,by linarith⟩) (Or.inr (Or.inl ⟨by linarith,by linarith⟩))
      · rw [abs_of_nonpos h₁] at hn hp
        have hj : t + d/2 ∈ uIcc 0 s := by
          apply uIcc_subset_uIcc left_mem_uIcc ht
          rw [uIcc_of_ge h₁]
          exact ⟨by linarith,by linarith⟩
        obtain ⟨Ψ,hΨ⟩ := B _ hj
        exact (ih _ hj (by rw [abs_of_neg (by linarith : t + d/2 < 0)];linarith)).ready.advance
          hd hΨ (abs_lt.mpr ⟨by linarith,by linarith⟩) (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
  obtain ⟨n,hn⟩ := exists_nat_gt (|s| / (d/2))
  exact iter n s right_mem_uIcc ((div_lt_iff₀ (half_pos hd)).mp hn).le


/-- Analyticity holds on the full open set of realized times. -/
theorem state_analytic {p : Params} (hp : available l p) :
    AnalyticAt ℝ (state l) p := by
  obtain ⟨g,hg⟩ := hp
  exact hg.smooth.1.analyticAt

theorem isOpen_available (l : Tail) : IsOpen {p | available l p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨g,hg⟩
  exact hg.smooth.2.mono fun _ hw => hw.1

theorem high_zero (l : Tail) (w : ℝ) : high l w 0 = 0 := by
  induction l with
  | nil => rfl
  | cons jd l ih =>
    rcases jd with ⟨j,d,i⟩
    simp [high,ih]

/-- A transverse axis hit determines a locally unique analytic time
and an analytic outgoing state as functions of all seven initial variables. -/
theorem Segment.axis (h : Segment l s z f) (hx : (f s).2.1 = 0)
    (hy : (f s).2.2 ≠ 0) :
    ∃ τ : Point → ℝ, τ z = s ∧ ContDiffAt ℝ ω τ z ∧
      ContDiffAt ℝ ω (fun w => state l (τ w,w)) z ∧
      (∀ᶠ w in 𝓝 z, available l (τ w,w) ∧ (state l (τ w,w)).2.1 = 0) ∧
      ∀ᶠ p in 𝓝 ((s,z) : Params), (state l p).2.1 = 0 ↔ τ p.2 = p.1 := by
  let F := fun q : Point × ℝ => (state l (q.2,q.1)).2.1
  have hf : ContDiffAt ℝ ω F (z,s) :=
    (ContDiffAt.comp (g := state l) (f := fun q : Point × ℝ => (q.2,q.1)) (z,s)
      h.smooth.1 (contDiffAt_snd.prodMk contDiffAt_fst)).snd.fst
  have hz : F (z,s) = 0 := by simp [F,h.eval,hx]
  have hd : HasDerivAt (fun j => F (z,j)) (f s).2.2 s := by
    have h₁ := (ContinuousLinearMap.snd ℝ Knobs (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
      h.smooth.2.self_of_nhds.2
    have h₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h₁
    change HasDerivAt (fun j => F (z,j)) (field l (state l (s,z))).2.1 s at h₂
    rw [h.eval] at h₂
    simpa [field,friction,hx,high_zero] using h₂
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hs : HasFDerivAt (fun j => F (z,j))
      (fderiv ℝ F (z,s) ∘L .inr ℝ Point ℝ) s :=
    HasFDerivAt.comp (g := F) s (hf.differentiableAt hn).hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z s)
  have hi : (fderiv ℝ F (z,s) ∘L .inr ℝ Point ℝ).IsInvertible := by
    rw [hs.unique (hd.hasFDerivAt_equiv hy)]
    exact ContinuousLinearMap.isInvertible_equiv
  let τ := hf.implicitFunction hn hi
  have he : τ z = s := hf.implicitFunction_apply_self hn hi
  have hc : ContDiffAt ℝ ω τ z := hf.contDiffAt_implicitFunction hn hi
  have hp : ContDiffAt ℝ ω (fun w => (τ w,w)) z := hc.prodMk contDiffAt_id
  have ht := hp.continuousAt.tendsto
  rw [he] at ht
  refine ⟨τ,he,hc,ContDiffAt.comp (g := state l) (f := fun w => (τ w,w)) z
    (by rw [he]; exact h.smooth.1) hp,?_,?_⟩
  · filter_upwards [ht.eventually h.smooth.2, hf.eventually_apply_implicitFunction hn hi] with w hw hw'
    exact ⟨hw.1,hw'.trans hz⟩
  · have hc' : ContinuousAt (fun p : Params => (p.2,p.1)) (s,z) := by fun_prop
    filter_upwards [hc'.tendsto.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hi)]
      with p hh
    change F (p.2,p.1) = F (z,s) ↔ τ p.2 = p.1 at hh
    rw [hz] at hh
    exact hh

end Rotor.VarFlow
