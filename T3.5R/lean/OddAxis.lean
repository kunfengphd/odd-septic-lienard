import AnalyticEnergy
import SchwarzGlobal

/-! Orientation of the map from time and peak height to the plane.
The proof uses a moving inverse of the flow. It needs neither the variational
equations nor any hypothesis about monotonicity of the axis map. -/
open Rotor.AnalyticFlow Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddAxis

abbrev Plane := ℝ × ℝ
variable {l : Tail} {s t r : ℝ} {k : Knobs} {z : Point} {f : ℝ → Point}

/-- Reverse the clock by translating the old solution, retaining the
original vector field. -/
theorem reverse_segment (h : Segment l s z f) :
    Segment l (-s) (f s) (fun j => f (j+s)) := by
  refine ⟨by simp,?_⟩
  intro j hj
  have hu : j+s ∈ uIcc 0 s := by
    rcases le_total 0 s with hs | hs
    · rw [uIcc_of_le hs]
      rw [uIcc_of_ge (neg_nonpos.mpr hs)] at hj
      constructor <;> linarith [hj.1,hj.2]
    · rw [uIcc_of_ge hs]
      rw [uIcc_of_le (neg_nonneg.mpr hs)] at hj
      constructor <;> linarith [hj.1,hj.2]
  have hd := (h.2 _ hu).scomp_of_eq j ((hasDerivAt_id' j).add_const s) rfl
  rw [one_smul] at hd
  exact hd

theorem inverse_flow (h : available l (s,z)) :
    available l (-s,state l (s,z)) ∧ state l (-s,state l (s,z)) = z := by
  obtain ⟨g,hg⟩ := h
  change Segment l s z g at hg
  rw [hg.eval]
  have rev := reverse_segment hg
  exact ⟨⟨_,rev⟩,rev.eval.trans (by simp [hg.1])⟩

theorem field_nonzero (h : available l (s,z)) (hz : field l z ≠ 0) :
    field l (state l (s,z)) ≠ 0 := by
  intro he
  let w := state l (s,z)
  have ht : Segment l (-s) w (fun _ => w) := by
    refine ⟨rfl,fun j _ => ?_⟩
    change HasDerivAt (fun _ => w) (field l (state l (s,z))) j
    rw [he]
    exact hasDerivAt_const j w
  have hw : z = w := (inverse_flow h).2.symm.trans ht.eval
  apply hz
  rw [hw]
  exact he

def path (l : Tail) (k : Knobs) (p : Plane) :=
  (state l (p.1,peak l (k,p.2))).2

def availableAt (l : Tail) (k : Knobs) (s t : ℝ) :=
  available l (s,peak l (k,t))

def recover (l : Tail) (k : Knobs) (p : ℝ × Plane) :=
  (state l (-p.1,(k,p.2))).2.1 ^ 2 / 2

theorem forward_eq (h : availableAt l k s t) :
    state l (s,peak l (k,t)) = (k,path l k (s,t)) := by
  obtain ⟨g,hg⟩ := h
  change Segment l s (peak l (k,t)) g at hg
  refine Prod.ext ?_ rfl
  rw [hg.eval]
  exact hg.frozen right_mem_uIcc

theorem return_eq (h : availableAt l k s t) :
    available l (-s,(k,path l k (s,t))) ∧
      state l (-s,(k,path l k (s,t))) = peak l (k,t) := by
  have hi := inverse_flow h
  rw [forward_eq h] at hi
  exact hi

theorem path_smooth (h : availableAt l k s t) (ht : 0 < t) :
    ContDiffAt ℝ ω (path l k) (s,t) := by
  obtain ⟨g,hg⟩ := h
  change Segment l s (peak l (k,t)) g at hg
  exact (ContDiffAt.comp (g := state l)
    (f := fun p : Plane => (p.1,peak l (k,p.2))) (s,t) hg.smooth.1
    (contDiffAt_fst.prodMk ((peak_smooth (p := (k,t)) l ht).comp
      (f := fun p : Plane => (k,p.2)) (s,t) (contDiffAt_const.prodMk contDiffAt_snd)))).snd

theorem recover_diff (h : availableAt l k s t) :
    DifferentiableAt ℝ (recover l k) (s,path l k (s,t)) := by
  have hd := (state_analytic (return_eq h).1).differentiableAt
  have H : DifferentiableAt ℝ (fun p : ℝ × Plane => (-p.1,(k,p.2))) (s,path l k (s,t)) := by
    fun_prop
  have hu : DifferentiableAt ℝ (fun p : ℝ × Plane => (state l (-p.1,(k,p.2))).2.1)
      (s,path l k (s,t)) := (hd.comp (s,path l k (s,t)) H).snd.fst
  unfold recover
  fun_prop

theorem restoration (h : availableAt l k s t) (ht : 0 < t) :
    ∀ᶠ p : Plane in 𝓝 (s,t), recover l k (p.1,path l k p) = p.2 := by
  have m : ContinuousAt (fun p : Plane => (p.1,peak l (k,p.2))) (s,t) :=
    continuousAt_fst.prodMk (((peak_smooth (p := (k,t)) l ht).comp
      (f := fun p : Plane => (k,p.2)) (s,t) (contDiffAt_const.prodMk contDiffAt_snd)).continuousAt)
  have he : ∀ᶠ p : Plane in 𝓝 (s,t), availableAt l k p.1 p.2 :=
    m.eventually ((isOpen_available l).eventually_mem h)
  filter_upwards [he,continuousAt_snd.eventually (eventually_gt_nhds ht)] with p hp hp'
  change (state l (-p.1,(k,path l k (p.1,p.2)))).2.1 ^ 2 / 2 = p.2
  rw [(return_eq hp).2]
  change Real.sqrt (2*p.2)^2 / 2 = p.2
  rw [Real.sq_sqrt (mul_pos two_pos hp').le]
  ring

/-- At the turning point translating the return time does not change
the reconstructed height to first order. -/
theorem recover_time (h : availableAt l k s t) :
    fderiv ℝ (recover l k) (s,path l k (s,t)) (1,0) = 0 := by
  let b := path l k (s,t)
  obtain ⟨g,hg⟩ := (return_eq h).1
  change Segment l (-s) (k,b) g at hg
  have hp : HasDerivAt (fun j => (state l (j,(k,b))).2.1) 0 (-s) := by
    have h₁ := (ContinuousLinearMap.snd ℝ Knobs Plane).hasFDerivAt.comp_hasDerivAt (-s)
      hg.smooth.2.self_of_nhds.2
    have h₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (-s) h₁
    change HasDerivAt (fun j => (state l (j,(k,b))).2.1)
      (field l (state l (-s,(k,b)))).2.1 (-s) at h₂
    rw [(show state l (-s,(k,b)) = _ from (return_eq h).2)] at h₂
    simpa [field,peak] using h₂
  have hh : HasDerivAt (fun j => recover l k (j,b)) 0 s := by
    have ht := (((hp.comp s (hasDerivAt_id' s).neg).pow 2).div_const 2)
    simp only [zero_mul,mul_zero,zero_div] at ht
    exact ht
  exact ((recover_diff h).hasFDerivAt.comp_hasDerivAt_of_eq s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s b)) rfl).unique hh



def W (l : Tail) (k : Knobs) (a : Plane) : ℝ :=
  let D := fderiv ℝ (path l k) a
  (D (1,0)).1 * (D (0,1)).2 - (D (1,0)).2 * (D (0,1)).1

theorem tangent (h : availableAt l k s t) (ht : 0 < t) :
    fderiv ℝ (path l k) (s,t) (1,0) = (field l (state l (s,peak l (k,t)))).2 := by
  obtain ⟨g,hg⟩ := h
  change Segment l s (peak l (k,t)) g at hg
  have hd : HasDerivAt (fun j => path l k (j,t)) (fderiv ℝ (path l k) (s,t) (1,0)) s :=
    ((path_smooth ⟨g,hg⟩ ht).analyticAt.differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t)) rfl
  exact hd.unique ((ContinuousLinearMap.snd ℝ Knobs Plane).hasFDerivAt.comp_hasDerivAt s
    hg.smooth.2.self_of_nhds.2)

theorem tangent_ne (h : availableAt l k s t) (ht : 0 < t) :
    fderiv ℝ (path l k) (s,t) (1,0) ≠ 0 := by
  rw [tangent h ht]
  have hz : field l (peak l (k,t)) ≠ 0 := by
    intro he
    have hu := congrArg (fun p : Point => p.2.2) he
    exact (neg_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos two_pos ht)).ne') hu
  intro he
  exact field_nonzero h hz (Prod.ext rfl he)

/-- Two independent directions in the plane, detected by a functional
which vanishes on the first and takes value one on the second. -/
theorem oriented {p q : Plane} (G : Plane →L[ℝ] ℝ)
    (hp : p ≠ 0) (h₁ : G p = 0) (h₂ : G q = 1) : p.1*q.2 - p.2*q.1 ≠ 0 := by
  intro he
  have e₁ : q.1 • p = p.1 • q := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith
  have e₂ : q.2 • p = p.2 • q := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith
  have h₃ := congrArg G e₁
  have h₄ := congrArg G e₂
  simp only [map_smul,smul_eq_mul,h₁,h₂,mul_zero,mul_one] at h₃ h₄
  exact hp (Prod.ext h₃.symm h₄.symm)

theorem W_ne (h : availableAt l k s t) (ht : 0 < t) : W l k (s,t) ≠ 0 := by
  let D := fderiv ℝ (path l k) (s,t)
  let R := fderiv ℝ (recover l k) (s,path l k (s,t))
  let G := R.comp (ContinuousLinearMap.inr ℝ ℝ Plane)
  have hd := (path_smooth h ht).analyticAt.differentiableAt.hasFDerivAt
  have f : HasDerivAt (fun j => path l k (j,t)) (D (1,0)) s :=
    hd.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t)) rfl
  have g : HasDerivAt (fun j => path l k (s,j)) (D (0,1)) t :=
    hd.comp_hasDerivAt_of_eq t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)) rfl
  have rf : HasDerivAt (fun j => recover l k (j,path l k (j,t))) (R (1,D (1,0))) s :=
    (recover_diff h).hasFDerivAt.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk f) rfl
  have rg : HasDerivAt (fun j => recover l k (s,path l k (s,j))) (R (0,D (0,1))) t :=
    (recover_diff h).hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_const t s).prodMk g) rfl
  have ef : (fun j => recover l k (j,path l k (j,t))) =ᶠ[𝓝 s] (fun _ => t) :=
    (show ContinuousAt (fun j => (j,t)) s from continuousAt_id.prodMk continuousAt_const).eventually
      (restoration h ht)
  have eg : (fun j => recover l k (s,path l k (s,j))) =ᶠ[𝓝 t] (fun j => j) :=
    (show ContinuousAt (fun j => (s,j)) t from continuousAt_const.prodMk continuousAt_id).eventually
      (restoration h ht)
  apply oriented (p := D (1,0)) (q := D (0,1)) G (tangent_ne h ht)
  · have hf := rf.unique ((hasDerivAt_const s t).congr_of_eventuallyEq ef)
    have hz : R (1,0) = 0 := recover_time h
    change R (0,D (1,0)) = 0
    rw [show ((0,D (1,0)) : ℝ × Plane) = (1,D (1,0)) - (1,0) by ext <;> simp,
      map_sub,hf,hz,sub_zero]
  · exact rg.unique ((hasDerivAt_id' t).congr_of_eventuallyEq eg)

theorem W_init (l : Tail) (k : Knobs) (ht : 0 < t) : 0 < W l k (0,t) := by
  have h : availableAt l k 0 t := zero_segment l _
  have hd := (path_smooth h ht).analyticAt.differentiableAt.hasFDerivAt
  have g : HasDerivAt (fun j => path l k (0,j)) (fderiv ℝ (path l k) (0,t) (0,1)) t :=
    hd.comp_hasDerivAt_of_eq t ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id' t)) rfl
  have g' : HasDerivAt (fun j => (path l k (0,j)).1)
      (fderiv ℝ (path l k) (0,t) (0,1)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t g
  have hu : HasDerivAt (fun j => (path l k (0,j)).1) (1 / Real.sqrt (2*t)) t := by
    simpa only [path,state_zero,peak] using T35.Shape.sqrt_twice ht
  have he := g'.unique hu
  simp only [W,tangent h ht,state_zero,field,peak,sub_self,he]
  have hp := Real.sqrt_pos.mpr (mul_pos two_pos ht)
  simpa only [zero_mul,zero_sub,neg_mul,neg_neg] using mul_pos hp (one_div_pos.mpr hp)

theorem W_pos (h : availableAt l k s t) (ht : 0 < t) : 0 < W l k (s,t) := by
  have av (j : ℝ) (hj : j ∈ uIcc 0 s) : availableAt l k j t := by
    obtain ⟨g,hg⟩ := h
    exact ⟨g,Segment.restrict hg hj⟩
  have hc : ContinuousOn (fun j => W l k (j,t)) (uIcc 0 s) := by
    intro j hj
    have hd := ((path_smooth (av j hj) ht).fderiv_right (m := 0) (by simp)).continuousAt
    have hf (z : Plane) : ContinuousAt (fun a => fderiv ℝ (path l k) a z) (j,t) :=
      hd.clm_apply continuousAt_const
    have hw : ContinuousAt (W l k) (j,t) :=
      ((hf (1,0)).fst.mul (hf (0,1)).snd).sub ((hf (1,0)).snd.mul (hf (0,1)).fst)
    exact (hw.comp (f := fun i => (i,t)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  by_contra! hn
  have hmem : (0:ℝ) ∈ uIcc (W l k (0,t)) (W l k (s,t)) :=
    mem_uIcc_of_ge hn (W_init l k ht).le
  obtain ⟨j,hj,hz⟩ := intermediate_value_uIcc hc hmem
  exact W_ne (av j hj) ht hz

open Septic

/-- The derivative of one endpoint energy with respect to peak height. -/
def velocity (u : ℝ → ℝ) (t : ℝ) := u t * deriv u t

theorem velocity_regular {u : ℝ → ℝ} (hu : AnalyticAt ℝ u t) (hp : 0 < velocity u t) :
    Flow.Regular (velocity u) t := by
  have ha : AnalyticAt ℝ (velocity u) t := hu.mul hu.deriv
  exact ⟨hp,ha.eventually_analyticAt.mono (fun _ hs => hs.differentiableAt),
    ha.deriv.differentiableAt⟩

theorem slice {g : Data → ℝ} (ha : AnalyticAt ℝ g (k,t)) :
    AnalyticAt ℝ (fun z => g (k,z)) t := by
  have hd : ContDiffAt ℝ ω (fun z : ℝ => (k,z)) t := by fun_prop
  exact ha.comp hd.analyticAt

/-- At an axis hit the time tangent is horizontal. Hence the time adjustment
in the derivative of the hit map disappears from the ordinate component. -/
theorem first_regular {u σ : ℝ} (ht : 0 < t) (h : PhysicalHit l (peak l (k,t)) s u)
    (hs : 0 < σ*s) : Flow.Regular (velocity (fun z => endpoint l σ (k,z))) t := by
  obtain ⟨hτ,hu⟩ := endpoint_regular ht h hs
  apply velocity_regular (slice hu)
  let τ := fun z => duration l σ (k,z)
  let v := fun z => endpoint l σ (k,z)
  have hf := (physical_iff.mp h).1
  have he : τ t = s := duration_eq hf hs
  have av : availableAt l k (τ t) t := by rw [he]; exact hf.existsPath
  let L := fderiv ℝ (path l k) (τ t,t)
  have hv : L (1,0) = (v t,0) := by
    have eq := tangent av ht
    have hx : (state l (τ t,peak l (k,t))).2.1 = 0 := by rw [he]; exact hf.hit
    rw [forward_eq av] at eq hx
    change (path l k (τ t,t)).1 = 0 at hx
    change L (1,0) = ((path l k (τ t,t)).2 -
      friction l k (path l k (τ t,t)).1, -(path l k (τ t,t)).1) at eq
    rw [hx,show friction l k 0 = 0 by simp [friction,high_zero],sub_zero,neg_zero] at eq
    exact eq
  have htau : HasDerivAt τ (deriv τ t) t := (slice hτ).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun z => path l k (τ z,z)) (L (deriv τ t,1)) t :=
    (path_smooth av ht).analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t
      (htau.prodMk (hasDerivAt_id' t)) rfl
  have dv : HasDerivAt v (L (deriv τ t,1)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hp := W_pos av ht
  change 0 < (L (1,0)).1 * (L (0,1)).2 - (L (1,0)).2 * (L (0,1)).1 at hp
  rw [hv] at hp
  have ee : L (deriv τ t,1) = deriv τ t • L (1,0) + L (0,1) := by
    rw [←map_smul,←map_add]
    congr 1
    ext <;> simp
  change 0 < v t * deriv v t
  rw [dv.deriv,ee,hv]
  simpa using hp

def X (l : Tail) (k : Knobs) := velocity (fun z => upper l (k,z))
def Y (l : Tail) (k : Knobs) := velocity (fun z => lower l (k,z))
def D (l : Tail) (k : Knobs) (t : ℝ) := energy l (k,t)

theorem regular (h : (k,t) ∈ domain l) :
    Flow.Regular (X l k) t ∧ Flow.Regular (Y l k) t ∧
    HasDerivAt (D l k) (X l k t - Y l k t) t := by
  obtain ⟨ht,s,r,u,v,hs,hr,h₁,h₂,_⟩ := graph_iff.mpr (show (k,t) ∈ domain l ∧
    displacement l (k,t) = displacement l (k,t) from ⟨h,rfl⟩)
  have ha : 0 < (-1:ℝ)*s := by simpa using hs
  have hb : 0 < (1:ℝ)*r := by simpa using hr
  refine ⟨first_regular ht h₁ ha,first_regular ht h₂ hb,?_⟩
  obtain ⟨_,_,hU,hV,_⟩ := endpoints h
  have du := (slice hU).differentiableAt.hasDerivAt
  have dv := (slice hV).differentiableAt.hasDerivAt
  refine (((du.pow 2).sub (dv.pow 2)).div_const (2:ℝ)).congr_deriv ?_
  simp only [X,Y,velocity,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem axis {I : Set ℝ} {d : ℝ} (hi : I.OrdConnected) (ho : IsOpen I)
    (hd : ∀ t ∈ I, (k,t) ∈ domain l)
    (hl : ∀ t ∈ I, t ≤ d → 0 < Flow.ratioLog (X l k) (Y l k) t) :
    T35.SchwarzGlobal.Axis I (X l k) (Y l k) (D l k) d :=
  ⟨hi,ho,fun _ h => (regular (hd _ h)).1,fun _ h => (regular (hd _ h)).2.1,
    fun _ h => (regular (hd _ h)).2.2,hl⟩

end Rotor.OddAxis
end
