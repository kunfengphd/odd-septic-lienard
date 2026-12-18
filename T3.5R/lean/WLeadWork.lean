import VarEnergy
import WLeadParam
open Set Filter intervalIntegral
open scoped Topology
noncomputable section
namespace Rotor.WLead
open VarFlow

def powerLoss (l : Tail) (k : Knobs) (x : ℝ) : ℝ :=
  x * (high l k.1 x + k.2.2.1*x^5 + k.2.2.2.1*x^3 + k.2.2.2.2*x)
def integrand (l : Tail) (σ : ℝ) (p : Data) (u : ℝ) :=
  duration l σ p * powerLoss l p.1 (state l (u * duration l σ p, peak l p)).2.1
def cost (l : Tail) (σ : ℝ) (p : Data) := ∫ u in (0:ℝ)..1, integrand l σ p u
def work (l : Tail) (p : Data) := cost l 1 p - cost l (-1) p

structure Flight (l : Tail) (σ : ℝ) (p : Data) : Prop where
  height : 0 < p.2
  first : First l (peak l p) (duration l σ p)
  smooth : ContinuousAt (duration l σ) p

variable {p : Data} {l : Tail} {s σ y u : ℝ}

theorem flight (hp : 0 < p.2) (h : PhysicalHit l (peak l p) s y) (hs : 0 < σ*s) :
    Flight l σ p := by
  refine ⟨hp,?_,(endpoint_regular hp h hs).1.continuousAt⟩
  have h' := (physical_iff.mp h).1
  rw [duration_eq h' hs]
  exact h'

theorem flights (hp : p ∈ domain l) : Flight l (-1) p ∧ Flight l 1 p := by
  obtain ⟨_,ht,_,_,_,_,hs,hr,h,k,_⟩ := hp
  exact ⟨flight ht h (by simpa using hs),flight ht k (by simpa using hr)⟩

theorem loss_continuous (l : Tail) :
    Continuous (fun q : Knobs × ℝ => powerLoss l q.1 q.2) := by
  have hc : Continuous (fun q : Knobs × ℝ => high l q.1.1 q.2) :=
    (smooth_high l 1).continuous.comp (continuous_fst.fst.prodMk continuous_snd)
  unfold powerLoss
  fun_prop

theorem Flight.continuous (h : Flight l σ p) (hu : u ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun q : Data × ℝ => integrand l σ q.1 q.2) (p,u) := by
  obtain ⟨g,hg⟩ := h.first.existsPath
  change Segment l (duration l σ p) (peak l p) g at hg
  have ht : ContinuousAt (fun q : Data × ℝ => duration l σ q.1) (p,u) :=
    h.smooth.comp (f := Prod.fst) (x := (p,u)) continuousAt_fst
  have hx : ContinuousAt (fun q : Data × ℝ =>
      state l (q.2*duration l σ q.1,peak l q.1)) (p,u) :=
    (hg.restrict (scaled_mem hu _)).smooth.1.continuousAt.comp
      (f := fun q : Data × ℝ => (q.2*duration l σ q.1,peak l q.1)) (x := (p,u))
      ((continuousAt_snd.mul ht).prodMk ((peak_smooth l h.height).continuousAt.comp
        (x := (p,u)) (f := Prod.fst) continuousAt_fst))
  exact ht.mul ((loss_continuous l).continuousAt.comp (x := (p,u))
    (f := fun q : Data × ℝ => (q.1.1,(state l (q.2*duration l σ q.1,peak l q.1)).2.1))
    (continuousAt_fst.fst.prodMk hx.snd.fst))

theorem Flight.integrable (h : Flight l σ p) :
    IntervalIntegrable (integrand l σ p) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro u hu
  exact ((h.continuous hu).comp (f := fun v => (p,v))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

theorem work_continuous (hp : p ∈ domain l) : ContinuousAt (work l) p := by
  have hh := (domain_open l).mem_nhds hp
  have h₁ : ContinuousAt (cost l 1) p := parametric_unit
    (fun _ hu => (flights hp).2.continuous hu)
    (by filter_upwards [hh] with q hq; exact (flights hq).2.integrable)
  have h₂ : ContinuousAt (cost l (-1)) p := parametric_unit
    (fun _ hu => (flights hp).1.continuous hu)
    (by filter_upwards [hh] with q hq; exact (flights hq).1.integrable)
  exact h₁.sub h₂

def kinetic (v : ℝ × ℝ) : ℝ := (v.1^2+v.2^2)/2

theorem Flight.energy (h : Flight l σ p) :
    (endpoint l σ p)^2/2 - kinetic (peak l p).2 = -p.1.2.1 * cost l σ p := by
  let τ := duration l σ p
  obtain ⟨g,hg⟩ := h.first.existsPath
  change Segment l τ (peak l p) g at hg
  let E := fun u => kinetic (g (u*τ)).2
  have h₁ : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt E (-p.1.2.1 * integrand l σ p u) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have m := scaled_mem hu τ
    have hd := hg.planar m
    have dx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (u*τ) hd
    have dy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (u*τ) hd
    have he := (((dx.pow 2).add (dy.pow 2)).div_const 2).scomp u
      (show HasDerivAt (fun v => v*τ) τ u by simpa using (hasDerivAt_id' u).mul_const τ)
    unfold integrand
    rw [(hg.restrict m).eval]
    convert! he using 1
    simp only [smul_eq_mul,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
      Function.comp_apply,peak,friction,powerLoss,τ]
    ring
  have hi : IntervalIntegrable (fun u => -p.1.2.1 * integrand l σ p u)
      MeasureTheory.volume 0 1 := h.integrable.const_mul _
  have he := integral_eq_sub_of_hasDerivAt h₁ hi
  have hit : (g τ).2.1 = 0 := by rw [← hg.eval]; exact h.first.hit
  have val : endpoint l σ p = (g τ).2.2 := by
    unfold endpoint ordinate
    rw [hg.eval]
  rw [integral_const_mul] at he
  rw [val]
  simpa only [E,one_mul,zero_mul,hg.1,kinetic,hit,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add,cost] using he.symm

theorem energy_work (hp : p ∈ domain l) : energy l p = p.1.2.1 * work l p := by
  obtain ⟨hu,hv⟩ := flights hp
  unfold energy upper lower work
  linarith [hu.energy,hv.energy]
end Rotor.WLead
end
