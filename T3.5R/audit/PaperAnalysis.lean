import MomentExtraComplete
import FoldExtraResult
import NonicExtraResult
import WLeadAsymptotics
import MCorrectionPhysical
import MCorrectionTilt
import SepticSaddle

/-! Explicit changes of variables for Sections 5–7 of the paper. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Rotor.PaperAnalysis
open OddOrbit OddRotate OddSharp DGlobal MGrad

variable {μ : Model} {t c : ℝ} {j : ℕ} {C U : ℝ → ℝ}

/-- The monomial perturbation describes the actual physical fold whenever
the perturbed vector field is the one in the specified family. -/
theorem identify_direction (g : Germ μ t j C U) (hc : 0 < μ.c)
    (m : ℝ → Model) (hm : ∀ w, coeff (m w))
    (hf : ∀ w x, VarFlow.friction (VarFlow.beam μ.tail j)
      (w,μ.ε,μ.a,μ.b,C w) x = force (vary (m w) (C w)) x) :
    ∀ᶠ w in 𝓝 0, Diagram (vary (m w)) (C w) := by
  have hc' : 0 < C 0 := by rw [g.base]; exact hc
  filter_upwards [g.stationary,g.smooth.continuousAt.eventually (eventually_gt_nhds hc')]
    with w hs hw
  let M := vary (m w) (C w)
  have hfr : ∀ x, VarFlow.friction (VarFlow.beam μ.tail j)
      (w,μ.ε,μ.a,μ.b,C w) x = AnalyticFlow.friction M.tail (knobs M) x := hf w
  have hl : live M (U w) := (VarFlow.same_domain hfr).mp hs.1
  have he : (fun s => fieldE μ j ((w,C w),s)) =ᶠ[𝓝 (U w)] E M := by
    filter_upwards [(live_open M).mem_nhds hl] with s h
    exact VarFlow.same_energy hfr h
  exact (hm w).cSweep.diagram ⟨hw,U w,hl,he.eq_of_nhds.symm.trans hs.2.1,
    he.deriv_eq.symm.trans hs.2.2⟩

/-- Eq. (slope) for the physical thresholds in the a and b directions.
The last inequality is in peak amplitude rather than squared height. -/
theorem fold_slopes (h : coeff μ) (hf : Fold (vary μ) c) :
    ∃ (t : ℝ) (A B : ℝ → ℝ), critical (vary μ c) t ∧ A 0 = c ∧ B 0 = c ∧
      AnalyticAt ℝ A 0 ∧ AnalyticAt ℝ B 0 ∧
      (∀ᶠ w in 𝓝 (0:ℝ), Diagram (vary (adjust μ (μ.a+w) μ.b 0)) (A w) ∧
        Diagram (vary (adjust μ μ.a (μ.b+w) 0)) (B w)) ∧
      deriv B 0 < 0 ∧ (deriv B 0)^2 < -deriv A 0 ∧
      √(MMoment.maximum (rawMoments (vary μ c) t) 1) < √(2*t) := by
  obtain ⟨t,ht,hm,hg,hd⟩ := section_five h hf
  obtain ⟨A,U,hA⟩ := hg 2
  obtain ⟨B,V,hB⟩ := hg 1
  have ha := identify_direction hA hf.1 (fun w => adjust μ (μ.a+w) μ.b 0)
    (fun _ => h) (by
      intro w x
      rw [VarFlow.friction_beam]
      norm_num [force,knobs,vary,adjust,AnalyticFlow.friction]
      ring)
  have hb := identify_direction hB hf.1 (fun w => adjust μ μ.a (μ.b+w) 0)
    (fun _ => h) (by
      intro w x
      rw [VarFlow.friction_beam]
      norm_num [force,knobs,vary,adjust,AnalyticFlow.friction]
      ring)
  refine ⟨t,A,B,ht,hA.base,hB.base,hA.smooth,hB.smooth,ha.and hb,?_,?_,?_⟩
  · have hp := hm.original.positive 1
    rw [(hd 1 B V hB).1] at hp
    exact neg_pos.mp hp
  · have hs := hm.slope
    rw [(hd 1 B V hB).1,(hd 2 A U hA).1,neg_sq] at hs
    exact hs
  · have hn := hm.original.last
    have hp := (div_pos (hm.original.positive 3) (hm.original.positive 2)).trans_le hn.2.1
    exact Real.sqrt_lt_sqrt hp.le hn.2.2

/-- The direction of the linear term translates the threshold exactly. -/
theorem constant_shift (h : coeff μ) (hf : Fold (vary μ) c)
    (ht : critical (vary μ c) t) (g : Germ (vary μ c) t 0 C U) :
    ∀ᶠ w in 𝓝 (0:ℝ), C w = c - w := by
  let M := vary μ c
  have e : Germ M t 0 (fun w => c-w) (fun _ => t) := by
    refine ⟨sub_zero c,rfl,analyticAt_const.sub analyticAt_id,analyticAt_const,?_⟩
    apply Eventually.of_forall
    intro w
    have fr : ∀ x, VarFlow.friction (VarFlow.beam M.tail 0)
        (w,M.ε,M.a,M.b,c-w) x = AnalyticFlow.friction M.tail (knobs M) x := by
      intro x
      rw [VarFlow.friction_beam]
      norm_num [AnalyticFlow.friction,M,knobs,vary]
      ring
    have he : (fun s => fieldE M 0 ((w,c-w),s)) =ᶠ[𝓝 t] E M := by
      filter_upwards [(live_open M).mem_nhds ht.1] with s hs
      exact VarFlow.same_energy fr hs
    exact ⟨(VarFlow.same_domain fr).mpr ht.1,he.eq_of_nhds.trans ht.2.1,he.deriv_eq.trans ht.2.2⟩
  exact (Germ.unique (μ := M) h.adm hf.1.le ht g e).1

/-- Lemma 7.2 with exactly the two independent parameters in the paper. -/
theorem septic_drift (p q : ℝ) (hp : q < p) :
    ∃ G Z R : ℝ → ℝ, Drift.Expansion
      (fun w => (w.1,p,-7/8*(2*p+q),35/48*(p+2*q),w.2)) (-35/64*q)
      (343/301989888*(500*q^3-475*p*q^2+205*p^2*q-41*p^3)) G Z R := by
  let u := q-p+1
  have hu : u < 1 := by unfold u; linarith
  obtain ⟨G,Z,R,h⟩ := Drift.Tilt.correctedC p u hu
  have he : Drift.Tilt.lawC p u =
      (fun w => (w.1,p,-7/8*(2*p+q),35/48*(p+2*q),w.2)) := by
    funext w
    unfold Drift.Tilt.lawC Drift.Tilt.a Drift.Tilt.b Drift.Compact.a Drift.Compact.b u
    simp only [Prod.mk.injEq, true_and, and_true]
    constructor <;> ring
  rw [he,show Drift.Tilt.c p u = -35/64*q by
      unfold Drift.Tilt.c Drift.Compact.c u; ring,
    show Drift.Tilt.C p u = 343/301989888*(500*q^3-475*p*q^2+205*p^2*q-41*p^3) by
      unfold Drift.Tilt.C u; ring] at h
  exact ⟨G,Z,R,h⟩

set_option maxHeartbeats 600000 in
/-- The positive fold is carried to the positive fold under the septic
homothety. Here `ν` is at strength εℓ³ and `μ` is at strength ε. -/
theorem septic_scaling {ν : Model} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hμ : μ.tail = [(3,1)]) (hν : ν.tail = [(3,1)])
    (he : μ.ε * ℓ^3 = ν.ε) (hf : Fold (vary ν) c) :
    Diagram (vary (adjust μ (ℓ*ν.a) (ℓ^2*ν.b) 0)) (ℓ^3*c) := by
  obtain ⟨hc,t,ht⟩ := hf
  let M := vary ν c
  let k : VarFlow.Knobs := (1,ν.ε,ν.a,ν.b,c)
  have fr : ∀ x, VarFlow.friction WLead.septic k x =
      AnalyticFlow.friction M.tail (knobs M) x := by
    intro x
    simp [k,M,vary,knobs,hν,VarFlow.friction,VarFlow.high,WLead.septic,
      AnalyticFlow.friction,AnalyticFlow.high]
  have eq : (fun u => VarFlow.energy WLead.septic (k,u/2)) =ᶠ[𝓝 (2*t)]
      E M ∘ (fun u => u/2) := by
    have h : ContinuousAt (fun u : ℝ => u/2) (2*t) := by fun_prop
    have hl : live M (2*t/2) := by rw [show 2*t/2 = t by ring]; exact ht.1
    filter_upwards [h.eventually ((live_open M).mem_nhds hl)] with u hu
    exact VarFlow.same_energy fr hu
  have st : WLead.Stationary 1 ν.ε ν.a ν.b c (2*t) := by
    refine ⟨?_,?_,?_⟩
    · apply (VarFlow.same_domain fr).mpr
      rw [show 2*t/2 = t by ring]
      exact ht.1
    · apply eq.eq_of_nhds.trans
      change E M (2*t/2) = 0
      rw [show 2*t/2 = t by ring]
      exact ht.2.1
    · apply eq.deriv_eq.trans
      have hd : HasDerivAt (E M) 0 (2*t/2) := by
        rw [show 2*t/2 = t by ring]
        have hd := ht.1.energy_analytic.differentiableAt.hasDerivAt
        rw [ht.2.2] at hd
        exact hd
      have hu : HasDerivAt (fun u : ℝ => u/2) (1/2) (2*t) :=
        (hasDerivAt_id' (2*t)).div_const 2
      exact (hd.comp (2*t) hu).deriv.trans (zero_mul _)
  refine (WLead.septic_coeff hμ (ℓ*ν.a) (ℓ^2*ν.b) 0).cSweep.diagram ⟨by positivity,ℓ*(2*t)/2,?_⟩
  exact st.physical (μ := μ) (A := ℓ*ν.a) (B := ℓ^2*ν.b) (C := ℓ^3*c)
    hμ hℓ (by rw [he,mul_one]) (by rw [← he]; ring)
    (by rw [← he]; ring) (by rw [← he]; ring)

open WLead in
/-- The weak-damping average for a finite list of monomials. Terms of
degrees zero, one and two may be included in the same list. -/
theorem all_monomials (l : AnalyticFlow.Tail) {z : ℝ} (hz : 0 < z) :
    H (VarFlow.static l) (0,1,0,0,0,z) / (Real.pi*z/2) =
      (l.map (fun p => lam p.1 * p.2 * z^p.1)).sum := by
  have hn : Real.pi*z/2 ≠ 0 := by positivity
  apply (div_eq_iff hn).mpr
  induction l with
  | nil =>
    have h := energy_cubic [] 1 0 (by intro x; simp [VarFlow.high]) 0 0 0 hz
    rw [H_zero]
    simp only [VarFlow.static,List.map_nil,h.deriv]
    simp [cubic]
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    change H ((j,d,0)::VarFlow.static l) _ = _
    rw [add_term _ _ _ _ _ _ _ _ hz,ih,List.map_cons,List.sum_cons]
    dsimp only
    ring

def mixed : AnalyticFlow.Tail := [(5,1),(4,-1),(3,1)]

/-- The two mixed-sign examples in Section 1, including an interior zero
of the third derivative in the second example. -/
theorem mixed_examples (z : ℝ) :
    deriv (deriv (deriv (transformed mixed))) z = 42-216*z+660*z^2 ∧
    0 < deriv (deriv (deriv (transformed mixed))) z ∧
    deriv (deriv (deriv (transformed OddJet.exampleTail))) z = 60*(z-1)^2 := by
  have h : transformed mixed = (fun x : ℝ => 11*x^5 - 9*x^4 + 7*x^3) := by
    rw [transformed_eq]
    funext x
    norm_num [mixed,OddJet.T]
    ring
  have d₁ : deriv (transformed mixed) = fun x => 55*x^4 - 36*x^3 + 21*x^2 := by
    rw [h]
    funext x
    have hx := hasDerivAt_id' x
    have hd := (((hx.pow 5).const_mul 11).sub ((hx.pow 4).const_mul 9)).add
      ((hx.pow 3).const_mul 7)
    exact hd.deriv.trans (by norm_num; ring)
  have d₂ : deriv (deriv (transformed mixed)) = fun x => 220*x^3 - 108*x^2 + 42*x := by
    rw [d₁]
    funext x
    have hx := hasDerivAt_id' x
    have hd := (((hx.pow 4).const_mul 55).sub ((hx.pow 3).const_mul 36)).add
      ((hx.pow 2).const_mul 21)
    exact hd.deriv.trans (by norm_num; ring)
  have hz := hasDerivAt_id' z
  have hd := (((hz.pow 3).const_mul 220).sub ((hz.pow 2).const_mul 108)).add (hz.const_mul 42)
  have he : deriv (deriv (deriv (transformed mixed))) z = 42-216*z+660*z^2 := by
    rw [d₂]
    exact hd.deriv.trans (by norm_num; ring)
  rw [he,shape_eq,OddJet.mixed_third]
  exact ⟨rfl,by nlinarith [sq_nonneg (z - 9/55)],rfl⟩

end Rotor.PaperAnalysis
end
