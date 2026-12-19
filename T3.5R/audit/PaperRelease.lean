import ReleaseExtraTheorem
import SepticSaddle

/-! The inactive threshold holds for all releases at or above the fold
amplitude. For the active trace we identify the Hessian in the two shape
coordinates with the slice of the joint fold at fixed damping strength. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddOrbit

def mechanicalVelocity (μ : Model) (x y : ℝ → ℝ) (s : ℝ) :=
  y s - force μ (x s)

theorem SolvesAt.mechanical {μ : Model} {x y : ℝ → ℝ} {s : ℝ} (h : SolvesAt μ x y s) :
    let v := mechanicalVelocity μ x y
    HasDerivAt x (v s) s ∧
    HasDerivAt v (-x s - μ.ε * polynomial μ (x s ^ 2) * v s) s ∧
    HasDerivAt (fun r => (x r ^ 2 + v r ^ 2) / 2)
      (-μ.ε * polynomial μ (x s ^ 2) * v s ^ 2) s := by
  let v := mechanicalVelocity μ x y
  have hv : HasDerivAt v (-x s - μ.ε * polynomial μ (x s ^ 2) * v s) s :=
    h.dy.sub ((OddJet.friction_derivative μ.tail μ.ε μ.a μ.b μ.c (x s)).comp s h.dx)
  have hx : HasDerivAt x (v s) s := h.dx
  refine ⟨hx,hv,(((hx.pow 2).add (hv.pow 2)).div_const 2).congr_deriv ?_⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

end Rotor.OddOrbit

namespace Rotor.Release
open OddOrbit OddRotate DGlobal

variable {μ : Model} {p : Param} {c t L ν Q Ωref cref : ℝ} {I : Set ℝ}

/-- No smallness assumption on the excess displacement is needed on
the inactive side of the threshold. -/
theorem high_release (h : coeff μ) (hL : 0 < L) (hν : 0 < ν)
    (hI : IsOpen I) (hd : ∀ Ω ∈ I, 0 < damping ν Ωref cref Ω)
    (hc : 0 < c) (ht : critical (vary (model μ p) c) t)
    (hΩ : speed ν Ωref cref c ∈ I) (hq : peakQ L t ≤ Q) :
    triggering μ L ν Ωref cref I (p,Q) = I ∩ Ioi (speed ν Ωref cref c) ∧
    threshold μ L ν Ωref cref I (p,Q) = speed ν Ωref cref c := by
  let m := model μ p
  have H : coeff m := h
  have hf : Fold (vary m) c := ⟨hc,t,ht⟩
  have hp := peak_pos hL ht.1.hits.1
  have hQ := hp.trans_le hq
  have hle : t ≤ Release.ht L Q := by
    rw [← peak_ht hL ht.1.hits.1]
    exact le_of_not_gt (mt (height_lt hL hQ hp).mp hq.not_gt)
  have acc (y : ℝ) (hy : 0 < y) : Access (vary m y) (Q/L) ↔ y < c := by
    refine ⟨Access.below H hf,fun hy' => ?_⟩
    have hn := H.cSweep.descend (c := c) (t := t) ⟨ht.1,ht.2.1.le⟩ hy.le hy'
    have hl : live (vary m y) (Release.ht L Q) := by
      rcases hle.eq_or_lt with e|e
      · exact e ▸ hn.1
      exact live.higher hn.1 e
    exact (test (μ := vary m y) H hy (H.cSweep.under hf hy hy').2 hn.1 hn.2
      (div_pos hQ hL) rfl hl).mpr (.inl hle)
  have hset : triggering μ L ν Ωref cref I (p,Q) = I ∩ Ioi (speed ν Ωref cref c) := by
    ext y
    change y ∈ I ∧ Access (vary m (damping ν Ωref cref y)) (Q/L) ↔
      y ∈ I ∧ speed ν Ωref cref c < y
    exact and_congr_right fun hy => (acc _ (hd y hy)).trans (speed_lt_iff hν)
  obtain ⟨hne,hglb⟩ := threshold_glb (Ω := speed ν Ωref cref c) hI hΩ
  refine ⟨hset,?_⟩
  rw [threshold,hset]
  exact hglb.csInf_eq hne

private theorem slice_second {C : Param → ℝ} {F : Joint.Arg → ℝ}
    (hC : ContDiffAt ℝ ω C (μ.a,μ.b)) (hF : AnalyticAt ℝ F (Joint.atModel μ))
    (he : ∀ᶠ z : Param in 𝓝 (μ.a,μ.b), C z = F (μ.ε,0,z)) (u v : ℝ) :
    Joint.second F (Joint.atModel μ) u v =
    fderiv ℝ (fderiv ℝ C) (μ.a,μ.b) (u,v) (u,v) := by
  let l := fun r : ℝ => (μ.a+r*u,μ.b+r*v)
  let D := fderiv ℝ C
  have hl (r : ℝ) : HasDerivAt l (u,v) r := by
    have ha : HasDerivAt (fun w => μ.a+w*u) u r := by
      simpa using! ((hasDerivAt_id' r).mul_const u).const_add μ.a
    have hb : HasDerivAt (fun w => μ.b+w*v) v r := by
      simpa using! ((hasDerivAt_id' r).mul_const v).const_add μ.b
    exact ha.prodMk hb
  have h₀ : l 0 = (μ.a,μ.b) := by simp [l]
  have ht : Tendsto l (𝓝 0) (𝓝 (μ.a,μ.b)) := h₀ ▸ (hl 0).continuousAt.tendsto
  have eq : F ∘ Joint.line (Joint.atModel μ) u v =ᶠ[𝓝 0] C ∘ l :=
    (ht.eventually he).mono fun _ h => h.symm
  have ed : deriv (C ∘ l) =ᶠ[𝓝 0] fun r => D (l r) (u,v) := by
    filter_upwards [ht.eventually hC.analyticAt.eventually_analyticAt] with r hr
    exact (hr.differentiableAt.hasFDerivAt.comp_hasDerivAt r (hl r)).deriv
  have hd : DifferentiableAt ℝ D (μ.a,μ.b) :=
    (hC.fderiv_right (m := ω) (by simp)).analyticAt.differentiableAt
  have d := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0) h₀.symm
  have d' : HasDerivAt (fun r => D (l r) (u,v))
      (fderiv ℝ D (μ.a,μ.b) (u,v) (u,v)) 0 := by
    simpa only [map_zero,add_zero] using! d.clm_apply (hasDerivAt_const 0 (u,v))
  rw [Joint.second_eq hF,eq.deriv.deriv_eq,ed.deriv_eq,d'.deriv]

theorem fixed_strength_det {C : Param → ℝ} {F : Joint.Arg → ℝ}
    (hC : ContDiffAt ℝ ω C (μ.a,μ.b))
    (g : Joint.PhysicalGraph μ F)
    (hd : ∀ᶠ z in 𝓝 (μ.a,μ.b), Diagram (vary (model μ z)) (C z)) :
    ReleaseJet.det2 C (μ.a,μ.b) = Joint.det F (Joint.atModel μ) := by
  have ht : Tendsto (fun z : Param => ((μ.ε,0,z) : Joint.Arg)) (𝓝 (μ.a,μ.b))
      (𝓝 (Joint.atModel μ)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have he : ∀ᶠ z : Param in 𝓝 (μ.a,μ.b), C z = F (μ.ε,0,z) := by
    filter_upwards [hd,ht.eventually g.diagram] with z hc hf
    exact (hf μ.positive).unique _ hc.fold
  have hs := slice_second (μ := μ) hC g.analytic he
  let H := fderiv ℝ (fderiv ℝ C) (μ.a,μ.b)
  have hsym : H (0,1) (1,0) = H (1,0) (0,1) :=
    hC.isSymmSndFDerivAt (by simp) (0,1) (1,0)
  have hsum : ((1,1) : Param) = (1,0) + (0,1) := by ext <;> simp
  have hcross : Joint.cross F (Joint.atModel μ) = H (1,0) (0,1) := by
    rw [Joint.cross,hs,hs,hs,hsum]
    simp only [map_add,add_apply]
    unfold H at hsym ⊢
    rw [hsym]
    ring
  unfold H at hsym hcross
  rw [ReleaseJet.det2,Joint.det,hs,hs,hcross]
  rw [hsym,sq]

end Rotor.Release
namespace Rotor.ReleaseJet

theorem det3_limit {S : Point → Prop} {x : Point} {τ : Point → ℝ}
    {H : Point → Point → ℝ}
    (h : ∀ u v, Tendsto (fun z => hess τ z u v) (𝓝[{z | S z}] x) (𝓝 (H u v))) :
    Tendsto (fun z => det3 (hess τ z)) (𝓝[{z | S z}] x) (𝓝 (det3 H)) := by
  exact (((h a₁ a₁).mul (((h a₂ a₂).mul (h a₃ a₃)).sub ((h a₂ a₃).mul (h a₃ a₂)))).sub
    ((h a₁ a₂).mul (((h a₂ a₁).mul (h a₃ a₃)).sub ((h a₂ a₃).mul (h a₃ a₁))))).add
      ((h a₁ a₃).mul (((h a₂ a₁).mul (h a₃ a₂)).sub ((h a₂ a₂).mul (h a₃ a₁))))

end Rotor.ReleaseJet
namespace Rotor.Release
open OddOrbit OddRotate DGlobal ReleaseJet

/-- Uniform weak effective damping gives a strictly negative limit of the
active determinant for any admissible fixed-speed calibration. -/
theorem septic_active_limit :
    ∃ δ > 0, ∀ μ : Model, μ.tail = [(3,1)] → μ.ε * Joint.M μ.a μ.b ^ 3 < δ →
      ∀ {c L ν Ωref cref : ℝ} {I : Set ℝ}, Fold (vary μ) c →
        0 < L → 0 < ν → IsOpen I → (∀ Ω ∈ I, 0 < damping ν Ωref cref Ω) →
        speed ν Ωref cref c ∈ I →
        ∃ C T q : Param → ℝ, ∃ B : Point → ℝ, C (μ.a,μ.b) = c ∧
          Chart μ (μ.a,μ.b) L ν Ωref cref I C T q B ∧
          ∃ d < 0, Tendsto
            (fun z => det3 (hess (threshold μ L ν Ωref cref I) z))
            (𝓝[{z | 0 < xi q z}] ((μ.a,μ.b),q (μ.a,μ.b))) (𝓝 d) := by
  obtain ⟨δ,_,hd,_,ha⟩ := Joint.theorem_seven
  refine ⟨δ,hd,?_⟩
  intro μ hμ hs c L ν Ωref cref I hf hL hν hI hp hΩ
  have h : coeff μ := ⟨3,1,[],hμ,le_rfl,one_ne_zero,by simp⟩
  have hg := (ha μ hμ ⟨c,hf⟩ hs).1
  obtain ⟨C,T,q,B,hC,hch,hr⟩ := release (p₀ := (μ.a,μ.b)) h hL hν hI hp hf hΩ
  have eq := fixed_strength_det hch.analyticC hg (hch.criticalGraph.mono fun _ h' => h'.1)
  refine ⟨C,T,q,B,hC,hch,_,?_,det3_limit (fun u v => (hr.sides u v).1)⟩
  rw [hr.det,eq]
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos two_pos hch.positive) (pow_pos hν 2))
    hg.signs.2.2.2.1

end Rotor.Release
end
