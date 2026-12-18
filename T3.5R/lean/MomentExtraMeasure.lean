import MomentExtraArc
import MomentExtraRayleigh
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Prod

/-! The probability measures realizing the raw and normalized gradients
are pushforwards, respectively along the physical arc and along its
product with a uniform interval. Their topological supports are exact. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.MMoment

def Represents (T : ℝ) (m : ℕ → ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν.support = Icc 0 T ∧
  ∀ j, (∫ z, z ^ j ∂ν) = m j

theorem image_in_support {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {f : X → ℝ} (hf : AEMeasurable f ν)
    {x : X} (hx : x ∈ ν.support) (hc : ContinuousAt f x) :
    f x ∈ (ν.map f).support := by
  rw [(nhds_basis_opens _).mem_measureSupport]
  rintro U ⟨hu,ho⟩
  rw [Measure.map_apply_of_aemeasurable hf ho.measurableSet]
  exact (Measure.mem_support_iff_forall x).mp hx _ (hc (ho.mem_nhds hu))

theorem interval_support {a b : ℝ} (hab : a < b) :
    (volume.restrict (Ioo a b)).support = Icc a b := by
  apply Subset.antisymm
  · exact Measure.support_subset_of_isClosed isClosed_Icc
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => Ioo_subset_Icc_self h)
  have hs : Ioo a b ⊆ (volume.restrict (Ioo a b)).support := by
    intro x hx
    exact Measure.interior_inter_support ⟨by rwa [isOpen_Ioo.interior_eq],
      by rw [Measure.support_eq_univ]; exact mem_univ _⟩
  simpa only [closure_Ioo hab.ne] using closure_minimal hs Measure.isClosed_support

theorem prod_in_support {ν ρ : Measure ℝ} [SFinite ρ] {x y : ℝ}
    (hx : x ∈ ν.support) (hy : y ∈ ρ.support) :
    (x,y) ∈ (ν.prod ρ).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp hx _ hu).ne'
    ((Measure.mem_support_iff_forall y).mp hy _ hv).ne'

theorem weighted_moment {ρ : Measure ℝ} {w : ℝ → ℝ} (hw : AEMeasurable w ρ)
    (hn : ∀ᵐ x ∂ρ, 0 ≤ w x) (g : ℝ → ℝ) :
    (∫ s, g s ∂ρ.withDensity (fun s => ENNReal.ofReal (w s))) =
      ∫ s, w s * g s ∂ρ := by
  let f := hw.ennreal_ofReal
  have hf : ∀ᵐ s ∂ρ, f.mk _ s < ⊤ := by
    filter_upwards [f.ae_eq_mk] with s hs
    rw [← hs]
    exact ENNReal.ofReal_lt_top
  rw [withDensity_congr_ae f.ae_eq_mk,
    integral_withDensity_eq_integral_toReal_smul f.measurable_mk hf]
  apply integral_congr_ae
  filter_upwards [f.ae_eq_mk,hn] with s hs hp
  rw [← hs,ENNReal.toReal_ofReal hp,smul_eq_mul]

variable {a b T : ℝ} {w Z : ℝ → ℝ} {m : ℕ → ℝ} {ν : Measure ℝ}

theorem FullArc.law (h : FullArc a b T w Z) :
    ∃ ν, Represents T (raw a b w Z) ν := by
  let A := ∫ s in a..b, w s
  have ha : 0 < A := h.mass
  let g (s : ℝ) := w s / A
  let ρ : Measure ℝ := volume.restrict (Ioo a b)
  let σ := ρ.withDensity (fun s => ENNReal.ofReal (g s))
  have hi : Integrable g ρ :=
    ((h.weight.div_const A).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hg := hi.aemeasurable
  have hae : ∀ᵐ s ∂ρ, s ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hp : ∀ᵐ s ∂ρ, 0 < g s := hae.mono fun s hs => div_pos (h.wpos s hs) ha
  have hn : ∀ᵐ s ∂ρ, 0 ≤ g s := hp.mono fun _ h' => h'.le
  have hc : σ ≪ ρ := withDensity_absolutelyContinuous _ _
  have hd : ρ ≪ σ := withDensity_absolutelyContinuous' hg.ennreal_ofReal
    (hp.mono fun _ h' => (ENNReal.ofReal_pos.mpr h').ne')
  have hZ : AEMeasurable Z σ :=
    ((h.argument.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).mono_ac hc
  refine ⟨σ.map Z,?_,?_,?_⟩
  · rw [isProbabilityMeasure_iff,Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ,
      preimage_univ]
    unfold σ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hn]
    have hA : (∫ s, w s ∂ρ) = A := by
      unfold A ρ
      rw [intervalIntegral.integral_of_le h.span.le,integral_Ioc_eq_integral_Ioo]
    unfold g
    rw [integral_div,hA,div_self ha.ne',ENNReal.ofReal_one]
  · apply Subset.antisymm
    · apply Measure.support_subset_of_isClosed isClosed_Icc
      have hz : ∀ᵐ z ∂σ.map Z, z ∈ Icc 0 T := by
        apply (ae_map_iff hZ measurableSet_Icc).mpr
        exact (hae.filter_mono hc.ae_le).mono fun s hs =>
          ⟨(h.zpos s hs).1.le,(h.zpos s hs).2⟩
      exact hz
    have hs : Ioo 0 T ⊆ (σ.map Z).support := by
      intro z hz
      obtain ⟨s,hs,he⟩ := h.surj hz
      rw [← he]
      apply image_in_support hZ (hd.support_mono ?_)
      · exact h.argument.continuousAt (Icc_mem_nhds hs.1 hs.2)
      unfold ρ
      rw [interval_support h.span]
      exact Ioo_subset_Icc_self hs
    simpa only [closure_Ioo h.top_pos.ne] using closure_minimal hs Measure.isClosed_support
  intro j
  rw [integral_map hZ (show Continuous (fun z : ℝ => z^j) by fun_prop).aestronglyMeasurable]
  unfold σ
  rw [weighted_moment hg hn,raw,intervalIntegral.integral_of_le h.span.le,
    integral_Ioc_eq_integral_Ioo]
  change (∫ s, g s * Z s ^ j ∂ρ) = (∫ s, w s * Z s ^ j ∂ρ) / A
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by unfold g; ring

theorem Represents.normalized (h : Represents T m ν) :
    ∃ η, Represents T (dilute m) η := by
  obtain ⟨hν,hs,hm⟩ := h
  let ρ : Measure ℝ := volume.restrict (Ioo 0 1)
  have hρ : IsProbabilityMeasure ρ := by
    rw [isProbabilityMeasure_iff]
    unfold ρ
    rw [Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]
  have hv : ρ.support = Icc 0 1 := interval_support zero_lt_one
  let f (p : ℝ × ℝ) := p.1 * p.2^2
  have hf : Continuous f := by unfold f; fun_prop
  have ha : AEMeasurable f (ν.prod ρ) := hf.aemeasurable
  refine ⟨(ν.prod ρ).map f,?_,?_,?_⟩
  · rw [isProbabilityMeasure_iff,Measure.map_apply_of_aemeasurable ha MeasurableSet.univ,
      preimage_univ,measure_univ]
  · apply Subset.antisymm
    · apply Measure.support_subset_of_isClosed isClosed_Icc
      have hz : ∀ᵐ z ∂(ν.prod ρ).map f, z ∈ Icc 0 T := by
        apply (ae_map_iff ha measurableSet_Icc).mpr
        have h₁ : ∀ᵐ z ∂ν, z ∈ Icc 0 T := hs ▸ Measure.support_mem_ae
        have h₂ : ∀ᵐ v ∂ρ, v ∈ Icc 0 1 := hv ▸ Measure.support_mem_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₁,
          Measure.quasiMeasurePreserving_snd.ae h₂] with p hp hq
        have hl : p.2^2 ≤ 1 := by nlinarith [hq.1,hq.2]
        exact ⟨mul_nonneg hp.1 (sq_nonneg _),
          (mul_le_of_le_one_right hp.1 hl).trans hp.2⟩
      exact hz
    intro z hz
    have hz' : z ∈ ν.support := hs.symm ▸ hz
    have hy : (1:ℝ) ∈ ρ.support := by rw [hv]; exact ⟨zero_le_one,le_rfl⟩
    simpa only [f,one_pow,mul_one] using
      image_in_support ha (prod_in_support hz' hy) hf.continuousAt
  intro j
  rw [integral_map ha (show Continuous (fun z : ℝ => z^j) by fun_prop).aestronglyMeasurable]
  have he : (∫ v, (v^2)^j ∂ρ) = 1 / (2*(j:ℝ)+1) := by
    simpa [ρ,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,single]
      using uniform_single 1 j
  unfold f
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun z : ℝ => z^j) (fun v : ℝ => (v^2)^j),hm,he,dilute]
  ring

end Rotor.MMoment
