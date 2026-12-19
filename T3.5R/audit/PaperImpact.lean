import ReleaseExtraImpact

/-! A strict comparison of the axis and turning thresholds. The comparison
uses the sum of the two inverse branch distances and needs no sign condition
on the energy rate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t : ℝ}

def branchSum (μ : Model) (t h : ℝ) := (A μ h t + B μ h t)^2 + 8*h

theorem live.branchSum_deriv (H : live μ t) {h : ℝ} (hh : h ∈ Ioo 0 t) :
    HasDerivAt (branchSum μ t)
      (-2 * (A μ h t - B μ h t)^2 / (A μ h t * B μ h t)) h := by
  have D := H.levels hh
  have hi := left_mem_Ico.mpr hh.2
  have ha := D.positiveA h hi
  have hb := D.positiveB h hi
  obtain ⟨da,db⟩ := D.first hi
  refine (((da.height.add db.height).pow 2).add
    ((hasDerivAt_id' h).const_mul 8)).congr_deriv ?_
  simp only [Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

private theorem live.sum_decreases (H : live μ t) {d : ℝ} (hd : d ∈ Ioo 0 t) :
    AntitoneOn (branchSum μ t) (Icc 0 d) := by
  obtain ⟨ha,hb⟩ := H.branches hd
  have hA : ContinuousOn (fun h => A μ h t) (Icc 0 d) :=
    fun h hh => ((ha.patch h hh).distances hh).1
  have hB : ContinuousOn (fun h => B μ h t) (Icc 0 d) :=
    fun h hh => ((hb.patch h hh).distances hh).1
  have hcont : ContinuousOn (branchSum μ t) (Icc 0 d) :=
    ((hA.add hB).pow 2).add (continuousOn_const.mul continuousOn_id)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
  · rw [interior_Icc]
    exact fun _ hh =>
      (H.branchSum_deriv ⟨hh.1,hh.2.trans hd.2⟩).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro h hh
  rw [(H.branchSum_deriv (h := h) ⟨hh.1,hh.2.trans hd.2⟩).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (mul_pos (ha.pos _ (Ioo_subset_Icc_self hh)) (hb.pos _ (Ioo_subset_Icc_self hh))).le

private theorem live.sum_lower (H : live μ t) {h : ℝ} (hh : h ∈ Ico 0 t) :
    8*t ≤ branchSum μ t h := by
  by_contra! hlt
  have hm : max h (branchSum μ t h / 8) < t := max_lt hh.2 (by linarith)
  obtain ⟨d,hd,hd'⟩ := exists_between hm
  obtain ⟨hhd,hs⟩ := max_lt_iff.mp hd
  have hd₀ := hh.1.trans_lt hhd
  have hu := H.sum_decreases ⟨hd₀,hd'⟩ (show h ∈ Icc 0 d from ⟨hh.1,hhd.le⟩)
    (right_mem_Icc.mpr hd₀.le) hhd.le
  have hb : 8*d ≤ branchSum μ t d := le_add_of_nonneg_left (sq_nonneg _)
  linarith only [hu,hb,hs]

private theorem nonflat (h : Admissible μ) (ht : 0 < t)
    (hz : ∀ x ∈ Ioo 0 t, k μ x = 0) : False := by
  have hP (z : ℝ) (h₁ : z ∈ Ioo 0 t) : polynomial μ z = 0 := by
    have he := hz (z/2) ⟨half_pos h₁.1,by linarith [h₁.1,h₁.2]⟩
    rw [k,T35.Shape.k,mul_div_cancel₀ _ two_ne_zero] at he
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right
      (Real.sqrt_pos.mpr h₁.1).ne')).resolve_left μ.positive.ne'
  have J := OddJet.profile_jet μ.tail μ.a μ.b μ.c μ.shape
  have hp (z : ℝ) (h₁ : z ∈ Ioo 0 t) : OddJet.P₁ μ.tail μ.a μ.b z = 0 := by
    have e : polynomial μ =ᶠ[𝓝 z] fun _ => 0 :=
      (eventually_mem_set.mpr (Ioo_mem_nhds h₁.1 h₁.2)).mono hP
    exact (J.dP z h₁.1).unique ((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq e)
  have hq (z : ℝ) (h₁ : z ∈ Ioo 0 t) : OddJet.P₂ μ.tail μ.a z = 0 := by
    have e : OddJet.P₁ μ.tail μ.a μ.b =ᶠ[𝓝 z] fun _ => 0 :=
      (eventually_mem_set.mpr (Ioo_mem_nhds h₁.1 h₁.2)).mono hp
    exact (J.dp z h₁.1).unique ((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq e)
  obtain ⟨z,hz₁,hz₂⟩ := exists_between ht
  obtain ⟨u,hu₁,hu₂⟩ := exists_between hz₁
  have hs := OddRoots.strictly h.1 h.2 μ.shape μ.a μ.b μ.c
  exact (hs (mem_Ioi.mpr hu₁) (mem_Ioi.mpr hz₁) hu₂).ne
    ((hq u ⟨hu₁,hu₂.trans hz₂⟩).trans (hq z ⟨hz₁,hz₂⟩).symm)

/-- The sum comparison is strict for every regular shot, including those
whose two axis ordinates do not match. -/
theorem live.strict_sum (H : live μ t) (h : Admissible μ) :
    8*t < branchSum μ t 0 := by
  have ht := H.hits.1
  by_contra! hn
  have eq (x : ℝ) (hx : x ∈ Ioo 0 t) : branchSum μ t x = 8*t := by
    have hm := H.sum_decreases hx (left_mem_Icc.mpr hx.1.le)
      (right_mem_Icc.mpr hx.1.le) hx.1.le
    exact (hm.trans hn).antisymm (H.sum_lower ⟨hx.1.le,hx.2⟩)
  have ab (x : ℝ) (hx : x ∈ Ioo 0 t) : A μ x t = B μ x t := by
    have e : branchSum μ t =ᶠ[𝓝 x] fun _ => 8*t :=
      (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono eq
    have he := (H.branchSum_deriv hx).unique
      ((hasDerivAt_const x (8*t)).congr_of_eventuallyEq e)
    have D := H.levels hx
    have hi := left_mem_Ico.mpr hx.2
    have hp := mul_pos (D.positiveA x hi) (D.positiveB x hi)
    have hs := (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hp.ne')).resolve_left
      (by norm_num)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  apply nonflat h ht
  intro x hx
  have he : (fun y => A μ y t) =ᶠ[𝓝 x] (fun y => B μ y t) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono ab
  obtain ⟨da,db⟩ := (H.levels hx).first (left_mem_Ico.mpr hx.2)
  have hw := da.height.unique (db.height.congr_of_eventuallyEq he)
  rw [ab x hx] at hw
  linarith only [hw]

/-- Every cycle meets the axis at a speed strictly larger than its
positive turning displacement, in dimensionless coordinates. -/
theorem live.axis_gt_turn (H : live μ t) (h : Admissible μ) (hz : E μ t = 0) :
    Real.sqrt (2*t) < α μ t := by
  have hs := H.strict_sum h
  have ha : A μ 0 t = α μ t := H.axis.1
  have hb : B μ 0 t = β μ t := H.axis.2
  rw [branchSum,ha,hb,← H.zero.mp hz] at hs
  exact (Real.sqrt_lt' H.α_pos).mpr (by nlinarith)

end Rotor.OddOrbit

namespace Rotor.Release
open OddOrbit OddRotate DGlobal

/-- The two tests use the same repelling orbit. The critical impact
speed strictly exceeds the linear conversion of the release threshold. -/
theorem impact_gt_release {μ : Model} {C c L ω : ℝ}
    (h : coeff μ) (hf : Fold (vary μ) C) (hc : c ∈ Ioo 0 C)
    (hL : 0 < L) (hω : 0 < ω) :
    ∃ t, ReleaseTest (vary μ c) L t ∧ ImpactTest (vary μ c) t ∧
      ω * peakQ L t < ω * L * α (vary μ c) t := by
  obtain ⟨t,hr,hi⟩ := two_tests h hf hc hL
  refine ⟨t,hr,hi,?_⟩
  rw [peakQ,mul_assoc ω L]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (hr.shot.axis_gt_turn h.adm hr.matched) hL) hω

end Rotor.Release
end
