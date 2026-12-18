import MGradBase

/-! Integration of the variation equation on the whole excursion. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Rotor.MGrad
open OddOrbit

def primitive (μ : Model) (t s : ℝ) := ∫ i in L μ t..s, drift μ t i
def factor (μ : Model) (t s : ℝ) := Real.exp (primitive μ t s)
def weight (μ : Model) (t s : ℝ) := μ.ε * Z μ t s * factor μ t s

variable {μ : Model} {t s κ : ℝ} {W : ℝ → ℝ} {n : ℕ}

theorem span (hp : live μ t) : L μ t < R μ t := hp.excursion.left.trans hp.excursion.right

theorem Z_cont (hp : live μ t) : ContinuousOn (Z μ t) (Icc (L μ t) (R μ t)) :=
  fun _ hs => ((hp.ode hs).dx.pow 2).continuousAt.continuousWithinAt

theorem Z_bounds (hp : live μ t) (s : ℝ) (hs : s ∈ Ioo (L μ t) (R μ t)) :
    Z μ t s ∈ Ioc 0 (2*t) := by
  have e := hp.excursion
  have hx : 0 < Xp μ s t := e.positive _ hs
  refine ⟨pow_pos hx 2,?_⟩
  have hb : Xp μ s t ≤ Xp μ 0 t := by
    rcases le_total s 0 with h|h
    · exact e.monotone_parts.1.monotoneOn ⟨hs.1.le,h⟩ ⟨e.left.le,le_rfl⟩ h
    exact e.monotone_parts.2.antitoneOn ⟨le_rfl,e.right.le⟩ ⟨h,hs.2.le⟩ h
  exact (pow_le_pow_left₀ hx.le hb 2).trans (by linarith [e.peak])

theorem drift_cont (hp : live μ t) : ContinuousOn (drift μ t) (Icc (L μ t) (R μ t)) := by
  have hc : Continuous (DBeam.slope μ) := by
    have ht := (OddJet.smooth_T μ.tail).continuous
    unfold DBeam.slope polynomial OddJet.P
    fun_prop
  exact hc.comp_continuousOn
    (show ContinuousOn (fun s => Xp μ s t) _ from fun _ hs =>
      (hp.ode hs).dx.continuousAt.continuousWithinAt)

theorem factor_cont (hp : live μ t) :
    ContinuousOn (factor μ t) (Icc (L μ t) (R μ t)) := by
  rw [← uIcc_of_le (span hp).le]
  exact (intervalIntegral.continuousOn_primitive_interval'
    ((drift_cont hp).intervalIntegrable_of_Icc (span hp).le) left_mem_uIcc).rexp

theorem weight_cont (hp : live μ t) :
    ContinuousOn (weight μ t) (Icc (L μ t) (R μ t)) :=
  (continuousOn_const.mul (Z_cont hp)).mul (factor_cont hp)

theorem weight_pos (hp : live μ t) (s : ℝ) (hs : s ∈ Ioo (L μ t) (R μ t)) :
    0 < weight μ t s := mul_pos (mul_pos μ.positive (Z_bounds hp _ hs).1) (Real.exp_pos _)

theorem factor_deriv (hp : live μ t) (hs : s ∈ Ioo (L μ t) (R μ t)) :
    HasDerivAt (factor μ t) (factor μ t s * drift μ t s) s := by
  have hf := drift_cont hp
  have hd : HasDerivAt (primitive μ t) (drift μ t s) s := by
    refine intervalIntegral.integral_hasDerivAt_right (a := L μ t) (b := s)
      (f := drift μ t) ?_ ?_ ?_
    · exact (hf.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    · exact hf.continuousAt (Icc_mem_nhds hs.1 hs.2)
  exact hd.exp

theorem integral_law (hp : live μ t) (h : DetLaw μ t κ n W) :
    (∫ s in L μ t..R μ t, κ * Z μ t s * factor μ t s * (Z μ t s)^n) =
      W (L μ t) - W (R μ t) * factor μ t (R μ t) := by
  let F := fun s => -(W s * factor μ t s)
  let G := fun s => κ * Z μ t s * factor μ t s * (Z μ t s)^n
  have hc : ContinuousOn W (Icc (L μ t) (R μ t)) :=
    fun _ hs => (h _ hs).continuousAt.continuousWithinAt
  have hF : ContinuousOn F (Icc (L μ t) (R μ t)) := (hc.mul (factor_cont hp)).neg
  have hG : ContinuousOn G (Icc (L μ t) (R μ t)) :=
    ((continuousOn_const.mul (Z_cont hp)).mul (factor_cont hp)).mul ((Z_cont hp).pow n)
  have hd (s : ℝ) (hs : s ∈ Ioo (L μ t) (R μ t)) : HasDerivAt F (G s) s := by
    apply ((h _ (Ioo_subset_Icc_self hs)).mul (factor_deriv hp hs)).neg.congr_deriv
    dsimp [G]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (span hp).le hF hd (hG.intervalIntegrable_of_Icc (span hp).le)
  have hl : factor μ t (L μ t) = 1 := by simp [factor,primitive]
  refine he.trans ?_
  dsimp only [F]
  rw [hl,mul_one]
  ring

end Rotor.MGrad
end
