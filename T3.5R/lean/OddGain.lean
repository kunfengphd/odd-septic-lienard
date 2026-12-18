import OddOrbit
import OddLowSign

/-! Displacement and gain of the height profile for actual orbit graphs.
The energy in the ordinate chart has derivative equal to the profile.
A nonpositive profile would force the energy to be constant whenever
the axial displacement is nonnegative. -/

open Set Filter MeasureTheory Septic Septic.Transport Rotor.OddOrbit
open scoped Topology
noncomputable section
namespace Rotor.OddGain

variable {μ : Model} {H : ℝ → ℝ} {l r z a b t : ℝ}

theorem phi_cont (μ : Model) : Continuous (phi μ) :=
  OddJet.height_continuous μ.tail μ.ε μ.a μ.b μ.c

theorem phi_zero (μ : Model) : phi μ 0 = 0 :=
  OddJet.height_zero μ.tail μ.ε μ.a μ.b μ.c

theorem gain (G : ClosedGraph μ H l r) (J : Peak μ H l r z)
    (hneg : ∃ x ∈ Ioo 0 (H z), phi μ x < 0) (hgap : 0 ≤ r ^ 2 / 2 - l ^ 2 / 2) :
    ∃ x ∈ Ioo 0 (H z), 0 < phi μ x := by
  by_contra! h
  have hn (x : ℝ) (hx : x ∈ Icc 0 (H z)) : phi μ x ≤ 0 := by
    have hs : IsClosed {x : ℝ | phi μ x ≤ 0} := isClosed_le (phi_cont μ) continuous_const
    have hh := closure_minimal (show Ioo 0 (H z) ⊆ {x : ℝ | phi μ x ≤ 0} from
      fun y hy => h y hy) hs
    rw [closure_Ioo J.positive.ne] at hh
    exact hh hx
  let E (y : ℝ) := H y + y ^ 2 / 2
  have dE (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt E (phi μ (H y)) y := by
    convert! (G.interior y hy).2.add (((hasDerivAt_id' y).pow 2).div_const 2) using 1
    norm_num
  have hm : AntitoneOn E (Icc l r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (G.cont.add ((continuousOn_id.pow 2).div_const 2))
    · rw [interior_Icc]
      exact fun y hy => (dE y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      change deriv E y ≤ 0
      rw [(dE y hy).deriv]
      apply hn _ ⟨(G.interior y hy).1.le,?_⟩
      by_cases he : y = z
      · exact he ▸ le_rfl
      exact (J.maximum y (Ioo_subset_Icc_self hy) he).le
  have hed : E l ≤ E r := by
    simpa only [E,G.lower,G.upper,zero_add] using sub_nonneg.mp hgap
  have eqE (y : ℝ) (hy : y ∈ Icc l r) : E y = E l :=
    le_antisymm (hm (left_mem_Icc.mpr G.ordered.le) hy hy.1)
      (hed.trans (hm hy (right_mem_Icc.mpr G.ordered.le) hy.2))
  obtain ⟨x,hx,hx'⟩ := hneg
  obtain ⟨y,⟨hy,he⟩,_⟩ := J.lowerHit x hx
  have hy' : y ∈ Ioo l r := ⟨hy.1,hy.2.trans J.inside.2⟩
  have hconst : HasDerivAt E 0 y := (hasDerivAt_const y (E l)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hy').mono fun p hp => eqE p (Ioo_subset_Icc_self hp))
  have zero := (dE y hy').unique hconst
  rw [he] at zero
  exact hx'.ne zero

theorem descending (ha : 0 ≤ a) (hf : ∀ x ∈ Ioo a b, polynomial μ x < 0) :
    StrictAntiOn (phi μ) (Icc (a/2) (b/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (phi_cont μ).continuousOn
  rw [interior_Icc]
  intro x hx
  have hx₀ : 0 < x := by linarith only [ha,hx.1]
  rw [(phi_derivative hx₀).deriv,k,T35.Shape.k]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg μ.positive
    (hf (2*x) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩))
    (Real.sqrt_pos.mpr (mul_pos two_pos hx₀))

theorem ascending (ha : 0 ≤ a) (hf : ∀ x ∈ Ioo a b, 0 < polynomial μ x) :
    StrictMonoOn (phi μ) (Icc (a/2) (b/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (phi_cont μ).continuousOn
  rw [interior_Icc]
  intro x hx
  have hx₀ : 0 < x := by linarith only [ha,hx.1]
  rw [(phi_derivative hx₀).deriv,k,T35.Shape.k]
  exact div_pos (mul_pos μ.positive
    (hf (2*x) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩))
    (Real.sqrt_pos.mpr (mul_pos two_pos hx₀))

theorem initial (hf : ∀ x ∈ Ioo 0 a, polynomial μ x < 0) :
    StrictAntiOn (phi μ) (Icc 0 (a/2)) := by
  simpa only [zero_div] using descending le_rfl hf

theorem gain_of_before (G : ClosedGraph μ H l r) (J : Peak μ H l r z)
    (ha : 0 < a) (hf : ∀ x ∈ Ioo 0 a, polynomial μ x < 0)
    (hgap : 0 ≤ r ^ 2 / 2 - l ^ 2 / 2) :
    ∃ x ∈ Ioo 0 (H z), 0 < phi μ x := by
  have hp := half_pos ha
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hp J.positive)
  have h := initial hf (left_mem_Icc.mpr hp.le)
    ⟨hx.le,(lt_min_iff.mp hx').1.le⟩ hx
  rw [phi_zero] at h
  exact gain G J ⟨x,⟨hx,(lt_min_iff.mp hx').2⟩,h⟩ hgap

theorem integrable (μ : Model) (ht : 0 ≤ t) : IntervalIntegrable (k μ) volume 0 t := by
  apply T35.SchwarzLow.integrable_k ht
  have ht' := (OddJet.smooth_T μ.tail).continuous
  unfold polynomial OddJet.P
  fun_prop

section

variable {u X Y : ℝ → ℝ → ℝ}
    (levels : ∀ x ∈ Ioo 0 t, Levels x t u X Y (phi μ) (k μ) (k₁ μ) (k₂ μ))
    (ha : ∀ x ∈ Ioo 0 t, Branch 0 x t X (k μ))
    (hb : ∀ x ∈ Ioo 0 t, Branch 0 x t Y (-(k μ)))
    (hg : ∃ x ∈ Ioo 0 t, 0 < phi μ x)
include levels ha hb hg

/-- The gain forces the peak beyond the local minimum. -/
theorem single_valley (hq : 0 < a) (hl : StrictAntiOn (phi μ) (Icc 0 a))
    (hr : StrictMonoOn (phi μ) (Icc a t)) : 0 < OddLowSign.Ratio X Y t := by
  obtain ⟨x,hx,hx'⟩ := hg
  have hax : a < x := by
    by_contra! h
    have h₁ := hl (left_mem_Icc.mpr hq.le) ⟨hx.1.le,h⟩ hx.1
    rw [phi_zero] at h₁
    exact hx'.asymm h₁
  have hat := hax.trans hx.2
  have h₁ := hr ⟨hax.le,hx.2.le⟩ (right_mem_Icc.mpr hat.le) hx.2
  exact OddLowSign.low_positive levels ha hb (phi_cont μ).continuousOn
    (fun _ hx => phi_derivative hx.1) (integrable μ (hq.trans hat).le)
    hq hat hl hr ((phi_zero μ).trans_lt (hx'.trans h₁))

/-- Three-root case below or at the middle root. The signs can also
be used for a single root by setting b = 2t. -/
theorem low (h₀ : 0 < a) (hf : ∀ x ∈ Ioo 0 a, polynomial μ x < 0)
    (hf' : ∀ x ∈ Ioo a b, 0 < polynomial μ x) (ht : t ≤ b/2) :
    0 < OddLowSign.Ratio X Y t :=
  single_valley levels ha hb hg (half_pos h₀) (initial hf)
    ((ascending h₀.le hf').mono (Icc_subset_Icc le_rfl ht))

theorem one (h₀ : 0 < a) (hf : ∀ x ∈ Ioo 0 a, polynomial μ x < 0)
    (hf' : ∀ x > a, 0 < polynomial μ x) :
    0 < OddLowSign.Ratio X Y t :=
  low levels ha hb hg (b := 2*t) h₀ hf (fun _ hx => hf' _ hx.1) (by linarith)

end

end Rotor.OddGain
end
