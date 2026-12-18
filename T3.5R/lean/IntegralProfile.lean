module

public import LowProfile
public import T2

/-!
# Integral identities on one transverse inverse arc

The functions ξ and η record the continuous extensions of the first
variation on the two branches. The inverse velocities themselves may
diverge when the two branches meet. The proofs require no differentiability
of the inverse branches at the base or at the peak.
-/

@[expose] public section
open Set MeasureTheory Filter
open scoped Topology
namespace Septic.IntegralProfile
open Septic.Physical Septic.Profile Septic.Pairing Septic.Classification Septic.LowProfile
noncomputable section

variable {ε a b c l r z p q d e t : ℝ} {u ξ η : ℝ → ℝ}
  {A B U V : ℝ → ℝ → ℝ}

structure Variation (ε a b c : ℝ) (u : ℝ → ℝ) (l r z : ℝ)
    (A B U V : ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ) (t p : ℝ) : Prop where
  arc : BaseArc ε a b c u l r z A B U V t p
  hp : 0 ≤ p
  pt : p < t
  topA : A t t = 0
  topB : B t t = 0
  meet : ξ t = η t
  ξc : ContinuousOn ξ (Icc p t)
  ηc : ContinuousOn η (Icc p t)
  ξp : ∀ x ∈ Icc p t, 0 < ξ x
  ηp : ∀ x ∈ Icc p t, 0 < η x
  au : ∀ x ∈ Ico p t, ξ x = A x t * U x t
  bv : ∀ x ∈ Ico p t, η x = B x t * V x t
  ud : ∀ x ∈ Ioo p t, HasDerivAt (fun h => U h t) (U x t / A x t ^ 2) x
  vd : ∀ x ∈ Ioo p t, HasDerivAt (fun h => V h t) (V x t / B x t ^ 2) x

theorem Variation.distances (D : Variation ε a b c u l r z A B U V ξ η t p)
    {x} (hx : x ∈ Ico p t) : 0 < A x t ∧ 0 < B x t := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h]
    exact ⟨D.arc.Ap,D.arc.Bp⟩
  have S := D.arc.seg.sections x ⟨h,hx.2⟩
  exact ⟨S.ap,S.bp⟩

theorem Variation.velocities (D : Variation ε a b c u l r z A B U V ξ η t p)
    {x} (hx : x ∈ Ico p t) : 0 < U x t ∧ 0 < V x t := by
  have hξ := D.ξp x ⟨hx.1,hx.2.le⟩
  have hη := D.ηp x ⟨hx.1,hx.2.le⟩
  rw [D.au x hx] at hξ
  rw [D.bv x hx] at hη
  have ⟨ha,hb⟩ := D.distances hx
  exact ⟨pos_of_mul_pos_right hξ ha.le, pos_of_mul_pos_right hη hb.le⟩

theorem Variation.compact (D : Variation ε a b c u l r z A B U V ξ η t p)
    (hdt : d < t) : CompactArc ε a b c u l r z A B U V t p d := by
  have sub : Icc p d ⊆ Icc p t := Icc_subset_Icc le_rfl hdt.le
  have sub' : Icc p d ⊆ Ico p t := fun _ hx => ⟨hx.1,hx.2.trans_lt hdt⟩
  have s : Ioo p d ⊆ Ioo p t := Ioo_subset_Ioo le_rfl hdt.le
  have ap (x) (hx : x ∈ Icc p d) := (D.distances (sub' hx)).1
  have bp (x) (hx : x ∈ Icc p d) := (D.distances (sub' hx)).2
  refine ⟨⟨D.arc.seg.peak,fun x hx => D.arc.seg.sections x (s hx),?_⟩,
    D.arc.Ac.mono sub,D.arc.Bc.mono sub,?_,?_,ap,bp⟩
  · intro _ x hx
    obtain ⟨hU,hV⟩ := D.velocities (sub' (Ioo_subset_Icc_self hx))
    exact ⟨hU,hV,D.ud x (s hx),D.vd x (s hx)⟩
  · apply ((D.ξc.mono sub).div (D.arc.Ac.mono sub) (fun x hx => (ap x hx).ne')).congr
    intro x hx
    dsimp only [Pi.div_apply]
    rw [D.au x (sub' hx), mul_div_cancel_left₀ _ (ap x hx).ne']
  · apply ((D.ηc.mono sub).div (D.arc.Bc.mono sub) (fun x hx => (bp x hx).ne')).congr
    intro x hx
    dsimp only [Pi.div_apply]
    rw [D.bv x (sub' hx), mul_div_cancel_left₀ _ (bp x hx).ne']

theorem Variation.products (D : Variation ε a b c u l r z A B U V ξ η t p)
    {x} (hx : x ∈ Ioo p t) :
    HasDerivAt ξ (-k ε a b c x * U x t) x ∧
    HasDerivAt η (k ε a b c x * V x t) x := by
  obtain ⟨ha,hb⟩ := D.distances (x := x) ⟨hx.1.le,hx.2⟩
  have e₁ : ξ =ᶠ[𝓝 x] (fun v => A v t * U v t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with v hv
    exact D.au v ⟨hv.1.le,hv.2⟩
  have e₂ : η =ᶠ[𝓝 x] (fun v => B v t * V v t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with v hv
    exact D.bv v ⟨hv.1.le,hv.2⟩
  constructor
  · convert! ((D.arc.Ad x hx).fun_mul (D.ud x hx)).congr_of_eventuallyEq e₁ using 1
    field_simp
    ring
  · convert! ((D.arc.Bd x hx).fun_mul (D.vd x hx)).congr_of_eventuallyEq e₂ using 1
    field_simp
    ring

theorem Variation.log_derivative (D : Variation ε a b c u l r z A B U V ξ η t p)
    {x} (hx : x ∈ Ioo p t) :
    HasDerivAt (fun y => Real.log (ξ y) - Real.log (η y))
      (-(k ε a b c x * C 0 A B U V t x)) x := by
  have h : x ∈ Ico p t := ⟨hx.1.le,hx.2⟩
  obtain ⟨ha,hb⟩ := D.distances h
  obtain ⟨hu,hv⟩ := D.velocities h
  obtain ⟨h₁,h₂⟩ := D.products hx
  convert! (h₁.log (D.ξp x (Ioo_subset_Icc_self hx)).ne').sub
    (h₂.log (D.ηp x (Ioo_subset_Icc_self hx)).ne') using 1
  simp only [C,pow_zero,zero_add,pow_one,D.au x h,D.bv x h]
  field_simp
  ring

theorem Variation.log_integral (D : Variation ε a b c u l r z A B U V ξ η t p) :
    Real.log (A p t * U p t / (B p t * V p t)) =
      ∫ x in p..t, k ε a b c x * C 0 A B U V t x := by
  have h : p ∈ Ico p t := ⟨le_rfl,D.pt⟩
  have hc := (D.ξc.log (fun x hx => (D.ξp x hx).ne')).sub
    (D.ηc.log (fun x hx => (D.ηp x hx).ne'))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le D.pt.le hc
    (fun _ hx => D.log_derivative hx) (D.arc.integrable D.hp D.pt).neg
  simp only [intervalIntegral.integral_neg, Pi.sub_apply, D.meet] at he
  have hp := left_mem_Icc.mpr D.pt.le
  rw [← D.au p h, ← D.bv p h, Real.log_div (D.ξp p hp).ne' (D.ηp p hp).ne']
  linarith

theorem Variation.log_cutoff (D : Variation ε a b c u l r z A B U V ξ η t p)
    (hε : 0 < ε) (hpq : p < q) (hqd : q < d) (hde : d < e)
    (hq : P a b c (2*q) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0)
    (hpos : ∃ x ∈ Ioo p t, phi ε a b c p < phi ε a b c x)
    (hL : Real.log (A p t * U p t / (B p t * V p t)) ≤ 0) :
    phi ε a b c p < phi ε a b c d ∧ d < t := by
  rw [D.log_integral] at hL
  exact D.arc.cutoff hε D.hp hpq hqd hde hq hd he hpos hL


/-- The displacement identity needs no parameter derivative. -/
theorem gap_integral (D : BaseArc ε a b c u l r z A B U V t p)
    (hp : 0 ≤ p) (hpt : p < t) (hA : A t t = 0) (hB : B t t = 0) :
    A p t ^ 2 / 2 - B p t ^ 2 / 2 =
      ∫ x in p..t, k ε a b c x * (A x t + B x t) := by
  have hc : ContinuousOn (fun x => A x t ^ 2 / 2 - B x t ^ 2 / 2) (Icc p t) :=
    ((D.Ac.pow 2).div_const 2).sub ((D.Bc.pow 2).div_const 2)
  have hd (x) (hx : x ∈ Ioo p t) :
      HasDerivAt (fun y => A y t ^ 2 / 2 - B y t ^ 2 / 2)
        (-(k ε a b c x * (A x t + B x t))) x := by
    have ha := (D.seg.sections x hx).ap
    have hb := (D.seg.sections x hx).bp
    convert! (((D.Ad x hx).pow 2).div_const 2).sub (((D.Bd x hx).pow 2).div_const 2) using 1
    norm_num
    field_simp
    ring
  have hi := (integrable_k (ε := ε) (a := a) (b := b) (c := c) hp hpt.le).mul_continuousOn
    (g := fun x => A x t + B x t) (by rw [uIcc_of_le hpt.le]; exact D.Ac.add D.Bc)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpt.le hc hd hi.neg
  rw [intervalIntegral.integral_neg, hA, hB] at h
  linarith

/-- Integration by parts at a positive critical height. -/
theorem Variation.split (D : Variation ε a b c u l r z A B U V ξ η t p)
    (hpd : p < d) (hdt : d < t) (hd : P a b c (2*d) = 0) :
    Real.log (A p t * U p t / (B p t * V p t)) =
      (∫ x in p..d, k ε a b c x * C 0 A B U V t x) +
        ∫ x in d..t, k₁ ε a b c x * (A x t + B x t) := by
  have hd₀ := D.hp.trans_lt hpd
  have hk : k ε a b c d = 0 := by simp [k,hd]
  have hsub : uIcc d t ⊆ uIcc p t := by
    rw [uIcc_of_le hdt.le,uIcc_of_le D.pt.le]
    exact Icc_subset_Icc hpd.le le_rfl
  have hsub' : uIcc p d ⊆ uIcc p t := by
    rw [uIcc_of_le hpd.le,uIcc_of_le D.pt.le]
    exact Icc_subset_Icc le_rfl hdt.le
  have hi := D.arc.integrable D.hp D.pt
  rw [D.log_integral, ← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set hsub') (hi.mono_set hsub)]
  congr 1
  have hc : ContinuousOn (k ε a b c) (uIcc d t) := by
    rw [uIcc_of_le hdt.le]
    exact fun _ hx => (k_derivative (hd₀.trans_le hx.1)).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fun x => -(A x t + B x t)) (uIcc d t) := by
    rw [uIcc_of_le hdt.le]
    exact (D.arc.Ac.add D.arc.Bc).neg.mono (Icc_subset_Icc hpd.le le_rfl)
  have hdi : IntervalIntegrable (k₁ ε a b c) volume d t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hdt.le]
    exact fun _ hx => (k₁_derivative (hd₀.trans_le hx.1)).continuousAt.continuousWithinAt
  have hv (x) (hx : x ∈ Ioo (min d t) (max d t)) :
      HasDerivAt (fun y => -(A y t + B y t)) (C 0 A B U V t x) x := by
    rw [min_eq_left hdt.le,max_eq_right hdt.le] at hx
    have h : x ∈ Ioo p t := ⟨hpd.trans hx.1,hx.2⟩
    convert! ((D.arc.Ad x h).fun_add (D.arc.Bd x h)).neg using 1
    simp only [C,pow_zero,zero_add,pow_one]
    ring
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc hc'
    (fun _ hx => k_derivative (hd₀.trans ((min_eq_left hdt.le) ▸ hx.1))) hv hdi
    ((D.arc.weight D.pt.le).mono_set hsub)
  simpa only [D.topA,D.topB,hk,add_zero,neg_zero,mul_zero,zero_mul,sub_zero,zero_sub,
    mul_neg,intervalIntegral.integral_neg,neg_neg] using h


end
end Septic.IntegralProfile
end
