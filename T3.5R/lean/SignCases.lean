module

public import Profile

@[expose] public section

/-!
# Sign classification above an arbitrary base

All four possible runs refer to the *strict monotonicity* of the profile.
Multiple roots where its derivative touches zero do not split a run.
-/

open Set Filter
open scoped Topology
namespace Septic.Classification
open Septic.Physical Septic.Profile
noncomputable section

variable {a b c ε l u d e x y : ℝ}

theorem eventually_positive (a b c l : ℝ) :
    ∃ z > l, 0 < P a b c z := by
  let z := max l (max 1 (max (-5*a) (max (-3*b) (-c)))) + 1
  have hm : max l (max 1 (max (-5*a) (max (-3*b) (-c)))) < z :=
    lt_add_one _
  simp only [max_lt_iff] at hm
  obtain ⟨hl,hz,ha,hb,hc⟩ := hm
  have hz₀ := zero_lt_one.trans hz
  have hz₂ : z < z^2 := by nlinarith
  have hz₃ : z^2 < z^3 := by nlinarith [mul_lt_mul_of_pos_left hz₂ hz₀]
  have hp := mul_pos (show 0 < z + 5*a by linarith) (sq_pos_of_pos hz₀)
  have hq := mul_pos (show 0 < z^2 + 3*b by linarith) hz₀
  refine ⟨z,hl,?_⟩
  unfold P
  linarith

theorem positive_after (last : ∀ z > x, P a b c z ≠ 0) (hxy : x < y) :
    0 < P a b c y := by
  by_contra! hn
  obtain ⟨z,hz,hp⟩ := eventually_positive a b c y
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hz.le
    (show ContinuousOn (P a b c) (Icc y z) by unfold P; fun_prop)
    (show (0:ℝ) ∈ Icc (P a b c y) (P a b c z) from ⟨hn,hp.le⟩)
  exact last t (hxy.trans_le ht.1) he

theorem nonzero_interior (a b c : ℝ) (hxy : x < y) :
    ∃ z ∈ Ioo x y, P a b c (2*z) ≠ 0 := by
  by_contra! hn
  obtain ⟨u,hxu,huy⟩ := exists_between hxy
  obtain ⟨v,huv,hvy⟩ := exists_between huy
  obtain ⟨w,hvw,hwy⟩ := exists_between hvy
  obtain ⟨z,hwz,hzy⟩ := exists_between hwy
  have hxv := hxu.trans huv
  have hxw := hxv.trans hvw
  have eq := hn z ⟨hxw.trans hwz,hzy⟩
  rw [factorization (by linarith : 2*u < 2*v) (by linarith : 2*v < 2*w)
    (hn u ⟨hxu,huy⟩) (hn v ⟨hxv,hvy⟩) (hn w ⟨hxw,hwy⟩)] at eq
  exact (show 0 < 7 * (2*z - 2*u) * (2*z - 2*v) * (2*z - 2*w) from
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)).ne' eq

theorem not_flat (hε : 0 < ε) (hx : 0 ≤ x) (hxy : x < y)
    (he : ∀ z ∈ Ioo x y, phi ε a b c z = phi ε a b c x) : False := by
  obtain ⟨z,hz,hp⟩ := nonzero_interior a b c hxy
  have hze := hx.trans_lt hz.1
  have hd : HasDerivAt (phi ε a b c) 0 z :=
    (hasDerivAt_const z (phi ε a b c x)).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hz).mono he)
  have h := (phi_derivative (ε := ε) (a := a) (b := b) (c := c) hze).unique hd
  exact (div_ne_zero (mul_ne_zero hε.ne' hp)
    (Real.sqrt_pos.mpr (mul_pos two_pos hze)).ne') h

theorem increasing (hε : 0 < ε) (hl : 0 ≤ l)
    (hn : ∀ x ∈ Ioo l d, 0 ≤ P a b c (2*x)) :
    StrictMonoOn (phi ε a b c) (Icc l d) := by
  have hm : MonotoneOn (phi ε a b c) (Icc l d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc l d) ?_ ?_ ?_
    · unfold phi F
      fun_prop
    · rw [interior_Icc]
      exact fun x hx => (phi_derivative (hl.trans_lt hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(phi_derivative (hl.trans_lt hx.1)).deriv]
      exact div_nonneg (mul_nonneg hε.le (hn x hx)) (Real.sqrt_nonneg _)
  intro x hx y hy hxy
  refine (hm hx hy hxy.le).lt_of_ne fun h => not_flat (a := a) (b := b) (c := c)
    hε (hl.trans hx.1) hxy ?_
  intro z hz
  have hz' : z ∈ Icc l d := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
  exact ((hm hz' hy hz.2.le).trans_eq h.symm).antisymm (hm hx hz' hz.1.le)

theorem decreasing (hε : 0 < ε) (hl : 0 ≤ l)
    (hn : ∀ x ∈ Ioo l d, P a b c (2*x) ≤ 0) :
    StrictAntiOn (phi ε a b c) (Icc l d) := by
  have hm : AntitoneOn (phi ε a b c) (Icc l d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc l d) ?_ ?_ ?_
    · unfold phi F
      fun_prop
    · rw [interior_Icc]
      exact fun x hx => (phi_derivative (hl.trans_lt hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(phi_derivative (hl.trans_lt hx.1)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε.le (hn x hx))
        (Real.sqrt_nonneg _)
  intro x hx y hy hxy
  refine (hm hx hy hxy.le).lt_of_ne fun h => not_flat (a := a) (b := b) (c := c)
    hε (hl.trans hx.1) hxy ?_
  intro z hz
  have hz' : z ∈ Icc l d := ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
  exact (hm hx hz' hz.1.le).antisymm (h.ge.trans (hm hz' hy hz.2.le))

theorem increasing_tail (hε : 0 < ε) (hl : 0 ≤ l)
    (hn : ∀ x > l, 0 ≤ P a b c (2*x)) : StrictMonoOn (phi ε a b c) (Ici l) := by
  intro x hx y hy hxy
  exact increasing (a := a) (b := b) (c := c) (d := y) hε hl (fun z hz => hn z hz.1)
    (show x ∈ Icc l y from ⟨hx,hxy.le⟩) (right_mem_Icc.mpr hy) hxy


/-- The first three sign patterns. Simple turning points are recorded
by their equations for P. In the two-turn case the derivative of k
is strictly positive beyond the last turn. -/
def Few (ε a b c l : ℝ) : Prop :=
  StrictMonoOn (phi ε a b c) (Ici l) ∨
  (∃ u > l, P a b c (2*u) = 0 ∧
    StrictAntiOn (phi ε a b c) (Icc l u) ∧ StrictMonoOn (phi ε a b c) (Ici u)) ∨
  (∃ u d, l < u ∧ u < d ∧ P a b c (2*u) = 0 ∧ P a b c (2*d) = 0 ∧
    StrictMonoOn (phi ε a b c) (Icc l u) ∧ StrictAntiOn (phi ε a b c) (Icc u d) ∧
    StrictMonoOn (phi ε a b c) (Ici d) ∧ ∀ h > d, 0 < deriv (k ε a b c) h)

def Three (a b c l : ℝ) : Prop :=
  ∃ u d e, l < u ∧ u < d ∧ d < e ∧ P a b c (2*u) = 0 ∧
    P a b c (2*d) = 0 ∧ P a b c (2*e) = 0

theorem few_of_two_roots (hε : 0 < ε) (hl : 0 ≤ l) (h₃ : ¬ Three a b c l)
    (hlu : l < u) (hud : u < d) (hu : P a b c (2*u) = 0) (hd : P a b c (2*d) = 0) :
    Few ε a b c l := by
  obtain ⟨w,hp,_⟩ := roots_factor (by linarith : 2*u < 2*d) hu hd
  have hw : P a b c (2*(w/2)) = 0 := by rw [hp, show 2*(w/2) = w by ring, sub_self, mul_zero]
  have h₀ := hl.trans_lt hlu
  have hd₀ := h₀.trans hud
  by_cases hw₀ : w ≤ 2*l
  · have last (z : ℝ) (hz : 2*d < z) : P a b c z ≠ 0 := by
      rw [hp]
      exact (mul_pos (mul_pos (mul_pos (by norm_num) (show 0 < z-2*u by linarith))
        (sub_pos.mpr hz)) (show 0 < z-w by linarith)).ne'
    refine Or.inr (Or.inr ⟨u,d,hlu,hud,hu,hd,increasing hε hl ?_,
      decreasing hε h₀.le ?_,increasing_tail hε hd₀.le ?_,
      fun x hx => after_last_root hε hd₀ hud hu hd last hx⟩)
    · rintro x ⟨hlx,hxu⟩
      rw [hp]
      exact (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num)
        (by linarith)) (by linarith)) (by linarith)).le
    · rintro x ⟨hux,hxd⟩
      rw [hp]
      exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num)
        (by linarith)) (by linarith)) (by linarith)).le
    · exact fun _ hx => (positive_after last (mul_lt_mul_of_pos_left hx two_pos)).le
  have hlw : l < w/2 := by linarith
  rcases lt_trichotomy (w/2) u with hwu | hwu | huw
  · exact (h₃ ⟨w/2,u,d,hlw,hwu,hud,hw,hu,hd⟩).elim
  · have eq (z : ℝ) : P a b c z = 7*(z-2*u)^2*(z-2*d) := by
      rw [hp, show w = 2*u by linarith]
      ring
    refine Or.inr (Or.inl ⟨d,hlu.trans hud,hd,decreasing hε hl ?_,increasing_tail hε hd₀.le ?_⟩)
    · rintro x ⟨_,hxd⟩
      rw [eq]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    · intro x hdx
      rw [eq]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  rcases lt_trichotomy (w/2) d with hwd | hwd | hdw
  · exact (h₃ ⟨u,w/2,d,hlu,huw,hwd,hu,hw,hd⟩).elim
  · have eq (z : ℝ) : P a b c z = 7*(z-2*d)^2*(z-2*u) := by
      rw [hp, show w = 2*d by linarith]
      ring
    refine Or.inr (Or.inl ⟨u,hlu,hu,decreasing hε hl ?_,increasing_tail hε h₀.le ?_⟩)
    · rintro x ⟨_,hxu⟩
      rw [eq]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    · intro x hux
      rw [eq]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
  · exact (h₃ ⟨u,d,w/2,hlu,hud,hdw,hu,hd,hw⟩).elim

theorem few_of_no_three (hε : 0 < ε) (hl : 0 ≤ l) (h₃ : ¬ Three a b c l) :
    Few ε a b c l := by
  by_cases h₂ : ∃ u d, l < u ∧ u < d ∧ P a b c (2*u) = 0 ∧ P a b c (2*d) = 0
  · obtain ⟨u,d,hlu,hud,hu,hd⟩ := h₂
    exact few_of_two_roots hε hl h₃ hlu hud hu hd
  by_cases h₁ : ∃ u > l, P a b c (2*u) = 0
  · obtain ⟨u,hlu,hu⟩ := h₁
    have right (x : ℝ) (hx : u < x) : 0 < P a b c (2*x) := by
      refine positive_after (x := 2*u) ?_ (by linarith)
      intro z hz h
      exact h₂ ⟨u,z/2,hlu,by linarith,hu,by rwa [show 2*(z/2) = z by ring]⟩
    have no (x : ℝ) (hx : x ∈ Ioo l u) : P a b c (2*x) ≠ 0 :=
      fun h => h₂ ⟨x,u,hx.1,hx.2,h,hu⟩
    by_cases hn : ∀ x ∈ Ioo l u, 0 ≤ P a b c (2*x)
    · refine Or.inl (increasing_tail hε hl ?_)
      intro x hx
      rcases lt_trichotomy x u with h | rfl | h
      · exact hn x ⟨hx,h⟩
      · exact hu.ge
      · exact (right x h).le
    push Not at hn
    obtain ⟨x,hx,hneg⟩ := hn
    refine Or.inr (Or.inl ⟨u,hlu,hu,decreasing hε hl ?_,
      increasing_tail hε (hl.trans_lt hlu).le (fun z hz => (right z hz).le)⟩)
    intro y hy
    by_contra! hpos
    have hc : Continuous (fun r : ℝ => P a b c (2*r)) := by unfold P; fun_prop
    rcases le_total x y with h | h
    · obtain ⟨z,hz,he⟩ := intermediate_value_Icc h hc.continuousOn
        (show (0:ℝ) ∈ Icc (P a b c (2*x)) (P a b c (2*y)) from ⟨hneg.le,hpos.le⟩)
      exact no z ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩ he
    · obtain ⟨z,hz,he⟩ := intermediate_value_Icc' h hc.continuousOn
        (show (0:ℝ) ∈ Icc (P a b c (2*x)) (P a b c (2*y)) from ⟨hneg.le,hpos.le⟩)
      exact no z ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩ he
  refine Or.inl (increasing_tail hε hl ?_)
  intro x hx
  refine (positive_after (x := 2*l) ?_ (by linarith)).le
  intro z hz h
  exact h₁ ⟨z/2,by linarith,by rwa [show 2*(z/2) = z by ring]⟩

theorem few_of_nonneg (hε : 0 < ε) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    Few ε a b c l := by
  apply few_of_no_three hε hl
  rintro ⟨u,d,e,hlu,hud,hde,hu,hd,he⟩
  exact no_three_positive_roots hc (mul_pos two_pos (hl.trans_lt hlu))
    (mul_lt_mul_of_pos_left hud two_pos) (mul_lt_mul_of_pos_left hde two_pos) hu hd he


theorem three_monotonicity (hε : 0 < ε) (hl : 0 ≤ l)
    (hlu : l < u) (hud : u < d) (hde : d < e)
    (hu : P a b c (2*u) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0) :
    StrictAntiOn (phi ε a b c) (Icc l u) ∧ StrictMonoOn (phi ε a b c) (Icc u d) ∧
    StrictAntiOn (phi ε a b c) (Icc d e) ∧ StrictMonoOn (phi ε a b c) (Ici e) := by
  have hu₀ := hl.trans_lt hlu
  have hd₀ := hu₀.trans hud
  have he₀ := hd₀.trans hde
  have hc : Continuous (phi ε a b c) := by unfold phi F; fun_prop
  obtain ⟨h₁,h₂,h₃,h₄⟩ := k_signs hε hu₀ hud hde hu hd he
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc l u) hc.continuousOn ?_,
    strictMonoOn_of_deriv_pos (convex_Icc u d) hc.continuousOn ?_,
    strictAntiOn_of_deriv_neg (convex_Icc d e) hc.continuousOn ?_,
    strictMonoOn_of_deriv_pos (convex_Ici e) hc.continuousOn ?_⟩
  · rw [interior_Icc]
    intro x hx
    rw [(phi_derivative (hl.trans_lt hx.1)).deriv]
    exact h₁ x ⟨hl.trans_lt hx.1,hx.2⟩
  · rw [interior_Icc]
    intro x hx
    rw [(phi_derivative (hu₀.trans hx.1)).deriv]
    exact h₂ x hx
  · rw [interior_Icc]
    intro x hx
    rw [(phi_derivative (hd₀.trans hx.1)).deriv]
    exact h₃ x hx
  · rw [interior_Ici]
    intro x hx
    rw [(phi_derivative (he₀.trans hx)).deriv]
    exact h₄ x hx

/-- Exhaustion of the sign cases above every nonnegative base.
The three-turn case also furnishes the sign data used at later peaks. -/
theorem classify (a b c : ℝ) (hε : 0 < ε) (hl : 0 ≤ l) :
    Few ε a b c l ∨
    (∃ u d e, l < u ∧ u < d ∧ d < e ∧ P a b c (2*u) = 0 ∧
      P a b c (2*d) = 0 ∧ P a b c (2*e) = 0 ∧
      (a < 0 ∧ 0 < b ∧ c < 0) ∧
      (StrictAntiOn (phi ε a b c) (Icc l u) ∧ StrictMonoOn (phi ε a b c) (Icc u d) ∧
       StrictAntiOn (phi ε a b c) (Icc d e) ∧ StrictMonoOn (phi ε a b c) (Ici e)) ∧
      ∃ m, Turn ε a b c d e m ∧ ∀ t > m,
        ScalarData d m t (min t e) (-(k ε a b c)) (-(k₁ ε a b c)) (k₁ ε a b c) (k₂ ε a b c)) := by
  by_cases h₃ : Three a b c l
  · obtain ⟨u,d,e,hlu,hud,hde,hu,hd,he⟩ := h₃
    exact Or.inr ⟨u,d,e,hlu,hud,hde,hu,hd,he,
      coeff_signs (mul_pos two_pos (hl.trans_lt hlu))
        (mul_lt_mul_of_pos_left hud two_pos) (mul_lt_mul_of_pos_left hde two_pos) hu hd he,
      three_monotonicity hε hl hlu hud hde hu hd he,
      full_scalar_data hε (hl.trans_lt hlu) hud hde hu hd he⟩
  · exact Or.inl (few_of_no_three hε hl h₃)

end
end Septic.Classification
end
