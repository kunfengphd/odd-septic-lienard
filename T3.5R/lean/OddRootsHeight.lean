import OddRootsPositive
import Mathlib.Order.Monotone.Union

/-! Strict monotonicity intervals in peak height. An isolated quadratic
contact of P does not split an interval of strict monotonicity of φ. -/
open Set Rotor.AnalyticFlow Rotor.OddJet T35.Shape
noncomputable section
namespace Rotor.OddRoots

variable {l : Tail} {ε a b c u v z : ℝ} {f g φ : ℝ → ℝ}

theorem height_down (hε : 0 < ε) (hu : 0 ≤ u)
    (hn : ∀ y ∈ Ioo u v, P l a b c y < 0) :
    StrictAntiOn (heightLaw l ε a b c) (Icc (u/2) (v/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (height_continuous _ _ _ _ _).continuousOn
  rw [interior_Icc]
  intro x hx
  have h := hx.1
  have h' := hx.2
  have hx₀ : 0 < x := by linarith
  rw [(height_derivative l ε a b c hx₀).deriv,k]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε
    (hn _ ⟨by linarith,by linarith⟩)) (Real.sqrt_pos.2 (mul_pos two_pos hx₀))

theorem height_up (hε : 0 < ε) (hu : 0 ≤ u)
    (hn : ∀ y ∈ Ioo u v, 0 < P l a b c y) :
    StrictMonoOn (heightLaw l ε a b c) (Icc (u/2) (v/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (height_continuous _ _ _ _ _).continuousOn
  rw [interior_Icc]
  intro x hx
  have h := hx.1
  have h' := hx.2
  have hx₀ : 0 < x := by linarith
  rw [(height_derivative l ε a b c hx₀).deriv,k]
  exact div_pos (mul_pos hε (hn _ ⟨by linarith,by linarith⟩))
    (Real.sqrt_pos.2 (mul_pos two_pos hx₀))

theorem height_tail (hε : 0 < ε) (hu : 0 ≤ u)
    (hn : ∀ y > u, 0 < P l a b c y) :
    StrictMonoOn (heightLaw l ε a b c) (Ici (u/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (height_continuous _ _ _ _ _).continuousOn
  rw [interior_Ici]
  intro x hx
  have h : u/2 < x := hx
  have hx₀ : 0 < x := by linarith
  rw [(height_derivative l ε a b c hx₀).deriv,k]
  exact div_pos (mul_pos hε (hn _ (by linarith))) (Real.sqrt_pos.2 (mul_pos two_pos hx₀))

theorem rise_join (huv : u ≤ v) (h : StrictMonoOn φ (Icc u v))
    (h' : StrictMonoOn φ (Ici v)) : StrictMonoOn φ (Ici u) := by
  rw [← Icc_union_Ici_eq_Ici huv]
  exact h.union h' (isGreatest_Icc huv) isLeast_Ici

theorem fall_join (huv : u ≤ v) (hvz : v ≤ z) (h : StrictAntiOn φ (Icc u v))
    (h' : StrictAntiOn φ (Icc v z)) : StrictAntiOn φ (Icc u z) := by
  rw [← Icc_union_Icc_eq_Icc huv hvz]
  exact h.union h' (isGreatest_Icc huv) (isLeast_Icc hvz)

def Valley (φ : ℝ → ℝ) : Prop :=
  ∃ d > 0, StrictAntiOn φ (Icc 0 d) ∧ StrictMonoOn φ (Ici d)

structure FourIntervals (φ : ℝ → ℝ) (d₁ d e : ℝ) : Prop where
  pos : 0 < d₁
  first : d₁ < d
  second : d < e
  left : StrictAntiOn φ (Icc 0 d₁)
  inner : StrictMonoOn φ (Icc d₁ d)
  outer : StrictAntiOn φ (Icc d e)
  right : StrictMonoOn φ (Ici e)

theorem Three.intervals (hε : 0 < ε) (H : Three (P l a b c) g u v z) :
    FourIntervals (heightLaw l ε a b c) (u/2) (v/2) (z/2) := by
  refine ⟨half_pos H.pos,by linarith [H.uv],by linarith [H.vz],?_,
    height_up hε H.pos.le H.gap,
    height_down hε (H.pos.trans H.uv).le H.nextGap,
    height_tail hε ((H.pos.trans H.uv).trans H.vz).le H.after⟩
  simpa only [zero_div] using height_down hε le_rfl H.before

theorem negative_intervals (hε : 0 < ε) (H : Cases (P l a b c) (P₁ l a b) (P₂ l a)) :
    Valley (heightLaw l ε a b c) ∨
    ∃ u v z, Three (P l a b c) (P₁ l a b) u v z ∧
      FourIntervals (heightLaw l ε a b c) (u/2) (v/2) (z/2) := by
  rcases H with ⟨u,H⟩|⟨u,v,H⟩|⟨u,v,z,H⟩
  · refine Or.inl ⟨u/2,half_pos H.pos,?_,height_tail hε H.pos.le H.after⟩
    simpa only [zero_div] using height_down hε le_rfl H.before
  · have h₁ : StrictAntiOn (heightLaw l ε a b c) (Icc 0 (u/2)) := by
      simpa only [zero_div] using height_down hε le_rfl H.before
    have h₂ := height_tail hε (H.pos.trans H.order).le H.after
    have huv : u/2 ≤ v/2 := by linarith [H.order]
    left
    rcases H.inner with ⟨hn,_⟩|⟨hp,_⟩
    · exact ⟨v/2,half_pos (H.pos.trans H.order),fall_join (half_pos H.pos).le huv h₁
        (height_down hε H.pos.le hn),h₂⟩
    · exact ⟨u/2,half_pos H.pos,h₁,rise_join huv (height_up hε H.pos.le hp) h₂⟩
  · exact Or.inr ⟨u,v,z,H,H.intervals hε⟩

theorem Pair.upper_derivative (hε : 0 < ε) (H : Pair f g u v) :
    ∀ x > v/2, 0 < k₁ ε f g x := by
  intro x hx
  have h : 0 < 2*x := by linarith [H.pos,H.order]
  exact div_pos (mul_pos hε (H.tail _ (by linarith))) (pow_pos (Real.sqrt_pos.2 h) 3)

theorem positive_intervals (hε : 0 < ε)
    (H : PositiveCases (P l a b c) (P₁ l a b) (P₂ l a)) :
    let φ := heightLaw l ε a b c
    StrictMonoOn φ (Ici 0) ∨ Valley φ ∨
    ∃ u v, Pair (P l a b c) (P₁ l a b) u v ∧
      StrictMonoOn φ (Icc 0 (u/2)) ∧ StrictAntiOn φ (Icc (u/2) (v/2)) ∧
      StrictMonoOn φ (Ici (v/2)) ∧
      ∀ x > v/2, 0 < k₁ ε (P l a b c) (P₁ l a b) x := by
  rcases H with h|⟨u,H⟩|⟨u,v,H⟩
  · left
    simpa only [zero_div] using height_tail hε le_rfl h
  · have h₂ := height_tail hε H.pos.le H.after
    rcases H.kind with ⟨hn,_⟩|⟨hp,_⟩
    · refine Or.inr (Or.inl ⟨u/2,half_pos H.pos,?_,h₂⟩)
      simpa only [zero_div] using height_down hε le_rfl hn
    · refine Or.inl (rise_join (half_pos H.pos).le ?_ h₂)
      simpa only [zero_div] using height_up hε le_rfl hp
  · refine Or.inr (Or.inr ⟨u,v,H,?_,height_down hε H.pos.le H.between,
      height_tail hε (H.pos.trans H.order).le H.after,H.upper_derivative hε⟩)
    simpa only [zero_div] using height_up hε le_rfl H.before

/-- A negative prefix, followed by a strictly increasing branch. -/
def NegativePrefix (φ : ℝ → ℝ) : Prop :=
  ∃ e > 0, (∀ x ∈ Ioc 0 e, φ x < 0) ∧ StrictMonoOn φ (Ici e)

theorem Valley.prefix_negative (H : Valley φ) (h0 : φ 0 = 0) : NegativePrefix φ := by
  obtain ⟨d,hd,hL,hR⟩ := H
  exact ⟨d,hd,fun _ hx => (hL ⟨le_rfl,hd.le⟩ ⟨hx.1.le,hx.2⟩ hx.1).trans_eq h0,hR⟩

theorem FourIntervals.prefix_negative (H : FourIntervals φ u v z) (h0 : φ 0 = 0)
    (hv : φ v < 0) : NegativePrefix φ := by
  refine ⟨z,(H.pos.trans H.first).trans H.second,?_,H.right⟩
  intro x hx
  rcases le_or_gt x u with h|h
  · exact (H.left ⟨le_rfl,H.pos.le⟩ ⟨hx.1.le,h⟩ hx.1).trans_eq h0
  rcases le_or_gt x v with h'|h'
  · exact (H.inner.monotoneOn ⟨h.le,h'⟩ ⟨H.first.le,le_rfl⟩ h').trans_lt hv
  · exact (H.outer ⟨le_rfl,H.second.le⟩ ⟨h'.le,hx.2⟩ h').trans hv

/-- D4 dichotomy directly from the coefficient assumptions. The equality
φ(v/2)=0 is handled by the weak height inequality of the Schwarzian route. -/
theorem negative_dispatch (hl : High l) (hne : poly l ≠ 0)
    (h : ∀ z > 0, 0 ≤ P₃ l z) (hc : c < 0) (hε : 0 < ε) (a b : ℝ) :
    NegativePrefix (heightLaw l ε a b c) ∨
    ∃ u v z w, Three (P l a b c) (P₁ l a b) u v z ∧
      w ∈ Ioo v z ∧ P l a b c w < 0 ∧ 0 ≤ heightLaw l ε a b c (v/2) := by
  rcases negative_intervals hε (classify_tail hl hne h a b c hc) with H|⟨u,v,z,H,G⟩
  · exact Or.inl (H.prefix_negative (height_zero _ _ _ _ _))
  rcases lt_or_ge (heightLaw l ε a b c (v/2)) 0 with h'|h'
  · exact Or.inl (G.prefix_negative (height_zero _ _ _ _ _) h')
  · obtain ⟨w,hvw,hwz⟩ := exists_between H.vz
    exact Or.inr ⟨u,v,z,w,H,⟨hvw,hwz⟩,H.nextGap w ⟨hvw,hwz⟩,h'⟩

end Rotor.OddRoots
end
