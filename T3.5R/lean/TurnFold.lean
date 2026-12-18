import TurnResponse
import TurnChain

/-! Joint value and derivative expansion under geometric hypotheses.
The moving-peak and frozen-strength curves are kept separate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Turn

variable {F H : Branch} {γ β : ℝ → ℝ → ℝ} {D : Point → ℝ}
variable {t C S : ℝ → ℝ} {c₀ σ L : ℝ}

structure Configuration (F H : Branch) (γ β : ℝ → ℝ → ℝ) (D : Point → ℝ)
    (t C S : ℝ → ℝ) (c₀ σ : ℝ) : Prop where
  first : Response F γ
  second : Response H β
  balance : ∀ᶠ E in atTop, F.axis E = H.axis E ∧ F.extremum E - H.extremum E = S (C E)
  value : Tendsto C atTop (𝓝 c₀)
  root : S c₀ = 0
  slope : HasDerivAt S σ c₀
  positive : 0 < σ
  neutral : ∀ᶠ E in atTop, Neutral D t C (γ E) (β E) E
  transverse : Tendsto (fun E => dc D t C E / E) atTop (𝓝 σ)

namespace Configuration

variable (h : Configuration F H γ β D t C S c₀ σ)
include h

theorem partial_limit (u : ∀ T : Family, Tendsto T.value atTop (𝓝 L)) :
    Tendsto (fun E : ℝ => E^((4:ℝ)/3)*(deriv (γ E) E - deriv (β E) E))
      atTop (𝓝 (-(4/3)*L*(F.factor-H.factor))) := by
  have hh := ((h.first.derivative u).sub (h.second.derivative u)).add
    (displacement u h.balance)
  rw [show -(L*F.factor)/3 - -(L*H.factor)/3 + L*(H.factor-F.factor) =
    -(4/3)*L*(F.factor-H.factor) by ring] at hh
  apply hh.congr'
  filter_upwards [h.balance] with E hE
  simp only [← hE.2]
  ring

theorem derivative (u : ∀ T : Family, Tendsto T.value atTop (𝓝 L)) :
    Tendsto (fun E : ℝ => E^((7:ℝ)/3)*deriv C E)
      atTop (𝓝 (4/3*(L*(F.factor-H.factor)/σ))) := by
  have hh := (h.partial_limit u).neg.div h.transverse h.positive.ne'
  rw [show -(-(4/3)*L*(F.factor-H.factor))/σ =
    4/3*(L*(F.factor-H.factor)/σ) by ring] at hh
  apply hh.congr'
  filter_upwards [h.neutral,h.first.sweep,h.second.sweep,
    h.transverse.eventually (lt_mem_nhds h.positive),eventually_gt_atTop 0] with E hn hg hb hp hE
  have hc := hn.chain hg.2 hb.2
  have hd : 0 < dc D t C E := (div_pos_iff_of_pos_right hE).mp hp
  simp only [Pi.div_apply]
  rw [show deriv (γ E) E - deriv (β E) E = -(dc D t C E * deriv C E) by linarith only [hc],
    show (7:ℝ)/3 = 4/3 + 1 by norm_num,Real.rpow_add hE,Real.rpow_one]
  field_simp

theorem joint (u : ∀ T : Family, Tendsto T.value atTop (𝓝 L)) :
    Tendsto (fun E : ℝ => E^((4:ℝ)/3)*(C E-c₀)) atTop
      (𝓝 (-(L*(F.factor-H.factor)/σ))) ∧
    Tendsto (fun E : ℝ => E^((7:ℝ)/3)*deriv C E) atTop
      (𝓝 (4/3*(L*(F.factor-H.factor)/σ))) := by
  refine ⟨?_,h.derivative u⟩
  rw [show -(L*(F.factor-H.factor)/σ) = L*(H.factor-F.factor)/σ by ring]
  exact inversion h.value h.root h.slope h.positive (displacement u h.balance)

end Configuration

theorem joint_expansion : ∃ L > 0,
    ∀ (F H : Branch) (γ β : ℝ → ℝ → ℝ) (D : Point → ℝ)
      (t C S : ℝ → ℝ) (c₀ σ : ℝ), Configuration F H γ β D t C S c₀ σ →
    Tendsto (fun E : ℝ => E^((4:ℝ)/3)*(C E-c₀)) atTop
      (𝓝 (-(L*(F.factor-H.factor)/σ))) ∧
    Tendsto (fun E : ℝ => E^((7:ℝ)/3)*deriv C E) atTop
      (𝓝 (4/3*(L*(F.factor-H.factor)/σ))) := by
  obtain ⟨L,hL,u⟩ := universal
  exact ⟨L,hL,fun _ _ _ _ _ _ _ _ _ _ h => h.joint u⟩

end Rotor.Turn
end
