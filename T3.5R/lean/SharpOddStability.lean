import OddBifurcation

/-! Stability on the physical positive half-axis.  Energy is differentiated
in the peak coordinate.  The multiplier is taken after both crossings. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit
variable {μ : Model} {t : ℝ}

def multiplier (μ : Model) (t : ℝ) := deriv (nextHit μ ∘ nextHit μ) (α μ t)

theorem live.return_data (hp : live μ t) (he : E μ t = 0) :
    α μ t ∈ returnDomain μ ∧ (nextHit μ ∘ nextHit μ) (α μ t) = α μ t ∧
    HasDerivAt (nextHit μ ∘ nextHit μ) ((deriv (β μ) t / deriv (α μ) t)^2) (α μ t) := by
  have hf := hp.next.trans (hp.zero.mp he).symm
  have hn : HasDerivAt (nextHit μ) (deriv (β μ) t / deriv (α μ) t) (α μ t) :=
    Septic.ReturnMap.section_hasDerivAt (to_regular hp.α_analytic)
      hp.β_analytic.differentiableAt hp.α_deriv hp.germ
  refine ⟨⟨hp.start, hf.symm ▸ hp.start⟩, by simp [hf], ?_⟩
  have hn' : HasDerivAt (nextHit μ) (deriv (β μ) t / deriv (α μ) t)
      (nextHit μ (α μ t)) := by rw [hf]; exact hn
  rw [sq]
  exact hn'.comp (α μ t) hn

theorem live.energy_slope (hp : live μ t) (he : E μ t = 0) :
    deriv (E μ) t = α μ t * (deriv (α μ) t - deriv (β μ) t) := by
  have hf : E μ = fun s => (α μ s ^ 2 - β μ s ^ 2) / 2 := by
    ext s
    unfold E OddAxis.D AnalyticFlow.energy α β
    rw [neg_sq]
  have hd := (((hp.α_analytic.differentiableAt.hasDerivAt.pow 2).sub
    (hp.β_analytic.differentiableAt.hasDerivAt.pow 2)).div_const 2).deriv
  simp only [Pi.sub_apply, Pi.pow_apply] at hd
  rw [hf, hd, ← hp.zero.mp he]
  norm_num
  ring

theorem live.multiplier (hp : live μ t) (he : E μ t = 0) :
    (0 < deriv (E μ) t ↔ multiplier μ t ∈ Ioo 0 1) ∧
    (deriv (E μ) t < 0 ↔ 1 < multiplier μ t) ∧
    (deriv (E μ) t = 0 ↔ multiplier μ t = 1) := by
  have ha := hp.α_deriv
  have hb := hp.β_deriv
  have hr := div_pos hb ha
  have hlt : deriv (β μ) t < deriv (α μ) t ↔ deriv (β μ) t / deriv (α μ) t < 1 :=
    (div_lt_one ha).symm
  have hgt : deriv (α μ) t < deriv (β μ) t ↔ 1 < deriv (β μ) t / deriv (α μ) t :=
    (one_lt_div ha).symm
  have heq : deriv (β μ) t = deriv (α μ) t ↔ deriv (β μ) t / deriv (α μ) t = 1 :=
    (div_eq_one_iff_eq ha.ne').symm
  have hneg (x : ℝ) : α μ t * x < 0 ↔ x < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hp.α_pos (b := x) (c := (0 : ℝ)))
  unfold Rotor.OddOrbit.multiplier
  rw [(hp.return_data he).2.2.deriv, hp.energy_slope he, mul_pos_iff_of_pos_left hp.α_pos,
    hneg, mul_eq_zero, or_iff_right hp.α_pos.ne',
    sub_pos, sub_neg, sub_eq_zero, hlt, hgt, eq_comm.trans heq]
  generalize deriv (β μ) t / deriv (α μ) t = q at hr ⊢
  rw [mem_Ioo, and_iff_right (pow_pos hr 2)]
  constructor
  · constructor <;> intro h <;> nlinarith
  constructor
  · constructor <;> intro h <;> nlinarith
  constructor <;> intro h <;> nlinarith

end Rotor.OddOrbit
