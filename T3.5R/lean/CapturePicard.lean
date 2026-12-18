import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! The translated field F(q + u(t)) has a uniform step near every
bounded region and on every compact time interval. No time derivative
of the continuous translation u is needed. -/
open Set Metric Filter
open scoped Topology NNReal
noncomputable section
namespace Rotor.Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]
variable {F : E → E} {u f g : ℝ → E} {s t T : ℝ} {q : E}

def Law (F : E → E) (u f : ℝ → E) (s : ℝ) := HasDerivAt f (F (f s + u s)) s
def Path (F : E → E) (u f : ℝ → E) (q : E) (t : ℝ) :=
  f 0 = q ∧ ∀ s ∈ Icc 0 t, Law F u f s

omit [CompleteSpace E] [ProperSpace E] [NormedSpace ℝ E] in
theorem shifted_lip {K : ℝ≥0} {S : Set E} (h : LipschitzOnWith K F S) (w : E) :
    LipschitzOnWith K (fun z => F (z+w)) {z | z+w ∈ S} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [dist_add_right] using h.dist_le_mul (x := x+w) (y := y+w) hx hy

theorem uniform (hF : ContDiff ℝ 1 F) (hu : Continuous u) (T R : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc 0 T, ∀ q : E, ‖q + u s‖ ≤ R →
      ∃ g, g s = q ∧ ∀ j ∈ Icc s (s+d), Law F u g j := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(1:ℝ)) (T+1)) hu.continuousOn
  let S := closedBall (0:E) (R+2*B+1)
  have hc : IsCompact S := isCompact_closedBall _ _
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hF.locallyLipschitz.locallyLipschitzOn
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
  let L : ℝ≥0 := ⟨|M|+1,by positivity⟩
  let d := 1/(L:ℝ)
  have hL : (1:ℝ) ≤ L := by change (1:ℝ) ≤ |M|+1; linarith [abs_nonneg M]
  have hLp : (0:ℝ) < L := by linarith
  have hd : 0 < d := one_div_pos.mpr hLp
  have hd' : d ≤ 1 := (div_le_iff₀ hLp).mpr (by linarith)
  refine ⟨d/2,half_pos hd,?_⟩
  rintro s ⟨hs,hT⟩ q hq
  have hm (j : ℝ) (hj : j ∈ Icc (s-d) (s+d)) (z : E) (hz : z ∈ closedBall q 1) :
      z+u j ∈ S := by
    have hs' := hB s ⟨by linarith,by linarith⟩
    have hj' := hB j ⟨by linarith [hj.1],by linarith [hj.2]⟩
    have hq' : ‖q‖ ≤ R+B := by
      have := norm_sub_le (q+u s) (u s)
      rw [add_sub_cancel_right] at this
      linarith
    rw [mem_closedBall,dist_eq_norm] at hz
    have := norm_add_le (z-q) q
    rw [sub_add_cancel] at this
    rw [mem_closedBall,dist_zero_right]
    linarith [norm_add_le z (u j)]
  let t₀ : Icc (s-d) (s+d) := ⟨s,by constructor <;> linarith⟩
  have hp : IsPicardLindelof (fun j z => F (z + u j)) t₀ q 1 0 L K := by
    refine ⟨?_,fun z _ => (hF.continuous.comp (continuous_const.add hu)).continuousOn,?_,?_⟩
    · intro j hj
      simp only [NNReal.coe_one]
      exact (shifted_lip hK (u j)).mono (fun z hz => hm j hj z hz)
    · intro j hj z hz
      simp only [NNReal.coe_one] at hz
      apply (hM _ (hm j hj z hz)).trans
      change M ≤ |M|+1
      linarith [le_abs_self M]
    · simp only [t₀,NNReal.coe_zero,NNReal.coe_one,sub_zero]
      rw [show s+d-s=d by ring,show s-(s-d)=d by ring,max_self,mul_one_div]
      exact le_of_eq (div_self hLp.ne')
  obtain ⟨g,hg,hg'⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨g,hg,?_⟩
  rintro j ⟨hj,hj'⟩
  exact (hg' j ⟨by linarith,by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))

end Rotor.Shift
end
