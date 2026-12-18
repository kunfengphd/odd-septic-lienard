import D3Expansion
import MMomentContinuation
import WLeadSmooth

/-! Lowest nonzero power in the primitive. The shape assumption is made
on the derivative polynomial. The sign at the lowest power is recovered
without a sign assumption on any individual coefficient. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.WLead
open OddOrbit

variable {μ : Model} {l : AnalyticFlow.Tail} {n : ℕ} {d : ℝ}

def residualTail (n : ℕ) : AnalyticFlow.Tail → ℝ → ℝ
  | [], _ => 0
  | (j,b)::l, z => b*z^(j-n) + residualTail n l z

theorem strip_power (hl : ∀ p ∈ l, n ≤ p.1) :
    Continuous (residualTail n l) ∧ residualTail n l 0 = coefficient l n ∧
    ∀ z, OddRoots.R l z = z^n * residualTail n l z := by
  induction l with
  | nil =>
    refine ⟨?_,by simp [residualTail,coefficient],by simp [residualTail,OddRoots.R]⟩
    exact continuous_const
  | cons p l ih =>
    rcases p with ⟨j,b⟩
    have hj : n ≤ j := hl (j,b) (by simp)
    obtain ⟨hc,hz,he⟩ := ih (fun p hp => hl _ (List.mem_cons_of_mem _ hp))
    refine ⟨?_,?_,?_⟩
    · exact (continuous_const.mul (continuous_id.pow (j-n))).add hc
    · rw [residualTail,hz]
      rcases hj.eq_or_lt with ht|ht
      · subst j
        simp [coefficient]
      · simp [coefficient,ht.ne',zero_pow (show j-n ≠ 0 by omega)]
    · intro z
      have hp : z^j = z^n*z^(j-n) := by rw [← pow_add,Nat.add_sub_of_le hj]
      rw [OddRoots.R,residualTail,he,hp]
      ring

theorem lowest_positive (h : Admissible μ) (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : coefficient μ.tail n = d) (hd : d ≠ 0) : 0 < d := by
  obtain ⟨hc,hz,he⟩ := strip_power hl
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 ≤ residualTail n μ.tail z := by
    filter_upwards [self_mem_nhdsWithin] with z (hz' : 0 < z)
    have hh := (OddRoots.tail_signs h.1 h.2 μ.shape hz').2.2.2
    rw [he] at hh
    exact (pos_of_mul_pos_right hh (pow_nonneg hz'.le n)).le
  have he' : 0 ≤ residualTail n μ.tail 0 :=
    ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hp
  rw [hz,hs] at he'
  exact he'.lt_of_ne hd.symm

/-- The one-sided second derivatives at n = 3, even when higher terms
are present. The limits concern the global boundary. -/
theorem threshold_second_general (h : DGlobal.coeff μ)
    (hs : coefficient μ.tail 3 = d) (hd : d ≠ 0) :
    Tendsto (deriv (deriv (Bstar μ))) (𝓝[<] (0:ℝ)) (𝓝 (10/(21*d))) ∧
    Tendsto (deriv (deriv (Bstar μ))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp := lowest_positive h.adm h.adm.1 hs hd
  obtain ⟨β,hβ,hb⟩ := edge_data h le_rfl hp h.adm.1 hs
  have hx : Edge.Data 1 d β (Bstar μ) := hb
  constructor
  · let g := fun a : ℝ => -a/d
    let f := fun a : ℝ => β (g a) / d
    have hg : ContDiffAt ℝ ω g 0 := by unfold g; fun_prop
    have hβg : ContDiffAt ℝ ω (β ∘ g) 0 :=
      ContDiffAt.comp (f := g) (g := β) _ (by simp [g]; exact hx.analytic.contDiffAt) hg
    have ha : AnalyticAt ℝ f 0 := (hβg.div_const d).analyticAt
    have hn : Tendsto g (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa [g] using hg.continuousAt.tendsto
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a (ha' : a < 0)
        exact div_pos (neg_pos.mpr ha') hp
    have he : Bstar μ =ᶠ[𝓝[<] 0] (fun a => a^2 * f a) := by
      filter_upwards [hn.eventually hx.left] with a hh
      rw [pow_one,show -(d*g a) = a by unfold g; field_simp] at hh
      rw [hh]
      unfold f g
      rw [show (1:ℕ) + 1 = 2 by rfl,div_pow,neg_sq]
      field_simp
    have hc : AnalyticAt ℝ (fun a => a^2 * f a) 0 := (analyticAt_id.pow 2).mul ha
    have hh := second_agree isOpen_Iio he hc
    rw [quadratic_second ha,show 2*f 0 = 10/(21*d) by
      simp only [f,g,neg_zero,zero_div,hβ,kappa_three]
      field_simp
      ring] at hh
    exact hh
  · have he : Bstar μ =ᶠ[𝓝[>] 0] (fun _ => (0:ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      exact Bstar_right h ha.le
    simpa using second_agree isOpen_Ioi he analyticAt_const

end Rotor.WLead
end
