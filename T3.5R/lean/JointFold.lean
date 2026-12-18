import DoubleChart

/-! Stationary-zero charts with any number of analytic parameters. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.DoubleChart

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

theorem joint {F : (P × ℝ) × ℝ → ℝ} {u : P} {b t : ℝ}
    (h : ContDiffAt ℝ ω F ((u,b),t)) (hz : F ((u,b),t) = 0)
    (hs : deriv (fun s => F ((u,b),s)) t = 0)
    (htt : deriv (deriv (fun s => F ((u,b),s))) t ≠ 0)
    (hb : deriv (fun v => F ((u,v),t)) b ≠ 0) :
    ∃ B Z : P → ℝ, B u = b ∧ Z u = t ∧ AnalyticAt ℝ B u ∧ AnalyticAt ℝ Z u ∧
      (∀ᶠ x in 𝓝 u, F ((x,B x),Z x) = 0 ∧ slope F ((x,B x),Z x) = 0) ∧
      (∀ᶠ p in 𝓝 ((u,b),t), F p = 0 ∧ slope F p = 0 ↔ B p.1.1 = p.1.2 ∧ Z p.1.1 = p.2) := by
  obtain ⟨T,he,ht,hu⟩ := solve (slope_smooth h) hs htt
  let G := fun p : P × ℝ => F (p,T p)
  have hc : ContDiffAt ℝ ω (fun p => (p,T p)) (u,b) := contDiffAt_id.prodMk ht
  have hg : ContDiffAt ℝ ω G (u,b) := ContDiffAt.comp (g := F) (u,b)
    (by rw [he]; exact h) hc
  have h₂ : deriv (fun s => G (u,s)) b = deriv (fun v => F ((u,v),t)) b :=
    envelope h hs he ht (γ := fun v => (u,v)) rfl (by fun_prop)
  obtain ⟨B,hB,hBa,hBz⟩ := solve hg (by simpa [G,he] using hz) (h₂.trans_ne hb)
  have hj : ContDiffAt ℝ ω (fun w => (w,B w)) u := contDiffAt_id.prodMk hBa
  let Z := fun w => T (w,B w)
  have heZ : Z u = t := by simp only [Z,hB,he]
  have haZ : AnalyticAt ℝ Z u :=
    (ContDiffAt.comp (g := T) u (by rw [hB]; exact ht) hj).analyticAt
  have hq : ∀ᶠ p in 𝓝 ((u,b),t),
      F p = 0 ∧ slope F p = 0 ↔ B p.1.1 = p.1.2 ∧ Z p.1.1 = p.2 := by
    filter_upwards [hu,continuousAt_fst.eventually hBz] with p hp hq
    obtain ⟨⟨w,c⟩,s⟩ := p
    change F ((w,c),s) = 0 ∧ slope F ((w,c),s) = 0 ↔ B w = c ∧ T (w,B w) = s
    change slope F ((w,c),s) = 0 ↔ T (w,c) = s at hp
    rw [hp]
    change F ((w,c),T (w,c)) = 0 ↔ B w = c at hq
    constructor
    · rintro ⟨h₁,rfl⟩
      have eq := hq.mp h₁
      exact ⟨eq,by rw [eq]⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨hq.mpr rfl,rfl⟩
  refine ⟨B,Z,hB,heZ,hBa.analyticAt,haZ,?_,hq⟩
  have hk : Tendsto (fun w => ((w,B w),Z w)) (𝓝 u) (𝓝 ((u,b),t)) := by
    rw [← hB,← heZ]
    exact hj.continuousAt.prodMk haZ.continuousAt
  filter_upwards [hk.eventually hq] with w hw using hw.mpr ⟨rfl,rfl⟩

end Rotor.DoubleChart
end
