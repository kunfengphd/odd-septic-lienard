import DoubleChart

open Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.DoubleChart

/-- Any continuous solution germ of the two equations coincides with
the analytic germ, even if its coefficients leave the admissible set. -/
theorem local_unique {F : Args → ℝ} {u b t : ℝ}
    (h : ContDiffAt ℝ ω F ((u,b),t)) (hz : F ((u,b),t) = 0)
    (hs : deriv (fun s => F ((u,b),s)) t = 0)
    (htt : deriv (deriv (fun s => F ((u,b),s))) t ≠ 0)
    (hb : deriv (fun v => F ((u,v),t)) b ≠ 0) :
    ∃ B Z : ℝ → ℝ, ∀ᶠ p in 𝓝 ((u,b),t),
      F p = 0 ∧ slope F p = 0 ↔ B p.1.1 = p.1.2 ∧ Z p.1.1 = p.2 := by
  obtain ⟨T,he,ht,hu⟩ := solve (slope_smooth h) hs htt
  let G := fun p : ℝ × ℝ => F (p,T p)
  have hc : ContDiffAt ℝ ω (fun p => (p,T p)) (u,b) := contDiffAt_id.prodMk ht
  have hg : ContDiffAt ℝ ω G (u,b) := ContDiffAt.comp (g := F) (u,b)
    (by rw [he]; exact h) hc
  have h₂ : deriv (fun s => G (u,s)) b = deriv (fun v => F ((u,v),t)) b :=
    envelope h hs he ht (γ := fun v => (u,v)) rfl (by fun_prop)
  obtain ⟨B,_,_,hB⟩ := solve hg (by simpa [G,he] using hz) (h₂.trans_ne hb)
  refine ⟨B,fun w => T (w,B w),?_⟩
  filter_upwards [hu,continuousAt_fst.eventually hB] with p hp hq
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

end Rotor.DoubleChart
end
