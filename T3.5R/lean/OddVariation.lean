import Transport
import SchwarzBridge

/-! Third variations of the two coordinate charts of an odd Liénard orbit.
The peak parameter is differentiated while the independent variable of
each chart is fixed. Only after these derivatives are taken is an ordinate
evaluated along a branch parametrized by height. -/

open Set Filter Septic Septic.Transport
open scoped Topology
noncomputable section
namespace Rotor.OddVariation

/-- The input P is the first variation of the dependent variable
with respect to t. Its next two derivatives are taken before pullback. -/
def triple (P : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) : T35.SchwarzBridge.Triple :=
  ⟨fun x => P (y x) t,fun x => deriv (P (y x)) t,fun x => deriv (deriv (P (y x))) t⟩

variable {P u X W : ℝ → ℝ → ℝ} {φ k w dw y z A B U V : ℝ → ℝ}
variable {x t a b c d v : ℝ}

/-- For fixed x, g is the scalar field as a function of state,
with α, β and c its first, second and third derivatives. -/
theorem scalar_jet {g α β : ℝ → ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x,t))
    (he : ∀ᶠ s in 𝓝 t, HasDerivAt (fun r => u r s) (g (u x s)) x)
    (ha : ∀ᶠ s in 𝓝 t, HasDerivAt g (α (u x s)) (u x s))
    (hb : ∀ᶠ s in 𝓝 t, HasDerivAt α (β (u x s)) (u x s))
    (hc : HasDerivAt β c (u x t)) :
    Jet (peak u) x t (α (u x t)) (β (u x t)) c := by
  have h₂ : ContDiffAt ℝ 2 (Function.uncurry u) (x,t) := hu.of_le (by norm_num)
  have ht : Tendsto (fun s => (x,s)) (𝓝 t) (𝓝 (x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  apply Jet.of_first (α := fun s => α (u x s)) (β := fun s => β (u x s))
    (peak_Cn (n := 3) hu)
  · filter_upwards [ht.eventually (h₂.eventually (by simp)),
      eventually_eventually_nhds.mpr he, ha] with s hs hode hα
    have hg : (fun j => deriv (fun r => u r j) x) =ᶠ[𝓝 s] (fun j => g (u x j)) :=
      hode.mono fun _ h => h.deriv
    have hd := (hα.comp s (peak_diff hs).hasDerivAt).congr_of_eventuallyEq hg
    convert! Inverse.mixed_partial hs using 1
    exact hd.deriv.symm
  · filter_upwards [ht.eventually (h₂.eventually (by simp)),hb] with s hs hβ
    exact hβ.comp s (peak_diff hs).hasDerivAt
  · exact hc.comp t (peak_diff h₂).hasDerivAt

theorem pull (h : Jet P (y x) t a b c) (hy : HasDerivAt y v x)
    (hp : P (y x) t ≠ 0) : T35.SchwarzBridge.Laws (triple P y t) x a b c v := by
  refine ⟨hp,?_,?_,?_⟩
  · convert! h.first.comp x hy using 1
    exact mul_comm _ _
  · convert! h.second.comp x hy using 1
    simp only [triple]
    ring
  · convert! h.third.comp x hy using 1
    simp only [triple]
    ring

/-- The physical height law yields the full upper-chart jet. -/
theorem upper_laws (chart : Chart u φ k w dw x (y x) t)
    (hy : HasDerivAt y v x) (hp : peak u (y x) t ≠ 0) :
    T35.SchwarzBridge.Laws (triple (peak u) y t) x (k x) (w x) (dw x) v :=
  pull chart.jet hy hp

/-- At an axial endpoint no regularity of sqrt(h) at h = 0 is required.
The panel supplies the continuous traces there. -/
theorem lower_of_panel (h : Panel 0 d t X W k) :
    T35.SchwarzBridge.Lower (triple (velocity X W) id t) d
      (fun r => X r t) (fun r => W r t) k := by
  refine ⟨⟨h.c₀,h.c₁,h.c₂,fun r hr => (h.reg r hr).pos.ne'⟩,fun _ _ => rfl,?_⟩
  intro r hr
  exact pull (y := id) (Jet.of_laws (h.smooth r hr) (h.laws r hr))
    (hasDerivAt_id r) (h.reg r (Ioo_subset_Icc_self hr)).pos.ne'

theorem side_of_branch (h : Branch 0 d t X k) (hp : 0 < peak X d t)
    (hk : ∀ r ∈ Ioo 0 d, HasDerivAt φ (k r) r) :
    T35.SchwarzLow.Side 0 d φ (fun r => X r t) (fun r => peak X r t) := by
  refine ⟨fun r hr => ((h.patch r hr).distances hr).1,
    fun r hr => ((h.patch r hr).distances hr).2,h.pos,h.positive hp,?_,?_⟩
  · intro r hr
    obtain ⟨_,hl⟩ := (h.laws r hr).self_of_nhds
    have hd := hl.height.add (hk r hr)
    rwa [sub_add_cancel] at hd
  · intro r hr
    obtain ⟨_,hl⟩ := (h.laws r hr).self_of_nhds
    exact hl.variation

theorem trace_at (hy : ContinuousWithinAt y (Icc d t) x)
    (hp : ContinuousAt (Function.uncurry P) (y x,t)) :
    ContinuousWithinAt (fun r => P (y r) t) (Icc d t) x :=
  hp.tendsto.comp (hy.prodMk continuousWithinAt_const)

/-- All three t derivatives of the upper graph have continuous traces,
including the common peak. -/
theorem upper_regular (hy : ContinuousOn y (Icc d t))
    (hc : ∀ r ∈ Icc d t, Chart u φ k w dw r (y r) t)
    (hp : ∀ r ∈ Icc d t, 0 < peak u (y r) t) :
    T35.SchwarzBridge.Regular (triple (peak u) y t) d t := by
  have h₁ (r : ℝ) (hr : r ∈ Icc d t) := peak_Cn (n := 3) (hc r hr).smooth
  have h₂ (r : ℝ) (hr : r ∈ Icc d t) := peak_Cn (n := 2) (h₁ r hr)
  have h₃ (r : ℝ) (hr : r ∈ Icc d t) := peak_Cn (n := 1) (h₂ r hr)
  exact ⟨fun r hr => trace_at (P := peak u) (hy r hr) (h₁ r hr).continuousAt,
    fun r hr => trace_at (P := peak (peak u)) (hy r hr) (h₂ r hr).continuousAt,
    fun r hr => trace_at (P := peak (peak (peak u))) (hy r hr) (h₃ r hr).continuousAt,
    fun r hr => (hp r hr).ne'⟩

/-- Recover the pair used in the weighted Schwarzian inequality,
including integrable speed traces, without imposing endpoint rates. -/
theorem weighted_pair {ξ : ℝ → ℝ}
    (h : Septic.Transport.Upper d t A B U V y z ξ)
    (rates : Rates d t A B U V k) :
    T35.SchwarzIntegral.Pair d t (-k) (fun r => ξ (y r)) (fun r => ξ (z r)) U V := by
  refine ⟨⟨h.py,fun r hr => (h.positive (r := y r) (Ico_subset_Icc_self hr) (by simp)).le,
    fun r hr => (h.up r hr).le,?_,?_⟩,
    ⟨h.pz,fun r hr => (h.positive (r := z r) (Ico_subset_Icc_self hr) (by simp)).le,
    fun r hr => (h.vp r hr).le,?_,?_⟩,congrArg ξ h.meet,?_,?_⟩
  · intro r hr
    exact ⟨_,rates.du r hr,div_nonneg (h.up r hr).le (sq_nonneg _)⟩
  · refine ⟨-y,fun r => 1 / A r,h.yc.neg,?_⟩
    intro r hr
    have hr' := Ioo_subset_Ico_self hr
    have ha := h.ap r hr'
    refine ⟨by simpa only [neg_div,neg_neg] using (h.dy r hr).neg,
      (one_div_pos.mpr ha).le,?_⟩
    rw [h.au r hr']
    field_simp
  · intro r hr
    exact ⟨_,rates.dv r hr,div_nonneg (h.vp r hr).le (sq_nonneg _)⟩
  · refine ⟨z,fun r => 1 / B r,h.zc,?_⟩
    intro r hr
    have hr' := Ioo_subset_Ico_self hr
    have hb := h.bp r hr'
    refine ⟨h.dz r hr,(one_div_pos.mpr hb).le,?_⟩
    rw [h.bv r hr']
    field_simp
  · intro r hr
    have hr' := Ioo_subset_Ico_self hr
    have ha := h.ap r hr'
    have he : HasDerivAt (fun a => A a * U a) ((-k) r * U r) r := by
      convert! (rates.da r hr').fun_mul (rates.du r hr') using 1
      simp only [Pi.neg_apply]
      field_simp
      ring
    exact he.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hr).mono
      fun a ha' => h.au a (Ioo_subset_Ico_self ha'))
  · intro r hr
    have hr' := Ioo_subset_Ico_self hr
    have hb := h.bp r hr'
    have he : HasDerivAt (fun a => B a * V a) (-(-k) r * V r) r := by
      convert! (rates.db r hr').fun_mul (rates.dv r hr') using 1
      simp only [Pi.neg_apply]
      field_simp
      ring
    exact he.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hr).mono
      fun a ha' => h.bv a (Ioo_subset_Ico_self ha'))

theorem upper_data (h : Septic.Transport.Upper d t A B U V y z (fun r => peak u r t))
    (rates : Rates d t A B U V k)
    (chart : ∀ x ∈ Icc d t, ∀ r ∈ ({y x,z x} : Set ℝ), Chart u φ k w dw x r t) :
    T35.SchwarzIntegral.Pair d t (-k) (fun x => peak u (y x) t) (fun x => peak u (z x) t) U V ∧
    T35.SchwarzBridge.Upper (triple (peak u) y t) d t (fun x => peak u (y x) t) (-U) k w dw ∧
    T35.SchwarzBridge.Upper (triple (peak u) z t) d t (fun x => peak u (z x) t) V k w dw := by
  have cy (x : ℝ) (hx : x ∈ Icc d t) := chart x hx (y x) (by simp)
  have cz (x : ℝ) (hx : x ∈ Icc d t) := chart x hx (z x) (by simp)
  have py (x : ℝ) (hx : x ∈ Icc d t) := h.positive (r := y x) hx (by simp)
  have pz (x : ℝ) (hx : x ∈ Icc d t) := h.positive (r := z x) hx (by simp)
  refine ⟨weighted_pair h rates,⟨upper_regular h.yc cy py,fun _ _ => rfl,?_⟩,
    ⟨upper_regular h.zc cz pz,fun _ _ => rfl,?_⟩⟩
  · intro r hr
    have hr' := Ioo_subset_Icc_self hr
    refine ⟨_,?_,upper_laws (cy r hr') (h.dy r hr) (py r hr').ne'⟩
    have ha := h.ap r (Ioo_subset_Ico_self hr)
    change (-1 / A r) * peak u (y r) t = -U r
    rw [h.au r (Ioo_subset_Ico_self hr)]
    field_simp
  · intro r hr
    have hr' := Ioo_subset_Icc_self hr
    refine ⟨_,?_,upper_laws (cz r hr') (h.dz r hr) (pz r hr').ne'⟩
    have hb := h.bp r (Ioo_subset_Ico_self hr)
    change (1 / B r) * peak u (z r) t = V r
    rw [h.bv r (Ioo_subset_Ico_self hr)]
    field_simp

end Rotor.OddVariation
end
