module

public import Transport

@[expose] public section

/-!
# From level curves to comparison data

The low endpoints may be parametrized by a continuous change of
height. In the upper region the inverse branches are specified by their
level identities and their side relative to the moving maximum.
-/

namespace Septic.Transport

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {d t m s l x r : ℝ} {k w dw φ y z : ℝ → ℝ}
variable {X Y u : ℝ → ℝ → ℝ}


def above (φ : ℝ → ℝ) (X : ℝ → ℝ → ℝ) (a s : ℝ) := X a s + φ a
def below (φ : ℝ → ℝ) (Y : ℝ → ℝ → ℝ) (a s : ℝ) := φ a - Y a s

/-- Pull the first-order laws back through the positive ordinate. -/
theorem Chart.above_laws (h : Chart u φ k w dw x (above φ X x t) t)
    (hp : 0 < X x t) (hs : Inverse.Solves u (above φ X) x t)
    (hc : ContinuousAt (Function.uncurry X) (x,t)) :
    Inverse.Laws X (peak X) x t (k x) (peak u (above φ X x t) t) := by
  have hφ : ContinuousAt (fun z : ℝ × ℝ => φ z.1) (x,t) :=
    h.profile.self_of_nhds.continuousAt.tendsto.comp continuousAt_fst.tendsto
  have he : φ x - above φ X x t ≠ 0 := by
    unfold above
    linarith
  have hl := Inverse.laws_of_flow hs (h.smooth.of_le (by norm_num)) (hc.add hφ)
    h.ode he h.profile.self_of_nhds
  have hg : Inverse.gap φ (above φ X) = X := by
    funext a s
    simp only [Inverse.gap,above,add_sub_cancel_right]
  have hw : Inverse.speed (above φ X) = peak X := by
    funext a s
    exact deriv_add_const (φ a)
  rw [hg,hw] at hl
  exact hl

/-- The negative ordinate changes the sign of both the distance
and the speed, and replaces k by −k. -/
theorem Chart.below_laws (h : Chart u φ k w dw x (below φ Y x t) t)
    (hp : 0 < Y x t) (hs : Inverse.Solves u (below φ Y) x t)
    (hc : ContinuousAt (Function.uncurry Y) (x,t)) :
    Inverse.Laws Y (peak Y) x t (-k x) (peak u (below φ Y x t) t) := by
  have hφ : ContinuousAt (fun z : ℝ × ℝ => φ z.1) (x,t) :=
    h.profile.self_of_nhds.continuousAt.tendsto.comp continuousAt_fst.tendsto
  have he : φ x - below φ Y x t ≠ 0 := by
    unfold below
    linarith
  have hl := (Inverse.laws_of_flow hs (h.smooth.of_le (by norm_num)) (hφ.sub hc)
    h.ode he h.profile.self_of_nhds).neg
  have hg : (fun a s => -Inverse.gap φ (below φ Y) a s) = Y := by
    funext a s
    unfold Inverse.gap below
    ring
  have hw : (fun a s => -Inverse.speed (below φ Y) a s) = peak Y := by
    funext a s
    change -deriv (fun v => φ a - Y a v) s = deriv (Y a) s
    rw [deriv_const_sub,neg_neg]
  rw [hg,hw] at hl
  exact hl

theorem Chart.normalization (h : Chart u φ k w dw t (φ t) t)
    (hp : ∀ᶠ s in 𝓝 t, u (φ s) s = s) : peak u (φ t) t = 1 := by
  have hd : HasDerivAt (fun a => u a t) (φ (u (φ t) t) - φ t) (φ t) := h.ode.self_of_nhds
  rw [h.value,sub_self] at hd
  exact Inverse.peak_normalization (h.smooth.differentiableAt (by norm_num))
    hp h.profile.self_of_nhds.differentiableAt hd


/-- A single upper height range is covered by both inverse branches.
No smoothness of X,Y with respect to height is required at the peak. -/
structure Levels (d t : ℝ) (u X Y : ℝ → ℝ → ℝ) (φ k w dw : ℝ → ℝ) : Prop where
  dt : d < t
  atPeak : ∀ᶠ s in 𝓝 t, u (φ s) s = s
  vanishA : X t t = 0
  vanishB : Y t t = 0
  aboveC : ContinuousOn (fun a => above φ X a t) (Icc d t)
  belowC : ContinuousOn (fun a => below φ Y a t) (Icc d t)
  charts : ∀ a ∈ Icc d t, ∀ r ∈ ({above φ X a t,below φ Y a t} : Set ℝ),
    Chart u φ k w dw a r t
  positiveA : ∀ a ∈ Ico d t, 0 < X a t
  positiveB : ∀ a ∈ Ico d t, 0 < Y a t
  continuousA : ∀ a ∈ Ico d t, ContinuousAt (Function.uncurry X) (a,t)
  continuousB : ∀ a ∈ Ico d t, ContinuousAt (Function.uncurry Y) (a,t)
  levelA : ∀ a ∈ Ico d t, Inverse.Solves u (above φ X) a t
  levelB : ∀ a ∈ Ico d t, Inverse.Solves u (below φ Y) a t

theorem Levels.first (h : Levels d t u X Y φ k w dw) (hx : x ∈ Ico d t) :
    Inverse.Laws X (peak X) x t (k x) (peak u (above φ X x t) t) ∧
    Inverse.Laws Y (peak Y) x t (-k x) (peak u (below φ Y x t) t) := by
  have hc := h.charts x (Ico_subset_Icc_self hx)
  exact ⟨(hc (above φ X x t) (by simp)).above_laws
      (h.positiveA x hx) (h.levelA x hx) (h.continuousA x hx),
    (hc (below φ Y x t) (by simp)).below_laws
      (h.positiveB x hx) (h.levelB x hx) (h.continuousB x hx)⟩

theorem Levels.upper (h : Levels d t u X Y φ k w dw) :
    Upper d t (fun a => X a t) (fun a => Y a t) (fun a => peak X a t)
      (fun a => peak Y a t) (fun a => above φ X a t) (fun a => below φ Y a t)
      (fun a => peak u a t) := by
  have hp : above φ X t t = φ t := by rw [above,h.vanishA,zero_add]
  have hb : below φ Y t t = φ t := by rw [below,h.vanishB,sub_zero]
  have ht : t ∈ Icc d t := ⟨h.dt.le,le_rfl⟩
  have hc : Chart u φ k w dw t (φ t) t := h.charts t ht (φ t) (by simp [hp])
  have hu : peak u (above φ X t t) t = 1 := by rw [hp]; exact hc.normalization h.atPeak
  exact Upper.of_laws h.dt h.aboveC h.belowC (hp.trans hb.symm) hu h.charts
    (fun a ha => ⟨h.positiveA a ha,rfl,(h.first ha).1⟩)
    (fun a ha => ⟨h.positiveB a ha,rfl,(h.first ha).2⟩)


theorem Levels.continuous (h : Levels d t u X Y φ k w dw) :
    ContinuousOn (fun a => X a t) (Icc d t) ∧ ContinuousOn (fun a => Y a t) (Icc d t) := by
  have hc : ContinuousOn φ (Icc d t) := fun a ha =>
    (h.charts a ha (above φ X a t) (by simp)).profile.self_of_nhds.continuousAt.continuousWithinAt
  constructor
  · apply (h.aboveC.sub hc).congr
    intro a _
    simp only [Pi.sub_apply,above,add_sub_cancel_right]
  · apply (hc.sub h.belowC).congr
    intro a _
    simp only [Pi.sub_apply,below,sub_sub_cancel]

theorem Levels.matching (h : Levels d t u X Y φ k w dw)
    (hld : l < d) (hp : Branch l d t X k) (hq : Branch l d t Y (-k)) :
    Matching u (velocity X (peak X) d) (above φ X d) d t (above φ X d t) (peak X d t) ∧
    Matching u (velocity Y (peak Y) d) (below φ Y d) d t (below φ Y d t) (-peak Y d t) := by
  have hd : d ∈ Ico d t := ⟨le_rfl,h.dt⟩
  have hdl : d ∈ Icc l d := ⟨hld.le,le_rfl⟩
  have ht : Tendsto (fun s => (d,s)) (𝓝 t) (𝓝 (d,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hc := h.charts d (Ico_subset_Icc_self hd)
  exact ⟨Matching.plus (X := X) (hc (above φ X d t) (by simp)) rfl
      ((hp.patch d hdl).near hdl) (ht.eventually (h.levelA d hd)),
    Matching.minus (Y := Y) (hc (below φ Y d t) (by simp)) rfl
      ((hq.patch d hdl).near hdl) (ht.eventually (h.levelB d hd))⟩


/-- Assemble the data at the low section l directly from two distance
functions and the inverse level curves through the upper region. -/
def assemble_of_branches
    (hld : l < d) (hp : Branch l d t X k) (hq : Branch l d t Y (-k))
    (h : Levels d t u X Y φ k w dw) (hk : k d = 0)
    (S : Profile.ScalarData d m t s (-k) (-w) w dw)
    (h₁ : 0 < ∫ x in l..d, k x * C₁ (fun r => X r t) (fun r => Y r t)
      (fun r => peak X r t) (fun r => peak Y r t) x)
    (h₂ : 0 < ∫ x in l..d, k x * C₂ (fun r => X r t) (fun r => Y r t)
      (fun r => peak X r t) (fun r => peak Y r t) x) :
    ArcData d m t (Flow.Z (velocity X (peak X) l) (velocity Y (peak Y) l) t)
      (deriv (Flow.ratioLog (velocity X (peak X) l) (velocity Y (peak Y) l)) t) := by
  have hd : d ∈ Ico d t := ⟨le_rfl,h.dt⟩
  obtain ⟨hplus,hminus⟩ := h.matching hld hp hq
  exact assemble_of_flow hld (hp.panel (h.upper.up d hd)) (hq.panel (h.upper.vp d hd))
    h.upper h.charts hk hplus hminus (fun _ ha => ⟨_,_,h.first ha⟩) S h₁ h₂

end
end Septic.Transport
end
