module

public import BranchFlow

@[expose] public section

/-!
# Continuation of the low branch from interior level charts

Joint smoothness at positive heights follows by transversality. Only
the axial endpoint needs an independent regularity assumption.
-/

namespace Septic.Transport

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {d t m s l x r : ℝ} {k w dw φ y z : ℝ → ℝ}
variable {X Y u : ℝ → ℝ → ℝ}


theorem Chart.smooth_inverse (h : Chart u φ k w dw x (Y x t) t)
    (hne : φ x - Y x t ≠ 0) (hs : Inverse.Solves u Y x t)
    (hc : ContinuousAt (Function.uncurry Y) (x,t)) :
    ContDiffAt ℝ 4 (Function.uncurry Y) (x,t) := by
  have hd : HasDerivAt (fun a => u a t) (φ (u (Y x t) t) - Y x t) (Y x t) := h.ode.self_of_nhds
  rw [h.value] at hd
  exact Inverse.branch_smooth (by norm_num) h.smooth hd hne hs hc

theorem Chart.near_inverse (h : Chart u φ k w dw x (Y x t) t)
    (hs : Inverse.Solves u Y x t) (hc : ContinuousAt (Function.uncurry Y) (x,t)) :
    ∀ᶠ s in 𝓝 t, Chart u φ k w dw x (Y x s) s ∧ Inverse.Solves u Y x s := by
  have ht : Tendsto (fun s => (x,s)) (𝓝 t) (𝓝 (x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hy : ContinuousAt (Y x) t := hc.tendsto.comp ht
  have hp : Tendsto (fun s => (Y x s,s)) (𝓝 t) (𝓝 (Y x t,t)) :=
    (hy.prodMk continuousAt_id).tendsto
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr hs),
    hp.eventually (h.smooth.eventually (by simp)),
    hp.eventually (eventually_eventually_nhds.mpr h.ode)] with s he hcs ho
  exact ⟨⟨he.self_of_nhds,hcs,ho,h.profile,h.first,h.second⟩,he⟩

theorem Chart.interior_above (h : Chart u φ k w dw x (above φ X x t) t)
    (hp : 0 < X x t) (hs : Inverse.Solves u (above φ X) x t)
    (hc : ContinuousAt (Function.uncurry X) (x,t)) (hf : ContDiffAt ℝ 4 φ x) :
    ContDiffAt ℝ 4 (Function.uncurry X) (x,t) ∧
      ∀ᶠ s in 𝓝 t, ∃ ξ, Inverse.Laws X (peak X) x s (k x) ξ := by
  have hφ : ContDiffAt ℝ 4 (fun z : ℝ × ℝ => φ z.1) (x,t) :=
    ContDiffAt.comp (g := φ) (x,t) hf contDiffAt_fst
  have he : φ x - above φ X x t ≠ 0 := by unfold above; linarith
  have hC : ContinuousAt (Function.uncurry (above φ X)) (x,t) := hc.add hφ.continuousAt
  have ha : ContDiffAt ℝ 4 (Function.uncurry X) (x,t) := by
    have hh := (h.smooth_inverse he hs hC).sub hφ
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall fun z => (add_sub_cancel_right (X z.1 z.2) (φ z.1)).symm
  refine ⟨ha,?_⟩
  have ht : Tendsto (fun s => (x,s)) (𝓝 t) (𝓝 (x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hn : ContinuousAt (X x) t := hc.tendsto.comp ht
  filter_upwards [h.near_inverse hs hC,hn.eventually (Ioi_mem_nhds hp),
    ht.eventually (ha.eventually (by simp))] with s h' p c
  exact ⟨_,h'.1.above_laws p h'.2 c.continuousAt⟩

theorem Chart.interior_below (h : Chart u φ k w dw x (below φ Y x t) t)
    (hp : 0 < Y x t) (hs : Inverse.Solves u (below φ Y) x t)
    (hc : ContinuousAt (Function.uncurry Y) (x,t)) (hf : ContDiffAt ℝ 4 φ x) :
    ContDiffAt ℝ 4 (Function.uncurry Y) (x,t) ∧
      ∀ᶠ s in 𝓝 t, ∃ ξ, Inverse.Laws Y (peak Y) x s (-k x) ξ := by
  have hφ : ContDiffAt ℝ 4 (fun z : ℝ × ℝ => φ z.1) (x,t) :=
    ContDiffAt.comp (g := φ) (x,t) hf contDiffAt_fst
  have he : φ x - below φ Y x t ≠ 0 := by unfold below; linarith
  have hC : ContinuousAt (Function.uncurry (below φ Y)) (x,t) := hφ.continuousAt.sub hc
  have ha : ContDiffAt ℝ 4 (Function.uncurry Y) (x,t) := by
    have hh := hφ.sub (h.smooth_inverse he hs hC)
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall fun z => (sub_sub_cancel (φ z.1) (Y z.1 z.2)).symm
  refine ⟨ha,?_⟩
  have ht : Tendsto (fun s => (x,s)) (𝓝 t) (𝓝 (x,t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hn : ContinuousAt (Y x) t := hc.tendsto.comp ht
  filter_upwards [h.near_inverse hs hC,hn.eventually (Ioi_mem_nhds hp),
    ht.eventually (ha.eventually (by simp))] with s h' p c
  exact ⟨_,h'.1.below_laws p h'.2 c.continuousAt⟩


/-- At any positive height the two inverse ordinates are transverse.
Consequently the entire lower pair follows from the upper charts at
varying base heights and two patches at the left endpoint. -/
theorem branches_of_levels
    (hc : ∀ x ∈ Ioo l t, Levels x t u X Y φ k w dw)
    (hf : ∀ x ∈ Ioo l t, ContDiffAt ℝ 4 φ x)
    (hd : d ∈ Ioo l t)
    (ha : 0 < X l t) (hb : 0 < Y l t)
    (pa : Patch X (Icc l d) l t) (pb : Patch Y (Icc l d) l t) :
    Branch l d t X k ∧ Branch l d t Y (-k) := by
  have he (x : ℝ) (hx : x ∈ Ioo l t) := hc x hx
  have high (x : ℝ) (hx : x ∈ Ioo l t) : x ∈ Ico x t := ⟨le_rfl,hx.2⟩
  have ap (x : ℝ) (hx : x ∈ Ioo l t) := (he x hx).positiveA x (high x hx)
  have bp (x : ℝ) (hx : x ∈ Ioo l t) := (he x hx).positiveB x (high x hx)
  have au (x : ℝ) (hx : x ∈ Ioo l t) :=
    ((he x hx).charts x (Ico_subset_Icc_self (high x hx)) (above φ X x t)
      (by simp)).interior_above (ap x hx) ((he x hx).levelA x (high x hx))
        ((he x hx).continuousA x (high x hx)) (hf x hx)
  have bu (x : ℝ) (hx : x ∈ Ioo l t) :=
    ((he x hx).charts x (Ico_subset_Icc_self (high x hx)) (below φ Y x t)
      (by simp)).interior_below (bp x hx) ((he x hx).levelB x (high x hx))
        ((he x hx).continuousB x (high x hx)) (hf x hx)
  have sub : Ioo l d ⊆ Ioo l t := Ioo_subset_Ioo le_rfl hd.2.le
  refine ⟨⟨?_,?_,fun x hx => (au x (sub hx)).1,fun x hx => (au x (sub hx)).2⟩,
          ⟨?_,?_,fun x hx => (bu x (sub hx)).1,fun x hx => (bu x (sub hx)).2⟩⟩
  · intro a h
    rcases h.1.eq_or_lt with e|e
    · rwa [← e]
    exact ap a ⟨e,h.2.trans_lt hd.2⟩
  · intro a h
    rcases h.1.eq_or_lt with e|e
    · rwa [← e]
    exact Patch.direct ((au a ⟨e,h.2.trans_lt hd.2⟩).1.of_le (by norm_num))
  · intro a h
    rcases h.1.eq_or_lt with e|e
    · rwa [← e]
    exact bp a ⟨e,h.2.trans_lt hd.2⟩
  · intro a h
    rcases h.1.eq_or_lt with e|e
    · rwa [← e]
    exact Patch.direct ((bu a ⟨e,h.2.trans_lt hd.2⟩).1.of_le (by norm_num))


theorem profile_smooth {ε a b c : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 4 (Physical.phi ε a b c) x := by
  unfold Physical.phi Physical.F
  have h : 2 * x ≠ 0 := (mul_pos two_pos hx).ne'
  fun_prop (disch := assumption)


theorem Patch.mono {I J : Set ℝ} (h : Patch X J x t) (hs : I ⊆ J) : Patch X I x t := by
  obtain ⟨g,Z,hg,hz,he⟩ := h
  exact ⟨g,Z,hg.mono hs,hz,he.filter_mono (nhdsWithin_mono x hs)⟩

theorem physical_branches {ε a b c : ℝ}
    (hc : ∀ x ∈ Ioo l t, Levels x t u X Y (Physical.phi ε a b c) (Physical.k ε a b c) w dw)
    (hl : 0 ≤ l) (ha : 0 < X l t) (hb : 0 < Y l t)
    (pa : Patch X (Icc l t) l t) (pb : Patch Y (Icc l t) l t) (hd : d ∈ Ioo l t) :
    Branch l d t X (Physical.k ε a b c) ∧ Branch l d t Y (-(Physical.k ε a b c)) := by
  have sub : Icc l d ⊆ Icc l t := Icc_subset_Icc le_rfl hd.2.le
  exact branches_of_levels hc (fun _ hx => profile_smooth (hl.trans_lt hx.1))
    hd ha hb (pa.mono sub) (pb.mono sub)


/-- Original-coordinate version of the endpoint patch. The time T(q,s)
solves x(T(q,s),s)=q. Only continuity of the chosen time and
transversality on the axis are required. The orientation sign is +1
or −1 for the two applications. -/
theorem Patch.of_transverse_time {ε a b c σ : ℝ} {X x y T : ℝ → ℝ → ℝ}
    (hx : ContDiffAt ℝ 3 (Function.uncurry x) (T 0 t,t))
    (hy : ContDiffAt ℝ 3 (Function.uncurry y) (T 0 t,t))
    (hd : HasDerivAt (fun q => x q t) (y (T 0 t) t) (T 0 t))
    (hne : y (T 0 t) t ≠ 0)
    (hs : Inverse.Solves x T 0 t) (hc : ContinuousAt (Function.uncurry T) (0,t))
    (he : ∀ᶠ r in 𝓝[Icc 0 t] (0 : ℝ), ∀ᶠ s in 𝓝 t,
      X r s = σ * (y (T (Real.sqrt (2*r)) s) s - Physical.phi ε a b c r)) :
    Patch X (Icc 0 t) 0 t := by
  let f : ℝ → ℝ := fun _ => y (T 0 t) t + T 0 t
  have hdx : HasDerivAt (fun q => x q t) (f 0 - T 0 t) (T 0 t) := by
    simpa [f] using hd
  have ht := Inverse.branch_smooth (by norm_num) hx hdx
    (show f 0 - T 0 t ≠ 0 by simpa [f] using hne) hs hc
  let g : ℝ → ℝ := fun r => Real.sqrt (2*r)
  let Z : ℝ → ℝ → ℝ := fun q s => σ * (y (T q s) s - ε * Physical.F a b c q)
  refine ⟨g,Z,(show Continuous g by unfold g; fun_prop).continuousWithinAt,?_,he⟩
  have hg : g 0 = 0 := by simp [g]
  rw [hg]
  have hh : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => (T p.1 p.2,p.2)) (0,t) :=
    ht.prodMk contDiffAt_snd
  have hj : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => y (T p.1 p.2) p.2) (0,t) :=
    ContDiffAt.comp (g := Function.uncurry y) (0,t) hy hh
  have hf : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => ε * Physical.F a b c p.1) (0,t) := by
    unfold Physical.F
    fun_prop
  exact contDiffAt_const.mul (hj.sub hf)

end
end Septic.Transport
end
