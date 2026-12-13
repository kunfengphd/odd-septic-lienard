module

public import ShotDomain
public import BranchFlow

/-!
# The graph of a family of physical excursions

Time is inverted on the entire closed half-orbit. At an interior ordinate
the local implicit inverse agrees with this choice for every nearby
ordinate and peak. The resulting height graph is jointly smooth there.
-/

@[expose] public section
open Set Filter
open scoped Topology
namespace Septic.Axis
open Septic.Physical Septic.Profile
noncomputable section

variable {ε a b c y t x s : ℝ} {X Y : ℝ → ℝ → ℝ} {L R : ℝ → ℝ}

def reverseTime (Y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) (y t : ℝ) : ℝ :=
  Function.invFunOn (fun s => Y s t) (Icc (L t) (R t)) y

def peakGraph (X Y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) (y t : ℝ) : ℝ :=
  X (reverseTime Y L R y t) t ^ 2 / 2

structure TimeFamily (ε a b c : ℝ) (X Y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) (t : ℝ) : Prop where
  near : ∀ᶠ v in 𝓝 t, Excursion ε a b c v (fun s => X s v) (fun s => Y s v) (L v) (R v)
  left : ContinuousAt L t
  right : ContinuousAt R t
  smooth : ∀ s ∈ Ioo (L t) (R t), ContDiffAt ℝ 4 (Function.uncurry X) (s,t) ∧
    ContDiffAt ℝ 4 (Function.uncurry Y) (s,t)

theorem Excursion.ordinate_anti {f g : ℝ → ℝ} {l r : ℝ}
    (h : Excursion ε a b c t f g l r) : StrictAntiOn g (Icc l r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hp => (h.ode _ hp).dy.continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro p hp
  rw [(h.ode p (Ioo_subset_Icc_self hp)).dy.deriv]
  exact neg_neg_of_pos (h.positive p hp)

theorem reverseTime_eq
    (h : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t))
    (hs : s ∈ Icc (L t) (R t)) :
    reverseTime Y L R (Y s t) t = s :=
  h.ordinate_anti.injOn.leftInvOn_invFunOn hs

theorem graph_at
    (h : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t))
    (hs : s ∈ Icc (L t) (R t)) :
    peakGraph X Y L R (Y s t) t = X s t ^ 2 / 2 := by
  rw [peakGraph,reverseTime_eq h hs]

theorem ordinate_interior
    (h : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t))
    (hs : s ∈ Ioo (L t) (R t)) :
    Y s t ∈ Ioo (Y (R t) t) (Y (L t) t) := by
  have hlr := (h.left.trans h.right).le
  have hc := Ioo_subset_Icc_self hs
  exact ⟨h.ordinate_anti hc (right_mem_Icc.mpr hlr) hs.2,
    h.ordinate_anti (left_mem_Icc.mpr hlr) hc hs.1⟩

theorem reverse_inside
    (h : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t))
    (hy : y ∈ Ioo (Y (R t) t) (Y (L t) t)) :
    reverseTime Y L R y t ∈ Ioo (L t) (R t) ∧ Y (reverseTime Y L R y t) t = y := by
  have hc : ContinuousOn (fun s => Y s t) (Icc (L t) (R t)) :=
    fun _ hs => (h.ode _ hs).dy.continuousAt.continuousWithinAt
  have him := hc.image_Ioo_of_strictAntiOn (h.left.trans h.right).le h.ordinate_anti
  obtain ⟨s,hs,rfl⟩ := (show y ∈ (fun v => Y v t) '' Ioo (L t) (R t) by rw [him]; exact hy)
  rw [reverseTime_eq h (Ioo_subset_Icc_self hs)]
  exact ⟨hs,rfl⟩

theorem closed_time_graph
    (h : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    ClosedGraph ε a b c (fun y => peakGraph X Y L R y t) (Y (R t) t) (Y (L t) t) := by
  obtain ⟨τ,_,hτ,_,G⟩ := closed_graph (h.left.trans h.right) h.ode h.start h.finish h.positive
  have he : EqOn (fun y => peakGraph X Y L R y t) (arc (fun s => X s t) τ)
      (Icc (Y (R t) t) (Y (L t) t)) := by
    intro y hy
    obtain ⟨hs,he⟩ := hτ y hy
    exact (congrArg (fun v => peakGraph X Y L R v t) he.symm).trans (graph_at h hs)
  refine ⟨G.ordered,G.cont.congr he,(he (left_mem_Icc.mpr G.ordered.le)).trans G.lower,
    (he (right_mem_Icc.mpr G.ordered.le)).trans G.upper,?_⟩
  intro y hy
  have hh := he (Ioo_subset_Icc_self hy)
  obtain ⟨hp,hd⟩ := G.interior y hy
  refine ⟨hp.trans_eq hh.symm,?_⟩
  change HasDerivAt _ (phi ε a b c (peakGraph X Y L R y t) - y) y
  rw [show peakGraph X Y L R y t = arc (fun s => X s t) τ y from hh]
  exact hd.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hy).mono
    fun _ hx => he (Ioo_subset_Icc_self hx))

theorem TimeFamily.graph (H : TimeFamily ε a b c X Y L R t) :
    ClosedGraph ε a b c (fun y => peakGraph X Y L R y t) (Y (R t) t) (Y (L t) t) :=
  closed_time_graph H.near.self_of_nhds

theorem peak_ordinate
    (h : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    Y 0 t = phi ε a b c t := by
  have he : phi ε a b c (X 0 t ^ 2 / 2) = ε * F a b c (X 0 t) :=
    phi_at_right (h.positive 0 ⟨h.left,h.right⟩).le
  exact h.turn.trans (he.symm.trans (congrArg (phi ε a b c) h.peak))

theorem height_at_peak
    (h : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    peakGraph X Y L R (phi ε a b c t) t = t := by
  rw [← peak_ordinate h]
  exact (graph_at h (s := 0) ⟨h.left.le,h.right.le⟩).trans h.peak

theorem TimeFamily.atPeak (H : TimeFamily ε a b c X Y L R t) :
    ∀ᶠ v in 𝓝 t, peakGraph X Y L R (phi ε a b c v) v = v :=
  H.near.mono fun _ h => height_at_peak h

theorem TimeFamily.peak (H : TimeFamily ε a b c X Y L R t) :
    Peak ε a b c (fun y => peakGraph X Y L R y t)
      (Y (R t) t) (Y (L t) t) (phi ε a b c t) := by
  have h := H.near.self_of_nhds
  have hi := ordinate_interior h (s := 0) ⟨h.left,h.right⟩
  rw [peak_ordinate h] at hi
  obtain ⟨z,hz,_⟩ := H.graph.unique_peak
  have hcrit := (H.graph.interior _ hi).2.deriv
  rw [height_at_peak h,sub_self] at hcrit
  rw [hz.onlyCritical _ hi hcrit]
  exact hz


/-- The local implicit inverse remains between the moving endpoint times.
Injectivity then identifies it with the inverse on the closed arc. -/
theorem TimeFamily.implicit_time (H : TimeFamily ε a b c X Y L R t)
    (hy : y ∈ Ioo (Y (R t) t) (Y (L t) t)) :
    ContDiffAt ℝ 4 (Function.uncurry (reverseTime Y L R)) (y,t) ∧
    ∀ᶠ q : ℝ × ℝ in 𝓝 (y,t), q.1 ∈ Ioo (Y (R q.2) q.2) (Y (L q.2) q.2) := by
  have h := H.near.self_of_nhds
  let j := reverseTime Y L R y t
  have ⟨hj,hj'⟩ := reverse_inside h hy
  have hd : HasDerivAt (fun s => Y s t) (-X j t + j - j) j := by
    rw [add_sub_cancel_right]
    exact (h.ode j (Ioo_subset_Icc_self hj)).dy
  have hn : -X j t + j - j ≠ 0 := by
    rw [add_sub_cancel_right]
    exact neg_ne_zero.mpr (h.positive j hj).ne'
  obtain ⟨g,hg,hgc,hgs,_⟩ := Inverse.exists_branch (φ := fun _ => -X j t + j)
    (by norm_num : (4 : WithTop ℕ∞) ≠ 0) (H.smooth j hj).2 hj' hd hn
  have hcl : ContinuousAt (fun q : ℝ × ℝ => L q.2) (y,t) := H.left.comp continuousAt_snd
  have hcr : ContinuousAt (fun q : ℝ × ℝ => R q.2) (y,t) := H.right.comp continuousAt_snd
  have gl : L t < Function.uncurry g (y,t) := by
    change L t < g y t
    rw [hg]
    exact hj.1
  have gr : Function.uncurry g (y,t) < R t := by
    change g y t < R t
    rw [hg]
    exact hj.2
  have hn' : ∀ᶠ q : ℝ × ℝ in 𝓝 (y,t), reverseTime Y L R q.1 q.2 = g q.1 q.2 ∧
      q.1 ∈ Ioo (Y (R q.2) q.2) (Y (L q.2) q.2) := by
    filter_upwards [hcl.eventually_lt hgc.continuousAt gl,
      hgc.continuousAt.eventually_lt hcr gr,hgs,continuousAt_snd.eventually H.near]
      with q hq hr hs he
    have hq' : g q.1 q.2 ∈ Ioo (L q.2) (R q.2) := ⟨hq,hr⟩
    have heq := reverseTime_eq he (Ioo_subset_Icc_self hq')
    have hmem := ordinate_interior he hq'
    rw [hs] at heq hmem
    exact ⟨heq,hmem⟩
  exact ⟨hgc.congr_of_eventuallyEq (hn'.mono fun _ h => h.1),hn'.mono fun _ h => h.2⟩

theorem TimeFamily.graph_smooth (H : TimeFamily ε a b c X Y L R t)
    (hy : y ∈ Ioo (Y (R t) t) (Y (L t) t)) :
    ContDiffAt ℝ 4 (Function.uncurry (peakGraph X Y L R)) (y,t) := by
  have hj := (reverse_inside H.near.self_of_nhds hy).1
  have hg := (H.implicit_time hy).1
  have hs : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => (reverseTime Y L R q.1 q.2,q.2)) (y,t) :=
    hg.prodMk contDiffAt_snd
  have hx := (H.smooth _ hj).1.comp (y,t) hs
  exact (hx.pow 2).div_const 2

/-- Each interior point of the physical graph gives all the local
chart inputs, including the height derivatives of the profile. -/
theorem TimeFamily.chart (H : TimeFamily ε a b c X Y L R t)
    (hy : y ∈ Ioo (Y (R t) t) (Y (L t) t)) (he : peakGraph X Y L R y t = x) :
    Transport.Chart (peakGraph X Y L R) (phi ε a b c) (k ε a b c)
      (k₁ ε a b c) (k₂ ε a b c) x y t := by
  have hx := (H.graph.interior _ hy).1.trans_eq he
  refine ⟨he,H.graph_smooth hy,?_,?_,?_,k₁_derivative hx⟩
  · filter_upwards [(H.implicit_time hy).2,continuousAt_snd.eventually H.near] with q hq ht
    exact ((closed_time_graph ht).interior q.1 hq).2
  · exact (eventually_gt_nhds hx).mono fun _ h => phi_derivative h
  · exact (eventually_gt_nhds hx).mono fun _ h => k_derivative h


end
end Septic.Axis
end
