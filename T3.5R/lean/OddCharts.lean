import OddOrbit

/-! The local time of crossing is determined by strict monotonicity. The
peak graph is defined using the inverse on the whole interval. At height
zero the time chart is smooth in distance, with the square root taken
only after this smooth chart has been constructed. This module generalizes
the time and ordinate construction of the septic case. -/
open Filter Set Septic
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t l r z d h s x y : ℝ} {X Y : ℝ → ℝ → ℝ} {L R : ℝ → ℝ}
def reverseTime (Y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) (y t : ℝ) : ℝ :=
  Function.invFunOn (fun s => Y s t) (Icc (L t) (R t)) y

def peakGraph (X Y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) (y t : ℝ) : ℝ :=
  X (reverseTime Y L R y t) t ^ 2 / 2

structure TimeFamily (μ : Model) (X Y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) (t : ℝ) : Prop where
  near : ∀ᶠ v in 𝓝 t, Excursion μ v (fun s => X s v) (fun s => Y s v) (L v) (R v)
  left : ContinuousAt L t
  right : ContinuousAt R t
  smooth : ∀ s ∈ Ioo (L t) (R t), ContDiffAt ℝ 4 (Function.uncurry X) (s,t) ∧
    ContDiffAt ℝ 4 (Function.uncurry Y) (s,t)

theorem Excursion.ordinate_anti {f g : ℝ → ℝ} {l r : ℝ}
    (h : Excursion μ t f g l r) : StrictAntiOn g (Icc l r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hp => (h.ode _ hp).dy.continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro p hp
  rw [(h.ode p (Ioo_subset_Icc_self hp)).dy.deriv]
  exact neg_neg_of_pos (h.positive p hp)

theorem reverseTime_eq
    (h : Excursion μ t (fun s => X s t) (fun s => Y s t) (L t) (R t))
    (hs : s ∈ Icc (L t) (R t)) :
    reverseTime Y L R (Y s t) t = s :=
  h.ordinate_anti.injOn.leftInvOn_invFunOn hs

theorem graph_at
    (h : Excursion μ t (fun s => X s t) (fun s => Y s t) (L t) (R t))
    (hs : s ∈ Icc (L t) (R t)) :
    peakGraph X Y L R (Y s t) t = X s t ^ 2 / 2 := by
  rw [peakGraph,reverseTime_eq h hs]

theorem ordinate_interior
    (h : Excursion μ t (fun s => X s t) (fun s => Y s t) (L t) (R t))
    (hs : s ∈ Ioo (L t) (R t)) :
    Y s t ∈ Ioo (Y (R t) t) (Y (L t) t) := by
  have hlr := (h.left.trans h.right).le
  have hc := Ioo_subset_Icc_self hs
  exact ⟨h.ordinate_anti hc (right_mem_Icc.mpr hlr) hs.2,
    h.ordinate_anti (left_mem_Icc.mpr hlr) hc hs.1⟩

theorem reverse_inside
    (h : Excursion μ t (fun s => X s t) (fun s => Y s t) (L t) (R t))
    (hy : y ∈ Ioo (Y (R t) t) (Y (L t) t)) :
    reverseTime Y L R y t ∈ Ioo (L t) (R t) ∧ Y (reverseTime Y L R y t) t = y := by
  have hc : ContinuousOn (fun s => Y s t) (Icc (L t) (R t)) :=
    fun _ hs => (h.ode _ hs).dy.continuousAt.continuousWithinAt
  have him := hc.image_Ioo_of_strictAntiOn (h.left.trans h.right).le h.ordinate_anti
  obtain ⟨s,hs,rfl⟩ := (show y ∈ (fun v => Y v t) '' Ioo (L t) (R t) by rw [him]; exact hy)
  rw [reverseTime_eq h (Ioo_subset_Icc_self hs)]
  exact ⟨hs,rfl⟩

theorem closed_time_graph
    (h : Excursion μ t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    ClosedGraph μ (fun y => peakGraph X Y L R y t) (Y (R t) t) (Y (L t) t) := by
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
  rw [show peakGraph X Y L R y t = arc (fun s => X s t) τ y from hh]
  exact hd.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hy).mono
    fun _ hx => he (Ioo_subset_Icc_self hx))

theorem TimeFamily.graph (H : TimeFamily μ X Y L R t) :
    ClosedGraph μ (fun y => peakGraph X Y L R y t) (Y (R t) t) (Y (L t) t) :=
  closed_time_graph H.near.self_of_nhds

theorem peak_ordinate
    (h : Excursion μ t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    Y 0 t = phi μ t := by
  have he : phi μ (X 0 t ^ 2 / 2) = force μ (X 0 t) :=
    phi_at_right (h.positive 0 ⟨h.left,h.right⟩).le
  exact h.turn.trans (he.symm.trans (congrArg (phi μ) h.peak))

theorem height_at_peak
    (h : Excursion μ t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    peakGraph X Y L R (phi μ t) t = t := by
  rw [← peak_ordinate h]
  exact (graph_at h (s := 0) ⟨h.left.le,h.right.le⟩).trans h.peak

theorem TimeFamily.atPeak (H : TimeFamily μ X Y L R t) :
    ∀ᶠ v in 𝓝 t, peakGraph X Y L R (phi μ v) v = v :=
  H.near.mono fun _ h => height_at_peak h

theorem TimeFamily.peak (H : TimeFamily μ X Y L R t) :
    Peak μ (fun y => peakGraph X Y L R y t)
      (Y (R t) t) (Y (L t) t) (phi μ t) := by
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
theorem TimeFamily.implicit_time (H : TimeFamily μ X Y L R t)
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

theorem TimeFamily.graph_smooth (H : TimeFamily μ X Y L R t)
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
theorem TimeFamily.chart (H : TimeFamily μ X Y L R t)
    (hy : y ∈ Ioo (Y (R t) t) (Y (L t) t)) (he : peakGraph X Y L R y t = x) :
    Transport.Chart (peakGraph X Y L R) (phi μ) (k μ)
      (k₁ μ) (k₂ μ) x y t := by
  have hx := (H.graph.interior _ hy).1.trans_eq he
  refine ⟨he,H.graph_smooth hy,?_,?_,?_,k₁_derivative hx⟩
  · filter_upwards [(H.implicit_time hy).2,continuousAt_snd.eventually H.near] with q hq ht
    exact ((closed_time_graph ht).interior q.1 hq).2
  · exact (eventually_gt_nhds hx).mono fun _ h => phi_derivative h
  · exact (eventually_gt_nhds hx).mono fun _ h => k_derivative h


open Septic.Transport
variable {u A B : ℝ → ℝ → ℝ}
theorem continuous_selection {f s : ℝ → ℝ} {I J : Set ℝ}
    (hc : IsCompact I) (hf : ContinuousOn f I) (hi : InjOn f I)
    (h : ∀ x ∈ J, s x ∈ I ∧ f (s x) = x) : ContinuousOn s J := by
  have hd := continuous_inverse_on_compact hc hf hi.leftInvOn_invFunOn
  have sub : J ⊆ f '' I := fun x hx => ⟨s x,(h x hx).1,(h x hx).2⟩
  apply (hd.mono sub).congr
  intro x hx
  exact (hi.leftInvOn_invFunOn (h x hx).1).symm.trans
    (congrArg (Function.invFunOn f I) (h x hx).2)

def straddles (μ : Model) (u A B : ℝ → ℝ → ℝ) (l r t : ℝ) :=
  ∀ x ∈ Icc 0 t,
    above (phi μ) A x t ∈ Icc (phi μ t) r ∧
    u (above (phi μ) A x t) t = x ∧
    below (phi μ) B x t ∈ Icc l (phi μ t) ∧
    u (below (phi μ) B x t) t = x

theorem side_equations (h : ∀ᶠ v in 𝓝 t, ∃ l r, straddles μ u A B l r v)
    (hd : d ∈ Ioo 0 t) :
    Inverse.Solves u (above (phi μ) A) d t ∧
    Inverse.Solves u (below (phi μ) B) d t := by
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,t), p.1 ∈ Icc (0:ℝ) p.2 := by
    have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,t), 0 < p.1 :=
      continuousAt_fst.eventually (Ioi_mem_nhds hd.1)
    have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,t), p.1 < p.2 :=
      continuousAt_fst.eventually_lt continuousAt_snd hd.2
    exact (h₁.and h₂).mono fun _ hp => ⟨hp.1.le,hp.2.le⟩
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 (d,t), ∃ l r, straddles μ u A B l r p.2 :=
    (show Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 (d,t)) (𝓝 t) from continuousAt_snd).eventually h
  constructor <;> filter_upwards [ha,hh] with p hp hq <;> obtain ⟨_,_,S⟩ := hq
  · exact (S p.1 hp).2.1
  · exact (S p.1 hp).2.2.2

theorem levels_of_graph
    (G : ClosedGraph μ (fun y => u y t) l r)
    (K : Peak μ (fun y => u y t) l r (phi μ t))
    (ht : ∀ᶠ v in 𝓝 t, u (phi μ v) v = v)
    (S : straddles μ u A B l r t)
    (Sn : ∀ᶠ v in 𝓝 t, ∃ l r, straddles μ u A B l r v)
    (charts : ∀ y ∈ Ioo l r, ∀ x, u y t = x →
      Transport.Chart u (phi μ) (k μ) (k₁ μ) (k₂ μ) x y t)
    (cont : ∀ x ∈ Ioo 0 t, ContinuousAt (Function.uncurry A) (x,t) ∧
      ContinuousAt (Function.uncurry B) (x,t))
    (hd : d ∈ Ioo 0 t) :
    Levels d t u A B (phi μ) (k μ) (k₁ μ) (k₂ μ) := by
  have hi := K.inside
  have hz := ht.self_of_nhds
  have sel := fun x (hx : x ∈ Icc d t) => S x ⟨hd.1.le.trans hx.1,hx.2⟩
  have hsub (x : ℝ) (hx : x ∈ Ico d t) : x ∈ Ioo 0 t := ⟨hd.1.trans_le hx.1,hx.2⟩
  have inner (x : ℝ) (hx : x ∈ Icc d t) :
      above (phi μ) A x t ∈ Ioo l r ∧ below (phi μ) B x t ∈ Ioo l r := by
    obtain ⟨ha,ea,hb,eb⟩ := sel x hx
    have hx' := (hd.1.trans_le hx.1).ne'
    refine ⟨⟨hi.1.trans_le ha.1,ha.2.lt_of_ne ?_⟩,⟨hb.1.lt_of_ne ?_,hb.2.trans_lt hi.2⟩⟩
    · intro e
      rw [e] at ea
      exact hx' (ea.symm.trans G.upper)
    · intro e
      rw [← e] at eb
      exact hx' (eb.symm.trans G.lower)
  have pos (x : ℝ) (hx : x ∈ Ico d t) : 0 < A x t ∧ 0 < B x t := by
    have hx' := Ico_subset_Icc_self hx
    obtain ⟨ha,ea,hb,eb⟩ := sel x hx'
    obtain ⟨ia,ib⟩ := inner x hx'
    have au := ha.1.lt_of_ne (fun h => hx.2.ne (ea.symm.trans ((congrArg (fun y => u y t) h.symm).trans hz)))
    have bl := hb.2.lt_of_ne (fun h => hx.2.ne (eb.symm.trans ((congrArg (fun y => u y t) h).trans hz)))
    have a' := (K.upperSign _ ⟨au,ia.2⟩).2
    have b' := (K.lowerSign _ ⟨ib.1,bl⟩).2
    rw [ea] at a'
    rw [eb] at b'
    unfold above at a'
    unfold below at b'
    constructor <;> linarith
  obtain ⟨ha,ea,hb,eb⟩ := sel t (right_mem_Icc.mpr hd.2.le)
  have hA := K.decreasing.injOn ha (left_mem_Icc.mpr hi.2.le) (ea.trans hz.symm)
  have hB := K.increasing.injOn hb (right_mem_Icc.mpr hi.1.le) (eb.trans hz.symm)
  refine ⟨hd.2,ht,by simpa [above] using hA,by simpa [below] using hB,?_,?_,?_,
    fun x hx => (pos x hx).1,fun x hx => (pos x hx).2,
    fun x hx => (cont x (hsub x hx)).1,fun x hx => (cont x (hsub x hx)).2,
    fun x hx => (side_equations Sn (hsub x hx)).1,
    fun x hx => (side_equations Sn (hsub x hx)).2⟩
  · exact continuous_selection isCompact_Icc (G.cont.mono (Icc_subset_Icc hi.1.le le_rfl))
      K.decreasing.injOn (fun x hx => ⟨(sel x hx).1,(sel x hx).2.1⟩)
  · exact continuous_selection isCompact_Icc (G.cont.mono (Icc_subset_Icc le_rfl hi.2.le))
      K.increasing.injOn (fun x hx => (sel x hx).2.2)
  · intro x hx y hy
    rcases hy with h|h
    · rw [show y = above (phi μ) A x t from h]
      exact charts _ (inner x hx).1 _ (sel x hx).2.1
    · rw [show y = below (phi μ) B x t from h]
      exact charts _ (inner x hx).2 _ (sel x hx).2.2.2

section
variable {x y : ℝ → ℝ}
theorem patch_time {σ : ℝ} {X x y T : ℝ → ℝ → ℝ}
    (hx : ContDiffAt ℝ 3 (Function.uncurry x) (T 0 t,t))
    (hy : ContDiffAt ℝ 3 (Function.uncurry y) (T 0 t,t))
    (hd : HasDerivAt (fun q => x q t) (y (T 0 t) t) (T 0 t))
    (hne : y (T 0 t) t ≠ 0)
    (hs : Inverse.Solves x T 0 t) (hc : ContinuousAt (Function.uncurry T) (0,t))
    (he : ∀ᶠ r in 𝓝[Icc 0 t] (0 : ℝ), ∀ᶠ s in 𝓝 t,
      X r s = σ * (y (T (Real.sqrt (2*r)) s) s - phi μ r)) :
    Patch X (Icc 0 t) 0 t := by
  let f : ℝ → ℝ := fun _ => y (T 0 t) t + T 0 t
  have hdx : HasDerivAt (fun q => x q t) (f 0 - T 0 t) (T 0 t) := by
    simpa [f] using hd
  have ht := Inverse.branch_smooth (by norm_num) hx hdx
    (show f 0 - T 0 t ≠ 0 by simpa [f] using hne) hs hc
  let g : ℝ → ℝ := fun r => Real.sqrt (2*r)
  let Z : ℝ → ℝ → ℝ := fun q s => σ * (y (T q s) s - force μ q)
  refine ⟨g,Z,(show Continuous g by unfold g; fun_prop).continuousWithinAt,?_,he⟩
  have hg : g 0 = 0 := by simp [g]
  rw [hg]
  have hh : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => (T p.1 p.2,p.2)) (0,t) :=
    ht.prodMk contDiffAt_snd
  have hj : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => y (T p.1 p.2) p.2) (0,t) :=
    ContDiffAt.comp (g := Function.uncurry y) (0,t) hy hh
  have hf : ContDiffAt ℝ 3 (fun p : ℝ × ℝ => force μ p.1) (0,t) := by
    exact ((force_smooth μ).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)).contDiffAt.comp (0,t) contDiffAt_fst
  exact contDiffAt_const.mul (hj.sub hf)
def entry (X : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (h t : ℝ) :=
  Function.invFunOn (fun s => X s t) (Icc (L t) 0) (Real.sqrt (2*h))

def leave (X : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (h t : ℝ) :=
  Function.invFunOn (fun s => X s t) (Icc 0 (R t)) (Real.sqrt (2*h))

def distanceA (μ : Model) (X Y : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (h t : ℝ) :=
  Y (entry X L h t) t - phi μ h

def distanceB (μ : Model) (X Y : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (h t : ℝ) :=
  phi μ h - Y (leave X R h t) t

structure Moving (μ : Model) (X Y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) (t : ℝ) : Prop where
  near : ∀ᶠ s in 𝓝 t, Excursion μ s (fun j => X j s) (fun j => Y j s) (L s) (R s)
  left : ContinuousAt L t
  right : ContinuousAt R t
  xC : ∀ j ∈ Icc (L t) (R t), ContDiffAt ℝ 4 (Function.uncurry X) (j,t)
  yC : ∀ j ∈ Icc (L t) (R t), ContDiffAt ℝ 4 (Function.uncurry Y) (j,t)


theorem Excursion.monotone_parts (e : Excursion μ t x y l r) :
    StrictMonoOn x (Icc l 0) ∧ StrictAntiOn x (Icc 0 r) := by
  have h0 : (0 : ℝ) ∈ Ioo l r := ⟨e.left,e.right⟩
  have hy : StrictAntiOn y (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc l r)
    · exact fun a ha => (e.ode a ha).dy.continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Icc] at ha
      rw [(e.ode a (Ioo_subset_Icc_self ha)).dy.deriv]
      exact neg_neg_of_pos (e.positive a ha)
  obtain ⟨τ,hτ,_,_,hg⟩ := closed_graph (e.left.trans e.right) e.ode e.start e.finish e.positive
  have hm (a : ℝ) (ha : a ∈ Ioo l r) : y a ∈ Ioo (y r) (y l) :=
    ⟨hy (Ioo_subset_Icc_self ha) ⟨ha.1.le.trans ha.2.le,le_rfl⟩ ha.2,
     hy ⟨le_rfl,ha.1.le.trans ha.2.le⟩ (Ioo_subset_Icc_self ha) ha.1⟩
  have hd (j : ℝ) (ha : j ∈ Ioo l r) :
      deriv (arc x τ) (y j) = force μ (x j) - y j := by
    rw [(hg.interior (y j) (hm j ha)).2.deriv]
    unfold arc
    rw [hτ j (Ioo_subset_Icc_self ha),phi_at_right (e.positive j ha).le]
  have hz : deriv (arc x τ) (y 0) = 0 := (hd 0 h0).trans (sub_eq_zero.mpr e.turn.symm)
  have hs := peak_signs isOpen_Ioo ordConnected_Ioo hg.interior (hm 0 h0) hz
  have xc : ContinuousOn x (Icc l r) :=
    fun a ha => (e.ode a ha).dx.continuousAt.continuousWithinAt
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc l 0) (xc.mono (Icc_subset_Icc le_rfl e.right.le))
    intro p hp
    rw [interior_Icc] at hp
    have h : p ∈ Ioo l r := ⟨hp.1,hp.2.trans e.right⟩
    have hn := hs.2.1 _ (hm p h) (hy (Ioo_subset_Icc_self h) (Ioo_subset_Icc_self h0) hp.2)
    rw [hd p h] at hn
    rw [(e.ode p (Ioo_subset_Icc_self h)).dx.deriv]
    exact sub_pos.mpr (sub_neg.mp hn)
  · apply strictAntiOn_of_deriv_neg (convex_Icc 0 r) (xc.mono (Icc_subset_Icc e.left.le le_rfl))
    intro p hp
    rw [interior_Icc] at hp
    have h : p ∈ Ioo l r := ⟨e.left.trans hp.1,hp.2⟩
    have hn := hs.1 _ (hm p h) (hy (Ioo_subset_Icc_self h0) (Ioo_subset_Icc_self h) hp.1)
    rw [hd p h] at hn
    rw [(e.ode p (Ioo_subset_Icc_self h)).dx.deriv]
    exact sub_neg.mpr (sub_pos.mp hn)


theorem Excursion.crossings
    (e : Excursion μ t (fun j => X j t) (fun j => Y j t) (L t) (R t))
    (hh : h ∈ Icc 0 t) :
    entry X L h t ∈ Icc (L t) 0 ∧ X (entry X L h t) t = Real.sqrt (2*h) ∧
    leave X R h t ∈ Icc 0 (R t) ∧ X (leave X R h t) t = Real.sqrt (2*h) := by
  have hc : ContinuousOn (fun j => X j t) (Icc (L t) (R t)) :=
    fun j hj => (e.ode j hj).dx.continuousAt.continuousWithinAt
  have h0 : 0 < X 0 t := e.positive 0 ⟨e.left,e.right⟩
  have hq : Real.sqrt (2*h) ≤ X 0 t :=
    (Real.sqrt_le_iff).mpr ⟨h0.le,by linarith [e.peak,hh.2]⟩
  have hn := Real.sqrt_nonneg (2*h)
  have hl := intermediate_value_Icc e.left.le
    (hc.mono (Icc_subset_Icc le_rfl e.right.le))
    (show Real.sqrt (2*h) ∈ Icc (X (L t) t) (X 0 t) from ⟨e.start ▸ hn,hq⟩)
  have hr := intermediate_value_Icc' e.right.le
    (hc.mono (Icc_subset_Icc e.left.le le_rfl))
    (show Real.sqrt (2*h) ∈ Icc (X (R t) t) (X 0 t) from ⟨e.finish ▸ hn,hq⟩)
  exact ⟨Function.invFunOn_mem hl,Function.invFunOn_eq hl,
    Function.invFunOn_mem hr,Function.invFunOn_eq hr⟩


/-- Bracket a moving inverse by two fixed interior points. This proof
also covers a base endpoint at which the inverse function theorem in
the height coordinate would fail. -/
theorem monotone_selector {α : Type*} {F : Filter α}
    {A B S Q : α → ℝ} {W : α → ℝ → ℝ} {w : ℝ → ℝ} {s : ℝ}
    (ha : Tendsto A F (𝓝 l)) (hb : Tendsto B F (𝓝 r))
    (hm : StrictMonoOn w (Icc l r)) (hs : s ∈ Icc l r)
    (hq : Tendsto Q F (𝓝 (w s)))
    (hc : ∀ j ∈ Ioo l r, Tendsto (fun p => W p j) F (𝓝 (w j)))
    (he : ∀ᶠ p in F, StrictMonoOn (W p) (Icc (A p) (B p)) ∧
      S p ∈ Icc (A p) (B p) ∧ W p (S p) = Q p) :
    Tendsto S F (𝓝 s) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb'
    rcases lt_or_ge b l with h|h
    · filter_upwards [ha.eventually (Ioi_mem_nhds h),he] with p hp ep
      exact lt_of_lt_of_le hp ep.2.1.1
    obtain ⟨j,hbj,hjs⟩ := exists_between hb'
    have hj : j ∈ Ioo l r := ⟨h.trans_lt hbj,hjs.trans_le hs.2⟩
    have hlt := hm (Ioo_subset_Icc_self hj) hs hjs
    filter_upwards [ha.eventually (Iio_mem_nhds hj.1),hb.eventually (Ioi_mem_nhds hj.2),
      (hc j hj).eventually_lt hq hlt,he] with p hp hq' hval ep
    have hj' : j ∈ Icc (A p) (B p) := ⟨le_of_lt hp,le_of_lt hq'⟩
    rw [← ep.2.2] at hval
    exact hbj.trans ((ep.1.lt_iff_lt hj' ep.2.1).mp hval)
  · intro b hb'
    rcases lt_or_ge r b with h|h
    · filter_upwards [hb.eventually (Iio_mem_nhds h),he] with p hp ep
      exact lt_of_le_of_lt ep.2.1.2 hp
    obtain ⟨j,hsj,hjb⟩ := exists_between hb'
    have hj : j ∈ Ioo l r := ⟨hs.1.trans_lt hsj,hjb.trans_le h⟩
    have hlt := hm hs (Ioo_subset_Icc_self hj) hsj
    filter_upwards [ha.eventually (Iio_mem_nhds hj.1),hb.eventually (Ioi_mem_nhds hj.2),
      hq.eventually_lt (hc j hj) hlt,he] with p hp hq' hval ep
    have hj' : j ∈ Icc (A p) (B p) := ⟨le_of_lt hp,le_of_lt hq'⟩
    rw [← ep.2.2] at hval
    exact ((ep.1.lt_iff_lt ep.2.1 hj').mp hval).trans hjb


theorem Moving.times (H : Moving μ X Y L R t)
    {F : Filter (ℝ × ℝ)} (hh : h ∈ Icc 0 t)
    (hf : Tendsto Prod.fst F (𝓝 h)) (hs : Tendsto Prod.snd F (𝓝 t))
    (hr : ∀ᶠ p in F, p.1 ∈ Icc 0 p.2) :
    Tendsto (Function.uncurry (entry X L)) F (𝓝 (entry X L h t)) ∧
    Tendsto (Function.uncurry (leave X R)) F (𝓝 (leave X R h t)) := by
  have e := H.near.self_of_nhds
  have hm := e.monotone_parts
  obtain ⟨hu,hux,hv,hvx⟩ := e.crossings hh
  have hc (j : ℝ) (hj : j ∈ Icc (L t) (R t)) :
      Tendsto (fun p => X j p.2) F (𝓝 (X j t)) :=
    (H.xC j hj).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hs)
  have hq : Tendsto (fun p => Real.sqrt (2 * p.1)) F (𝓝 (Real.sqrt (2*h))) :=
    (tendsto_const_nhds.mul hf).sqrt
  constructor
  · refine monotone_selector (F := F) (A := fun p => L p.2) (B := fun _ => 0)
      (W := fun p j => X j p.2) (Q := fun p => Real.sqrt (2 * p.1))
      (H.left.tendsto.comp (f := Prod.snd) hs) tendsto_const_nhds hm.1 hu ?_ ?_ ?_
    · rw [hux]
      exact hq
    · exact fun j hj => hc j ⟨hj.1.le,(hj.2.trans e.right).le⟩
    · filter_upwards [hs.eventually H.near,hr] with p hp hp'
      have hh' := hp.crossings hp'
      exact ⟨hp.monotone_parts.1,hh'.1,hh'.2.1⟩
  · refine monotone_selector (F := F) (A := fun _ => 0) (B := fun p => R p.2)
      (W := fun p j => -X j p.2) (Q := fun p => -Real.sqrt (2 * p.1))
      (w := fun j => -X j t) tendsto_const_nhds (H.right.tendsto.comp (f := Prod.snd) hs) hm.2.neg hv ?_ ?_ ?_
    · rw [hvx]
      exact hq.neg
    · exact fun j hj => (hc j ⟨(e.left.trans hj.1).le,hj.2.le⟩).neg
    · filter_upwards [hs.eventually H.near,hr] with p hp hp'
      have hh' := hp.crossings hp'
      exact ⟨hp.monotone_parts.2.neg,hh'.2.2.1,congrArg Neg.neg hh'.2.2.2⟩

theorem Moving.continuous (H : Moving μ X Y L R t) (hh : h ∈ Ioo 0 t) :
    ContinuousAt (Function.uncurry (distanceA μ X Y L)) (h,t) ∧
    ContinuousAt (Function.uncurry (distanceB μ X Y R)) (h,t) := by
  have hr : ∀ᶠ p : ℝ × ℝ in 𝓝 (h,t), p.1 ∈ Icc 0 p.2 := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hh.1),
      (isOpen_lt continuous_fst continuous_snd).eventually_mem (show (h,t) ∈
        {p : ℝ × ℝ | p.1 < p.2} from hh.2)] with p hp hq
    exact ⟨le_of_lt hp,le_of_lt hq⟩
  have e := H.near.self_of_nhds
  obtain ⟨hu,_,hv,_⟩ := e.crossings (Ioo_subset_Icc_self hh)
  obtain ⟨hU,hV⟩ := H.times (Ioo_subset_Icc_self hh)
    continuousAt_fst.tendsto continuousAt_snd.tendsto hr
  have hA : ContinuousAt (fun p : ℝ × ℝ => Y (entry X L p.1 p.2) p.2) (h,t) :=
    (H.yC _ ⟨hu.1,hu.2.trans e.right.le⟩).continuousAt.tendsto.comp
      (hU.prodMk_nhds continuousAt_snd.tendsto)
  have hB : ContinuousAt (fun p : ℝ × ℝ => Y (leave X R p.1 p.2) p.2) (h,t) :=
    (H.yC _ ⟨e.left.le.trans hv.1,hv.2⟩).continuousAt.tendsto.comp
      (hV.prodMk_nhds continuousAt_snd.tendsto)
  have hp : ContinuousAt (fun p : ℝ × ℝ => phi μ p.1) (h,t) :=
    (phi_derivative hh.1).continuousAt.tendsto.comp continuousAt_fst.tendsto
  exact ⟨hA.sub hp,hp.sub hB⟩

theorem Moving.endpoint (H : Moving μ X Y L R t)
    {j : ℝ} (hj : j ∈ Icc (L t) (R t)) (hx : X j t = 0) (hy : Y j t ≠ 0)
    (σ : ℝ) (U : ℝ → ℝ → ℝ)
    (hu : Tendsto (Function.uncurry U) ((𝓝[Icc 0 t] 0) ×ˢ (𝓝 t)) (𝓝 j))
    (hv : ∀ᶠ p : ℝ × ℝ in (𝓝[Icc 0 t] 0) ×ˢ (𝓝 t),
      X (U p.1 p.2) p.2 = Real.sqrt (2 * p.1)) :
    Transport.Patch (fun a' s => σ * (Y (U a' s) s - phi μ a')) (Icc 0 t) 0 t := by
  let f : ℝ → ℝ := fun _ => Y j t + j
  have hd : HasDerivAt (fun a => X a t) (Y j t) j := by
    simpa [hx,force_zero] using (H.near.self_of_nhds.ode j hj).dx
  obtain ⟨T,hT,hc,hs,he⟩ := Inverse.exists_branch (by norm_num) (H.xC j hj) hx
    (show HasDerivAt (fun a => X a t) (f 0 - j) j by simpa [f] using hd)
    (show f 0 - j ≠ 0 by simpa [f] using hy)
  have hf : Tendsto Prod.fst ((𝓝[Icc 0 t] 0) ×ˢ (𝓝 t)) (𝓝 (0 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hq : Tendsto (fun p => Real.sqrt (2 * p.1)) ((𝓝[Icc 0 t] 0) ×ˢ (𝓝 t)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ)) |>.mul hf).sqrt
  have ht := (hq.prodMk_nhds tendsto_snd).prodMk_nhds hu
  have heq : ∀ᶠ p : ℝ × ℝ in (𝓝[Icc 0 t] 0) ×ˢ (𝓝 t),
      U p.1 p.2 = T (Real.sqrt (2 * p.1)) p.2 := by
    filter_upwards [ht.eventually he,hv] with p hp hx'
    exact (hp.mp hx').symm
  refine patch_time (x := X) (y := Y) (T := T) (σ := σ)
    (μ := μ) (by rw [hT]; exact (H.xC j hj).of_le (by norm_num))
    (by rw [hT]; exact (H.yC j hj).of_le (by norm_num))
    (by rw [hT]; exact hd) (by rw [hT]; exact hy) hs hc.continuousAt ?_
  · filter_upwards [heq.curry] with a' ha
    filter_upwards [ha] with s hs'
    rw [hs']


theorem Excursion.peak_positive (e : Excursion μ t x y l r) : 0 < t := by
  rw [← e.peak]
  exact half_pos (sq_pos_of_pos (e.positive 0 ⟨e.left,e.right⟩))

theorem Excursion.at_axis
    (e : Excursion μ t (fun j => X j t) (fun j => Y j t) (L t) (R t)) :
    entry X L 0 t = L t ∧ leave X R 0 t = R t := by
  obtain ⟨hu,hux,hv,hvx⟩ := e.crossings (h := 0) ⟨le_rfl,e.peak_positive.le⟩
  rw [mul_zero,Real.sqrt_zero] at hux hvx
  exact ⟨e.monotone_parts.1.injOn hu ⟨le_rfl,e.left.le⟩ (hux.trans e.start.symm),
    e.monotone_parts.2.injOn hv ⟨e.right.le,le_rfl⟩ (hvx.trans e.finish.symm)⟩

theorem Moving.patches (H : Moving μ X Y L R t) :
    Transport.Patch (distanceA μ X Y L) (Icc 0 t) 0 t ∧
    Transport.Patch (distanceB μ X Y R) (Icc 0 t) 0 t := by
  have e := H.near.self_of_nhds
  have hf : Tendsto Prod.fst ((𝓝[Icc 0 t] 0) ×ˢ (𝓝 t)) (𝓝 (0 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hs : Tendsto Prod.snd ((𝓝[Icc 0 t] 0) ×ˢ (𝓝 t)) (𝓝 t) := tendsto_snd
  have hr : ∀ᶠ p : ℝ × ℝ in (𝓝[Icc 0 t] 0) ×ˢ (𝓝 t), p.1 ∈ Icc 0 p.2 := by
    have hm : ∀ᶠ p : ℝ × ℝ in (𝓝[Icc 0 t] 0) ×ˢ (𝓝 t), p.1 ∈ Icc 0 t :=
      tendsto_fst.eventually self_mem_nhdsWithin
    filter_upwards [hm,hf.eventually_lt hs e.peak_positive] with p hp hlt
    exact ⟨hp.1,hlt.le⟩
  obtain ⟨hu,hv⟩ := H.times ⟨le_rfl,e.peak_positive.le⟩ hf hs hr
  rw [e.at_axis.1] at hu
  rw [e.at_axis.2] at hv
  have hlr := (e.left.trans e.right).le
  have ha := H.endpoint (left_mem_Icc.mpr hlr) e.start e.transverse.1 1 (entry X L) hu
    (((hs.eventually H.near).and hr).mono fun _ h => (h.1.crossings h.2).2.1)
  have hb := H.endpoint (right_mem_Icc.mpr hlr) e.finish e.transverse.2 (-1) (leave X R) hv
    (((hs.eventually H.near).and hr).mono fun _ h => (h.1.crossings h.2).2.2.2)
  simp only [one_mul] at ha
  simp only [neg_one_mul,neg_sub] at hb
  exact ⟨ha,hb⟩

end
theorem straddles_excursion
    (e : Excursion μ t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    straddles μ (peakGraph X Y L R) (distanceA μ X Y L)
      (distanceB μ X Y R) (Y (R t) t) (Y (L t) t) t := by
  intro h hh
  obtain ⟨ha,hx,hb,hy⟩ := e.crossings hh
  have il : L t ≤ R t := e.left.le.trans e.right.le
  have ia : entry X L h t ∈ Icc (L t) (R t) :=
    ⟨ha.1,ha.2.trans e.right.le⟩
  have ib : leave X R h t ∈ Icc (L t) (R t) :=
    ⟨e.left.le.trans hb.1,hb.2⟩
  have iz : (0 : ℝ) ∈ Icc (L t) (R t) := ⟨e.left.le,e.right.le⟩
  have hl : L t ∈ Icc (L t) (R t) := left_mem_Icc.mpr il
  have hr : R t ∈ Icc (L t) (R t) := right_mem_Icc.mpr il
  have hm := e.ordinate_anti.antitoneOn
  have eq : (Real.sqrt (2*h))^2 / 2 = h := by
    rw [Real.sq_sqrt (mul_nonneg two_pos.le hh.1)]
    ring
  unfold above below distanceA distanceB
  rw [sub_add_cancel,sub_sub_cancel,← peak_ordinate e]
  exact ⟨⟨hm ia iz ha.2,hm hl ia ha.1⟩,(graph_at e ia).trans (by rw [hx,eq]),
    ⟨hm ib hr hb.2,hm iz ib hb.1⟩,(graph_at e ib).trans (by rw [hy,eq])⟩

theorem Moving.family (H : Moving μ X Y L R t) :
    TimeFamily μ X Y L R t :=
  ⟨H.near,H.left,H.right,fun s hs =>
    ⟨H.xC s (Ioo_subset_Icc_self hs),H.yC s (Ioo_subset_Icc_self hs)⟩⟩


/-- Every strictly interior level has two local inverse charts with
positive amplitudes and a common normalized peak. -/
theorem Moving.levels (H : Moving μ X Y L R t) (hd : d ∈ Ioo 0 t) :
    Levels d t (peakGraph X Y L R) (distanceA μ X Y L) (distanceB μ X Y R)
      (phi μ) (k μ) (k₁ μ) (k₂ μ) := by
  have f := H.family
  have e := H.near.self_of_nhds
  have sn : ∀ᶠ v in 𝓝 t, ∃ l r, straddles μ (peakGraph X Y L R)
      (distanceA μ X Y L) (distanceB μ X Y R) l r v :=
    H.near.mono fun _ he => ⟨_,_,straddles_excursion he⟩
  exact levels_of_graph f.graph f.peak f.atPeak (straddles_excursion e) sn
      (fun _ hy _ he => f.chart hy he) (fun _ hx => H.continuous hx) hd

theorem Moving.branches (H : Moving μ X Y L R t) (hd : d ∈ Ioo 0 t)
    (ha : 0 < distanceA μ X Y L 0 t) (hb : 0 < distanceB μ X Y R 0 t) :
    Branch 0 d t (distanceA μ X Y L) (k μ) ∧ Branch 0 d t (distanceB μ X Y R) (-k μ) := by
  have sub : Icc 0 d ⊆ Icc 0 t := Icc_subset_Icc le_rfl hd.2.le
  exact branches_of_levels (fun _ h => H.levels h) (fun _ h => phi_smooth μ h.1)
    hd ha hb (H.patches.1.mono sub) (H.patches.2.mono sub)

end Rotor.OddOrbit
end
