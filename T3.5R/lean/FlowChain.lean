module
public import PicardTime
public import AxisExit

@[expose] public section
/-!
# Smooth continuation along a finite segment

The local Picard chart can depend on the base point. Uniqueness gives a
canonical state at every realized time, and compactness gives a common
step size for finitely many compositions along any fixed trajectory.
-/
open Set Filter
open scoped Topology
namespace Septic.Time
open Septic.Physical
noncomputable section

variable {ε a b c s t d r : ℝ} {z : Point} {f g : ℝ → Point} {Φ : Params → Point}

def Along (ε a b c : ℝ) (f : ℝ → Point) (s : ℝ) :=
  HasDerivAt f (field ε a b c (f s)) s

def Segment (ε a b c s : ℝ) (z : Point) (f : ℝ → Point) :=
  f 0 = z ∧ ∀ j ∈ uIcc 0 s, Along ε a b c f j

def available (ε a b c : ℝ) (p : Params) := ∃ f, Segment ε a b c p.1 p.2 f

def state (ε a b c : ℝ) (p : Params) :=
  (Classical.epsilon (Segment ε a b c p.1 p.2)) p.1

theorem Segment.unique (h : Segment ε a b c s z f) (k : Segment ε a b c s z g) :
    f s = g s := by
  let I := uIcc 0 s
  have fc : ContinuousOn f I := fun q hq => (h.2 q hq).continuousAt.continuousWithinAt
  have gc : ContinuousOn g I := fun q hq => (k.2 q hq).continuousAt.continuousWithinAt
  have hc : IsCompact (f '' I ∪ g '' I) :=
    (isCompact_uIcc.image_of_continuousOn fc).union (isCompact_uIcc.image_of_continuousOn gc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (field_C1 ε a b c).locallyLipschitz.locallyLipschitzOn
  have h0 : f 0 = g 0 := h.1.trans k.1.symm
  have hf := h.2
  have hg := k.2
  unfold I at fc gc hK
  rcases le_total 0 s with hp | hp
  · rw [uIcc_of_le hp] at fc gc hK hf hg
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => field ε a b c)
      (s := fun _ => f '' Icc 0 s ∪ g '' Icc 0 s) (fun _ _ => hK)
      fc (fun j hj => (hf j (Ico_subset_Icc_self hj)).hasDerivWithinAt)
      (fun j hj => Or.inl (mem_image_of_mem f (Ico_subset_Icc_self hj)))
      gc (fun j hj => (hg j (Ico_subset_Icc_self hj)).hasDerivWithinAt)
      (fun j hj => Or.inr (mem_image_of_mem g (Ico_subset_Icc_self hj))) h0
      (right_mem_Icc.mpr hp)
  · rw [uIcc_of_ge hp] at fc gc hK hf hg
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => field ε a b c)
      (s := fun _ => f '' Icc s 0 ∪ g '' Icc s 0) (fun _ _ => hK)
      fc (fun j hj => (hf j (Ioc_subset_Icc_self hj)).hasDerivWithinAt)
      (fun j hj => Or.inl (mem_image_of_mem f (Ioc_subset_Icc_self hj)))
      gc (fun j hj => (hg j (Ioc_subset_Icc_self hj)).hasDerivWithinAt)
      (fun j hj => Or.inr (mem_image_of_mem g (Ioc_subset_Icc_self hj))) h0
      (left_mem_Icc.mpr hp)

theorem Segment.eval (h : Segment ε a b c s z f) : state ε a b c (s,z) = f s :=
  Segment.unique (Classical.epsilon_spec (p := Segment ε a b c s z) ⟨f,h⟩) h

theorem Segment.restrict (h : Segment ε a b c s z f) (ht : t ∈ uIcc 0 s) :
    Segment ε a b c t z f := ⟨h.1,fun j hj => h.2 j (uIcc_subset_uIcc left_mem_uIcc ht hj)⟩

def splice (f g : ℝ → Point) (r : ℝ) (p : ℝ) : Point :=
  (Axis.join (fun q => (f q).1) (fun q => (g q).1) r p,
   Axis.join (fun q => (f q).2) (fun q => (g q).2) r p)

theorem splice_eq (h : f r = g r) (hl : s ≤ r) (hu : r ≤ t)
    (hf : ∀ j ∈ Icc s r, Along ε a b c f j)
    (hg : ∀ j ∈ Icc r t, Along ε a b c g j) :
    (splice f g r s = f s ∧ splice f g r t = g t) ∧
      ∀ j ∈ Icc s t, Along ε a b c (splice f g r) j := by
  refine ⟨⟨by simp [splice,Axis.join,hl],?_⟩,?_⟩
  · rcases hu.eq_or_lt with eq | lt
    · subst t;simp [splice,Axis.join,h]
    · simp [splice,Axis.join,lt.not_ge]
  · exact fun j hj => (Axis.joined (congrArg Prod.fst h) (congrArg Prod.snd h)
      (fun k hk => solvesAt_of_vector (hf k hk)) (fun k hk => solvesAt_of_vector (hg k hk))
      hl hu j hj).vector

theorem Segment.extend (h : Segment ε a b c s z f) (hg : g s = f s)
    (hp : (0 ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ 0))
    (he : ∀ j ∈ uIcc s t, Along ε a b c g j) :
    available ε a b c (t,z) ∧ state ε a b c (t,z) = g t := by
  have hf := h.2
  rcases hp with ⟨hs,ht⟩ | ⟨ht,hs⟩
  · rw [uIcc_of_le hs] at hf
    rw [uIcc_of_le ht] at he
    obtain ⟨⟨hl,hr⟩,hsol⟩ := splice_eq hg.symm hs ht hf he
    have hn : Segment ε a b c t z (splice f g s) :=
      ⟨hl.trans h.1,by rw [uIcc_of_le (hs.trans ht)];exact hsol⟩
    exact ⟨⟨_,hn⟩,hn.eval.trans hr⟩
  · rw [uIcc_of_ge hs] at hf
    rw [uIcc_of_ge ht] at he
    obtain ⟨⟨hl,hr⟩,hsol⟩ := splice_eq hg ht hs he hf
    have hn : Segment ε a b c t z (splice g f s) :=
      ⟨hr.trans h.1,by rw [uIcc_of_ge (ht.trans hs)];exact hsol⟩
    exact ⟨⟨_,hn⟩,hn.eval.trans hl⟩

def Box (ε a b c d : ℝ) (z : Point) (Φ : Params → Point) :=
  ∀ᶠ w in 𝓝 z, ∀ j ∈ Ioo (-d) d, Φ (0,w) = w ∧ ContDiffAt ℝ 4 Φ (j,w) ∧
    Along ε a b c (fun p => Φ (p,w)) j

theorem uniform_box (ε a b c : ℝ) {K : Set Point} (hk : IsCompact K) :
    ∃ d > 0, ∀ w ∈ K, ∃ Φ, Box ε a b c d w Φ := by
  have ev : ∀ᶠ d in 𝓝 (0:ℝ), ∀ w ∈ K, ∃ Φ, Box ε a b c d w Φ := by
    apply hk.eventually_forall_of_forall_eventually
    intro w _
    obtain ⟨Φ,hΦ,h⟩ := local_flow ε a b c w (n := 4) (by norm_num)
    have H := h.and (hΦ.eventually (by simp))
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp H
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hU
    have hw := eventually_eventually_nhds.mpr (eventually_mem_set.mpr hV)
    filter_upwards [continuousAt_fst.eventually (eventually_lt_nhds hδ),
      continuousAt_snd.eventually hw] with p hp hq
    refine ⟨Φ,?_⟩
    filter_upwards [hq] with q hq'
    intro j hj
    have hj' : j ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_lt_neg hp).trans hj.1,hj.2.trans hp⟩
    have hv := hUV (show (j,q) ∈ U ×ˢ V from ⟨hδ' hj',hq'⟩)
    exact ⟨hv.1.1,hv.2,hv.1.2⟩
  have hn : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  exact (hn.and (ev.filter_mono nhdsWithin_le_nhds)).exists

def Ready (ε a b c s : ℝ) (z : Point) :=
  ContDiffAt ℝ 4 (fun w => state ε a b c (s,w)) z ∧
    ∀ᶠ w in 𝓝 z, available ε a b c (s,w)

def Good (ε a b c s : ℝ) (z : Point) :=
  ContDiffAt ℝ 4 (state ε a b c) (s,z) ∧
    ∀ᶠ p in 𝓝 ((s,z) : Params), available ε a b c p ∧
      Along ε a b c (fun q => state ε a b c (q,p.2)) p.1

theorem zero_segment (ε a b c : ℝ) (z : Point) : available ε a b c (0,z) := by
  obtain ⟨g,hg,δ,hδ,h⟩ :=
    ((field_C1 ε a b c).contDiffAt (x := z)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨g,hg,?_⟩
  change ∀ j ∈ uIcc (0:ℝ) 0, Along ε a b c g j
  rw [uIcc_self]
  rintro _ rfl'
  rw [mem_singleton_iff.mp rfl']
  exact h 0 ⟨by linarith,by linarith⟩

theorem state_zero (ε a b c : ℝ) (z : Point) : state ε a b c (0,z) = z := by
  obtain ⟨g,hg⟩ := zero_segment ε a b c z
  exact hg.eval.trans hg.1

theorem ready_zero (ε a b c : ℝ) (z : Point) : Ready ε a b c 0 z := by
  refine ⟨?_,Eventually.of_forall (zero_segment ε a b c)⟩
  simp only [state_zero]
  exact contDiffAt_id

theorem Good.ready (h : Good ε a b c s z) : Ready ε a b c s z := by
  have ht : ContDiffAt ℝ 4 (fun w => (s,w)) z := by fun_prop
  exact ⟨ContDiffAt.comp (g := state ε a b c) _ h.1 ht,
    ht.continuousAt.tendsto.eventually (h.2.mono fun _ hp => hp.1)⟩

theorem shifted (h : Along ε a b c f (s-t)) : Along ε a b c (fun j => f (j-t)) s := by
  have hd : HasDerivAt (fun j => j-t) 1 s := (hasDerivAt_id' s).sub_const t
  have he := HasDerivAt.scomp_of_eq s h hd rfl
  rw [one_smul] at he
  exact he

theorem Ready.advance (h : Ready ε a b c s z) (hd : 0 < d)
    (H : Box ε a b c d (state ε a b c (s,z)) Φ)
    (ht : |t-s| < d) (hs : s = 0 ∨ 0 ≤ s ∧ s < t ∨ t < s ∧ s ≤ 0) :
    Good ε a b c t z := by
  let R := fun w => state ε a b c (s,w)
  let P := fun p : Params => (p.1-s,R p.2)
  have hR : ContDiffAt ℝ 4 R z := h.1
  have hp : ContDiffAt ℝ 4 P (t,z) :=
    (contDiffAt_fst.sub contDiffAt_const).prodMk
      (ContDiffAt.comp (g := R) (f := Prod.snd) (t,z) hR contDiffAt_snd)
  have hi : t-s ∈ Ioo (-d) d := abs_lt.mp ht
  have he : ∀ᶠ p in 𝓝 ((t,z) : Params), (0 ≤ s ∧ s ≤ p.1) ∨ (p.1 ≤ s ∧ s ≤ 0) := by
    rcases hs with rfl | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Eventually.of_forall fun _ => (le_total _ _).imp (fun a => ⟨le_rfl,a⟩) (fun a => ⟨a,le_rfl⟩)
    · have hlt : ∀ᶠ p in 𝓝 ((t,z) : Params), s < p.1 :=
        continuousAt_fst.eventually (eventually_gt_nhds hb)
      exact hlt.mono fun _ hj => Or.inl ⟨ha,hj.le⟩
    · have hlt : ∀ᶠ p in 𝓝 ((t,z) : Params), p.1 < s :=
        continuousAt_fst.eventually (eventually_lt_nhds ha)
      exact hlt.mono fun _ hj => Or.inr ⟨hj.le,hb⟩
  have hj : ∀ᶠ p in 𝓝 ((t,z) : Params), p.1-s ∈ Ioo (-d) d :=
    (continuousAt_fst.sub continuousAt_const).eventually (isOpen_Ioo.eventually_mem hi)
  have hn : ∀ᶠ p in 𝓝 ((t,z) : Params), available ε a b c p ∧
      state ε a b c p = Φ (P p) ∧ Along ε a b c (fun j => Φ (j-s,R p.2)) p.1 := by
    filter_upwards [he,hj,continuousAt_snd.eventually h.2,
      continuousAt_snd.eventually (hR.continuousAt.eventually H)] with p hor hi' hw hv
    obtain ⟨g,hg⟩ := hw
    have h0 : Φ (s-s,R p.2) = g s := by
      rw [sub_self,(hv _ hi').1]
      exact hg.eval
    have sub : ∀ j ∈ uIcc s p.1, j-s ∈ Ioo (-d) d := by
      intro j hj'
      rcases le_total s p.1 with hle | hle
      · rw [uIcc_of_le hle] at hj'
        exact ⟨by linarith [hj'.1],by linarith [hj'.2,hi'.2]⟩
      · rw [uIcc_of_ge hle] at hj'
        exact ⟨by linarith [hj'.1,hi'.1],by linarith [hj'.2]⟩
    have ext := hg.extend (g := fun j => Φ (j-s,R p.2)) h0 hor
      (fun j hj' => shifted (f := fun q => Φ (q,R p.2)) (hv _ (sub j hj')).2.2)
    exact ⟨ext.1,ext.2,shifted (f := fun q => Φ (q,R p.2)) (hv _ hi').2.2⟩
  have eq : state ε a b c =ᶠ[𝓝 ((t,z) : Params)] Φ ∘ P := hn.mono fun _ hw => hw.2.1
  refine ⟨(ContDiffAt.comp (g := Φ) (f := P) (t,z) (H.self_of_nhds _ hi).2.1 hp).congr_of_eventuallyEq eq,?_⟩
  filter_upwards [hn,eventually_eventually_nhds.mpr eq] with p hw hq
  refine ⟨hw.1,?_⟩
  change HasDerivAt (fun q => state ε a b c (q,p.2)) (field ε a b c (state ε a b c p)) p.1
  rw [hw.2.1]
  have hder : HasDerivAt (fun q => Φ (q-s,R p.2)) (field ε a b c (Φ (P p))) p.1 := hw.2.2
  have hmatch : (fun q => state ε a b c (q,p.2)) =ᶠ[𝓝 p.1] (fun q => Φ (q-s,R p.2)) :=
    (show ContinuousAt (fun q => (q,p.2)) p.1 by fun_prop).tendsto.eventually hq
  exact hder.congr_of_eventuallyEq hmatch

theorem Segment.smooth (h : Segment ε a b c s z f) :
    ContDiffAt ℝ 4 (state ε a b c) (s,z) ∧
    ∀ᶠ p in 𝓝 ((s,z) : Params), available ε a b c p ∧
      Along ε a b c (fun q => state ε a b c (q,p.2)) p.1 := by
  have hc : ContinuousOn f (uIcc 0 s) := fun j hj => (h.2 j hj).continuousAt.continuousWithinAt
  obtain ⟨d,hd,H⟩ := uniform_box ε a b c (isCompact_uIcc.image_of_continuousOn hc)
  have B (j) (hj : j ∈ uIcc 0 s) : ∃ Φ, Box ε a b c d (state ε a b c (j,z)) Φ := by
    rw [(h.restrict hj).eval]
    exact H _ (mem_image_of_mem f hj)
  obtain ⟨Φ,hΦ⟩ := B _ left_mem_uIcc
  have small (t : ℝ) (ht : |t| ≤ d/2) : Good ε a b c t z :=
    (ready_zero ε a b c z).advance hd hΦ (by rw [sub_zero];linarith) (Or.inl rfl)
  have iter (n : ℕ) : ∀ t ∈ uIcc 0 s, |t| ≤ n*(d/2) → Good ε a b c t z := by
    induction n with
    | zero =>
      intro t _ ht
      rw [Nat.cast_zero,zero_mul] at ht
      exact small _ (by linarith)
    | succ n ih =>
      intro t ht hn
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      by_cases hp : |t| ≤ d/2
      · exact small _ hp
      rw [not_le] at hp
      rcases le_total 0 t with h₁ | h₁
      · rw [abs_of_nonneg h₁] at hn hp
        have hj : t - d/2 ∈ uIcc 0 s := by
          apply uIcc_subset_uIcc left_mem_uIcc ht
          rw [uIcc_of_le h₁]
          exact ⟨by linarith,by linarith⟩
        obtain ⟨Ψ,hΨ⟩ := B _ hj
        exact (ih _ hj (by rw [abs_of_pos (by linarith : 0 < t - d/2)];linarith)).ready.advance
          hd hΨ (abs_lt.mpr ⟨by linarith,by linarith⟩) (Or.inr (Or.inl ⟨by linarith,by linarith⟩))
      · rw [abs_of_nonpos h₁] at hn hp
        have hj : t + d/2 ∈ uIcc 0 s := by
          apply uIcc_subset_uIcc left_mem_uIcc ht
          rw [uIcc_of_ge h₁]
          exact ⟨by linarith,by linarith⟩
        obtain ⟨Ψ,hΨ⟩ := B _ hj
        exact (ih _ hj (by rw [abs_of_neg (by linarith : t + d/2 < 0)];linarith)).ready.advance
          hd hΨ (abs_lt.mpr ⟨by linarith,by linarith⟩) (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
  obtain ⟨n,hn⟩ := exists_nat_gt (|s| / (d/2))
  exact iter n s right_mem_uIcc ((div_lt_iff₀ (half_pos hd)).mp hn).le

end
end Septic.Time
end
