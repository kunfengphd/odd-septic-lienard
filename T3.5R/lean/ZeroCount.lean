import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Finset.Card

/-!
Zero counting for a real function of positive intensity. The hypotheses
concerning the curvature function itself are mathematical inputs, separated
from the compactness and repeated Rolle arguments below.
-/
open Set Filter
open scoped Topology

namespace Septic.ZeroCount

/-- An analytic function on the positive axis, nonzero at both ends, has
only finitely many positive zeros. The one-sided bounds can depend on it. -/
theorem finite_positive_zeros {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (hleft : ∀ x, 0 < x → x ≤ a → f x ≠ 0)
    (hright : ∀ x, b ≤ x → 0 < x → f x ≠ 0) :
    {x : ℝ | 0 < x ∧ f x = 0}.Finite := by
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
  have hne : ∀ᶠ x in codiscreteWithin (Ioi (0 : ℝ)), f x ≠ 0 := by
    rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioi with h|h
    · exact False.elim (hleft a ha le_rfl (h ha))
    · exact h
  have hset : {x : ℝ | f x ≠ 0} ∈ codiscreteWithin (Icc a b) :=
    hne.filter_mono (codiscreteWithin_mono hsub)
  refine (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hset).subset ?_
  rintro x ⟨hx, hz⟩
  exact ⟨⟨le_of_not_ge (fun h => hleft x hx h hz),
          le_of_not_ge (fun h => hright x h hx hz)⟩, fun h => h hz⟩

/-- A local certificate: consecutive derivatives are continuous, and the
derivative of order n does not vanish anywhere on the interval. -/
def Patch : ℕ → (ℝ → ℝ) → Set ℝ → Prop
  | 0, f, I => ∀ x ∈ I, f x ≠ 0
  | n+1, f, I => ContinuousOn f I ∧ Patch n (deriv f) I

/-- A Rolle step uses a finite set of selected intermediate points.
No assumption on finiteness of all derivative zeros is necessary. -/
theorem patch_bound {n : ℕ} {I : Set ℝ} (hi : I.OrdConnected)
    {f : ℝ → ℝ} (hp : Patch n f I)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ I ∧ f x = 0) : s.card ≤ n := by
  classical
  induction n generalizing f s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      exact hp x (hs x hx).1 (hs x hx).2)
    simp [he]
  | succ n ih =>
    obtain ⟨hc, hd⟩ := hp
    let pairs := (s ×ˢ s).filter fun q => q.1 < q.2
    have hpair : ∀ q ∈ pairs, ∃ z : ℝ, z ∈ Ioo q.1 q.2 ∧ z ∈ I ∧ deriv f z = 0 := by
      intro q hq
      obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp hmem
      obtain ⟨hiu,hfu⟩ := hs _ hu
      obtain ⟨hiv,hfv⟩ := hs _ hv
      have hI : Icc q.1 q.2 ⊆ I := hi.out hiu hiv
      obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero hlt (hc.mono hI) (hfu.trans hfv.symm)
      exact ⟨z,hz,hI ⟨hz.1.le,hz.2.le⟩,hz'⟩
    let roots : Finset ℝ := pairs.attach.image fun q => (hpair q.1 q.2).choose
    have hroots : ∀ z ∈ roots, z ∈ I ∧ deriv f z = 0 := by
      intro z hz
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
      exact (hpair q.1 q.2).choose_spec.2
    have hcard : s.card ≤ (roots \ s).card + 1 := by
      refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ => ?_
      have he : (x,y) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩
      refine ⟨(hpair (x,y) he).choose, ?_, (hpair (x,y) he).choose_spec.1⟩
      exact Finset.mem_image.mpr ⟨⟨(x,y),he⟩, Finset.mem_attach _ _, rfl⟩
    exact hcard.trans (Nat.add_le_add_right
      ((Finset.card_le_card Finset.sdiff_subset).trans (ih hd roots hroots)) 1)

/-- A compact interval on which the reference function has no zeros
retains that property for all sufficiently small positive parameters. -/
theorem stable_nonzero {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hc : IsCompact I)
    (h : ∀ x ∈ I, ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (0,x) ∧ F 0 x ≠ 0) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ x ∈ I, F p x ≠ 0 := by
  let V := {z : ℝ × ℝ | F z.1 z.2 ≠ 0}
  have ht : ({0} : Set ℝ) ×ˢ I ⊆ interior V := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have hp' : p = 0 := hp
    subst p
    exact mem_interior_iff_mem_nhds.mpr ((h x hx).1.eventually_ne (h x hx).2)
  obtain ⟨u,v,hu,_,h0,hi,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior ht
  have hmem : u ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds
    (hu.mem_nhds (h0 (mem_singleton 0)))
  filter_upwards [hmem] with p hp
  exact fun x hx => interior_subset (hsub (show (p,x) ∈ u ×ˢ v from ⟨hp,hi hx⟩))

/-- On a compact middle interval the highest derivative need only be
nonzero for the reference member. Lower derivatives are continuous on
the interval for all sufficiently small positive parameters. -/
def Stable : ℕ → (ℝ → ℝ → ℝ) → Set ℝ → Prop
  | 0, F, I => ∀ x ∈ I, ContinuousAt (fun z : ℝ × ℝ => F z.1 z.2) (0,x) ∧ F 0 x ≠ 0
  | n+1, F, I => (∀ᶠ p in 𝓝[>] (0 : ℝ), ContinuousOn (F p) I) ∧
      Stable n (fun p => deriv (F p)) I

theorem stable_patch {F : ℝ → ℝ → ℝ} {I : Set ℝ} {n : ℕ}
    (hc : IsCompact I) (h : Stable n F I) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), Patch n (F p) I := by
  induction n generalizing F with
  | zero => exact stable_nonzero hc h
  | succ n ih =>
    obtain ⟨hcont,hder⟩ := h
    filter_upwards [hcont,ih hder] with p hu hv
    exact ⟨hu,hv⟩

abbrev Block := Set ℝ × ℕ

def budget : List Block → ℕ
  | [] => 0
  | b :: bs => b.2 + budget bs

/-- The intervals can overlap. A root is charged only to the first
interval that contains it. -/
theorem covered_bound (bs : List Block) {f : ℝ → ℝ}
    (hb : ∀ b ∈ bs, b.1.OrdConnected ∧ Patch b.2 f b.1)
    (s : Finset ℝ) (hz : ∀ x ∈ s, f x = 0)
    (hcover : ∀ x ∈ s, ∃ b ∈ bs, x ∈ b.1) : s.card ≤ budget bs := by
  classical
  induction bs generalizing s with
  | nil =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro x hx
      obtain ⟨b,hb',_⟩ := hcover x hx
      exact List.not_mem_nil hb')
    simp [he]
  | cons b bs ih =>
    obtain ⟨hi,hp⟩ := hb b List.mem_cons_self
    rw [← Finset.card_filter_add_card_filter_not (s := s) (fun x => x ∈ b.1)]
    apply Nat.add_le_add
    · apply patch_bound hi hp
      intro x hx
      obtain ⟨hs,hm⟩ := Finset.mem_filter.mp hx
      exact ⟨hm,hz x hs⟩
    · refine ih (fun d hd => hb d (List.mem_cons_of_mem _ hd)) _
        (fun x hx => hz x (Finset.mem_filter.mp hx).1) ?_
      intro x hx
      obtain ⟨hs,hm⟩ := Finset.mem_filter.mp hx
      obtain ⟨d,hd,hxd⟩ := hcover x hs
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact False.elim (hm hxd)
      · exact ⟨d,hd',hxd⟩

/-- Uniform bound for a perturbation of the reference member. Each compact
middle block contributes its derivative order. The decreasing tail
contributes one additional root. This counts distinct roots. -/
theorem small_parameter_bound {F : ℝ → ℝ → ℝ} {a R : ℝ} {U : Set ℝ}
    (bs : List Block)
    (hm : ∀ b ∈ bs, b.1.OrdConnected ∧ IsCompact b.1 ∧ Stable b.2 F b.1)
    (hu : IsCompact U) (hv : Stable 0 F U)
    (hcover : ∀ x ∈ Icc a R, x ∈ U ∨ ∃ b ∈ bs, x ∈ b.1)
    (hw : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ x, 0 < x → x ≤ a → F p x ≠ 0)
    (ht : ∀ᶠ p in 𝓝[>] (0 : ℝ), ContinuousOn (F p) (Ici R) ∧
      ∀ x ∈ Ici R, deriv (F p) x < 0) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ s : Finset ℝ, (∀ x ∈ s, 0 < x ∧ F p x = 0) →
      s.card ≤ 1 + budget bs := by
  have hall : ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ b ∈ bs, b.1.OrdConnected ∧ Patch b.2 (F p) b.1 := by
    apply (eventually_all_finite bs.finite_toSet).mpr
    intro b hb
    obtain ⟨hi,hc,hst⟩ := hm b hb
    filter_upwards [stable_patch hc hst] with p hp
    exact ⟨hi,hp⟩
  filter_upwards [hw,ht,stable_patch hu hv,hall] with p hleft hright hmid hbs
  intro s hs
  let tail : Block := (Ici R,1)
  refine covered_bound (tail :: bs) (f := F p) ?_ s (fun x hx => (hs x hx).2) ?_
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hb'
    · exact ⟨ordConnected_Ici,hright.1,fun x hx => (hright.2 x hx).ne⟩
    · exact hbs b hb'
  · intro x hx
    obtain ⟨hx0,hz⟩ := hs x hx
    have hax : a ≤ x := le_of_not_ge (fun h => hleft x hx0 h hz)
    rcases le_total R x with hxR|hxR
    · exact ⟨tail,List.mem_cons_self,hxR⟩
    · rcases hcover x ⟨hax,hxR⟩ with hu'|⟨b,hb,hxb⟩
      · exact False.elim (hmid x hu' hz)
      · exact ⟨b,List.mem_cons_of_mem _ hb,hxb⟩

/-- A strict slope on the entire tail prevents tangencies as well as
additional intersections. A negative limiting value need not be uniform. -/
theorem unique_simple_tail {f : ℝ → ℝ} {R L : ℝ}
    (hc : ContinuousOn f (Ici R)) (hd : ∀ x ∈ Ici R, deriv f x < 0)
    (hR : 0 < f R) (hl : Tendsto f atTop (𝓝 L)) (hL : L < 0) :
    ∃! x : ℝ, R < x ∧ f x = 0 ∧ deriv f x < 0 := by
  obtain ⟨b,hb,hneg⟩ := ((eventually_ge_atTop R).and
    (hl.eventually (gt_mem_nhds hL))).exists
  have hmono : StrictAntiOn f (Ici R) :=
    strictAntiOn_of_deriv_neg (convex_Ici R) hc (fun x hx => hd x (interior_subset hx))
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hb (hc.mono Icc_subset_Ici_self)
    (show (0 : ℝ) ∈ Icc (f b) (f R) from ⟨le_of_lt hneg,hR.le⟩)
  have hx' : R < x := lt_of_le_of_ne hx.1 (fun e => hR.ne (e ▸ hz.symm))
  refine ⟨x,⟨hx',hz,hd x hx.1⟩,?_⟩
  rintro y ⟨hy,hfy,_⟩
  exact hmono.injOn hy.le hx.1 (hfy.trans hz.symm)

/-- A collection of local bounds need not be indexed by finitely many
parameter values. Compactness of the normalized shapes suffices. -/
theorem compact_shape_bound {X : Type*} [TopologicalSpace X] {S : Set X}
    (hs : IsCompact S) {F : X → ℝ → ℝ}
    (h : ∀ x ∈ S, ∃ n : ℕ, ∀ᶠ y in 𝓝[S] x, ∀ s : Finset ℝ,
        (∀ t ∈ s, 0 < t ∧ F y t = 0) → s.card ≤ n) :
    ∃ n : ℕ, ∀ y ∈ S, ∀ s : Finset ℝ,
        (∀ t ∈ s, 0 < t ∧ F y t = 0) → s.card ≤ n := by
  refine hs.induction_on (p := fun U => ∃ n : ℕ, ∀ y ∈ U, ∀ s : Finset ℝ,
    (∀ t ∈ s, 0 < t ∧ F y t = 0) → s.card ≤ n) ?_ ?_ ?_ ?_
  · exact ⟨0,fun _ h' => False.elim h'⟩
  · rintro U V hsub ⟨n,hn⟩
    exact ⟨n,fun y hy => hn y (hsub hy)⟩
  · rintro U V ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨max m n,?_⟩
    intro y hy s hz
    rcases hy with hu | hv
    · exact (hm y hu s hz).trans (le_max_left _ _)
    · exact (hn y hv s hz).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨n,hn⟩ := h x hx
    exact ⟨_,hn,n,fun _ hy => hy⟩

#print axioms finite_positive_zeros
#print axioms patch_bound
#print axioms stable_nonzero
#print axioms stable_patch
#print axioms covered_bound
#print axioms small_parameter_bound
#print axioms unique_simple_tail
#print axioms compact_shape_bound

end Septic.ZeroCount
