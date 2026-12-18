import OddRootsCases

/-! Appendix D1. Classification for nonnegative constant term. The
mean-value point to the left of the first positive root also works when
the endpoint zero is degenerate. -/
open Set Filter Rotor.AnalyticFlow Rotor.OddJet T35.Shape
noncomputable section
namespace Rotor.OddRoots

structure PositiveProfile (f g q r : ℝ → ℝ) : Prop where
  jet : Jet f g q r
  ct : Continuous f
  zero : 0 ≤ f 0
  mono : StrictMonoOn q (Ioi 0)
  far : ∀ x, ∃ z > x, 0 < f z

/-- If a single root crosses, the constant term must vanish.
Otherwise the single root is a strict quadratic minimum. -/
structure Single (f g q : ℝ → ℝ) (u : ℝ) : Prop where
  pos : 0 < u
  hit : f u = 0
  after : ∀ x > u, 0 < f x
  kind :
    ((∀ x ∈ Ioo 0 u, f x < 0) ∧ f 0 = 0 ∧ 0 < g u) ∨
    ((∀ x ∈ Ioo 0 u, 0 < f x) ∧ g u = 0 ∧ 0 < q u)

/-- The pair has simple roots. The final inequality controls k' on the
entire upper interval, including arbitrarily close to the second root. -/
structure Pair (f g : ℝ → ℝ) (u v : ℝ) : Prop where
  pos : 0 < u
  order : u < v
  hit : f u = 0
  hit' : f v = 0
  before : ∀ x ∈ Ioo 0 u, 0 < f x
  between : ∀ x ∈ Ioo u v, f x < 0
  after : ∀ x > v, 0 < f x
  slope : g u < 0
  slope' : 0 < g v
  tail : ∀ x > v, 0 < G₁ f g x

def PositiveCases (f g q : ℝ → ℝ) : Prop :=
  (∀ x > 0, 0 < f x) ∨ (∃ u, Single f g q u) ∨ (∃ u v, Pair f g u v)

variable {f g q r : ℝ → ℝ} {u v p s x : ℝ}

namespace PositiveProfile
variable (D : PositiveProfile f g q r)
include D

theorem first_slope (hu : 0 < u) (hf : f u ≤ 0) :
    ∃ p ∈ Ioo 0 u, g p ≤ 0 := by
  obtain ⟨p,hp,he⟩ := exists_hasDerivAt_eq_slope f g hu D.ct.continuousOn
    (fun y hy => D.jet.dP y hy.1)
  exact ⟨p,hp,he.trans_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hf.trans D.zero)) (sub_nonneg.mpr hu.le))⟩

theorem rise (hp : 0 < p) (hps : p < s) (h : g p ≤ g s) : 0 < q s := by
  by_contra! he
  exact h.not_gt (down D.jet.dp hp hps (fun y hy =>
    (D.mono (hp.trans hy.1) (hp.trans hps) hy.2).trans_le he))

theorem middle (hp : 0 < p) (hpx : p < x) (hxs : x < s) (hgp : g p ≤ 0)
    (hgs : g s = 0) : g x < 0 := by
  rcases le_total (q x) 0 with h|h
  · exact (down D.jet.dp hp hpx (fun y hy =>
      (D.mono (hp.trans hy.1) (hp.trans hpx) hy.2).trans_le h)).trans_le hgp
  · exact (up D.jet.dp (hp.trans hpx) hxs (fun y hy => h.trans_lt
      (D.mono (hp.trans hpx) ((hp.trans hpx).trans hy.1) hy.1))).trans_eq hgs

theorem pair (hu : 0 < u) (huv : u < v) (hfu : f u = 0) (hfv : f v = 0) :
    Pair f g u v := by
  obtain ⟨p,hp,hgp⟩ := D.first_slope hu hfu.le
  obtain ⟨s,hs,hgs⟩ := roll D.jet.dP hu huv hfu hfv
  have hqs := D.rise hp.1 (hp.2.trans hs.1) (hgp.trans_eq hgs.symm)
  have inc : ∀ y > s, 0 < g y := fun y hy => hgs.symm.trans_lt
    (up D.jet.dp (hu.trans hs.1) hy (fun x hx =>
      hqs.trans_le (D.jet.q_mono (hu.trans hs.1) hx.1)))
  have hgu := D.middle hp.1 hp.2 hs.1 hgp hgs
  have hgv := inc v hs.2
  refine ⟨hu,huv,hfu,hfv,?_,?_,?_,hgu,hgv,
    fun _ hx => D.jet.tail hu huv hgu hgv.le hfv hx⟩
  · intro x hx
    by_contra! he
    obtain ⟨w,hw,hgw⟩ := D.first_slope hx.1 he
    have H := down D.jet.dP hx.1 hx.2 (fun y hy =>
      D.middle hw.1 (hw.2.trans hy.1) (hy.2.trans hs.1) hgw hgs)
    exact he.not_gt (hfu.symm.trans_lt H)
  · intro x hx
    rcases le_total x s with h|h
    · exact (down D.jet.dP hu hx.1 (fun y hy =>
        D.middle hp.1 (hp.2.trans hy.1) (hy.2.trans_le h) hgp hgs)).trans_eq hfu
    · exact (up D.jet.dP (hu.trans hx.1) hx.2 (fun y hy => inc y (h.trans_lt hy.1))).trans_eq hfv
  · intro x hx
    exact hfv.symm.trans_lt (up D.jet.dP (hu.trans huv) hx (fun y hy => inc y (hs.2.trans hy.1)))

theorem after (nz : ∀ x > u, f x ≠ 0) : ∀ x > u, 0 < f x := by
  intro x hx
  by_contra! hf
  obtain ⟨z,hz,hf'⟩ := D.far x
  obtain ⟨y,hy,he⟩ := cross D.ct hz (hf.lt_of_ne (nz x hx)) hf'
  exact nz y (hx.trans hy.1) he

theorem single (hu : 0 < u) (hfu : f u = 0)
    (nz : ∀ y ∈ Ioo 0 u, f y ≠ 0) (right : ∀ y > u, 0 < f y) : Single f g q u := by
  refine ⟨hu,hfu,right,?_⟩
  rcases same_sign D.ct nz with h|h
  · obtain ⟨x,hx,hxu⟩ := exists_between hu
    have hfx := h x ⟨hx,hxu⟩
    have he : f 0 = 0 := by
      refine D.zero.eq_or_lt.elim Eq.symm (fun bad => ?_)
      obtain ⟨y,hy,he⟩ := cross D.ct.neg hx (neg_neg_of_pos bad) (neg_pos.mpr hfx)
      exact (nz y ⟨hy.1,hy.2.trans hxu⟩ (neg_eq_zero.mp he)).elim
    obtain ⟨p,hp,hgp⟩ := D.first_slope hx hfx.le
    obtain ⟨s,hs,hs'⟩ := increment D.jet.dP hx hxu
    have hgs : 0 < g s := by
      by_contra! bad
      linarith only [hs',hfu,hfx,mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hxu).le bad]
    have hqs := D.rise hp.1 (hp.2.trans hs.1) (hgp.trans hgs.le)
    exact Or.inl ⟨h,he,hgs.trans (up D.jet.dp (hx.trans hs.1) hs.2
      (fun y hy => hqs.trans_le (D.jet.q_mono (hx.trans hs.1) hy.1)))⟩
  · have he : IsLocalMin f u := by
      filter_upwards [Ioo_mem_nhds hu (lt_add_one u)] with x hx
      rcases lt_trichotomy x u with h'|h'|h'
      · exact hfu.trans_le (h x ⟨hx.1,h'⟩).le
      · exact le_of_eq (congrArg f h'.symm)
      · exact hfu.trans_le (right x h').le
    have hgu := (D.jet.dP u hu).deriv.symm.trans he.deriv_eq_zero
    obtain ⟨p,hp,hgp⟩ := D.first_slope hu hfu.le
    exact Or.inr ⟨h,hgu,D.rise hp.1 hp.2 (hgp.trans_eq hgu.symm)⟩

theorem classify : PositiveCases f g q := by
  by_cases h2 : ∃ u v, 0 < u ∧ u < v ∧ f u = 0 ∧ f v = 0
  · obtain ⟨u,v,hu,huv,hfu,hfv⟩ := h2
    exact Or.inr (Or.inr ⟨u,v,D.pair hu huv hfu hfv⟩)
  by_cases h1 : ∃ u > 0, f u = 0
  · obtain ⟨u,hu,hfu⟩ := h1
    exact Or.inr (Or.inl ⟨u,D.single hu hfu
      (fun x hx he => h2 ⟨x,u,hx.1,hx.2,he,hfu⟩)
      (D.after (fun x hx he => h2 ⟨u,x,hu,hx,hfu,he⟩))⟩)
  exact Or.inl (D.after (fun x hx he => h1 ⟨x,hx,he⟩))

end PositiveProfile

theorem classify_nonneg {l : Tail} (hl : High l) (hne : poly l ≠ 0)
    (h : ∀ z > 0, 0 ≤ P₃ l z) (a b c : ℝ) (hc : 0 ≤ c) :
    PositiveCases (P l a b c) (P₁ l a b) (P₂ l a) := by
  have J := profile_jet l a b c h
  apply PositiveProfile.classify (r := P₃ l)
  refine ⟨J,?_,by rwa [at_zero hl],strictly hl hne h a b c,?_⟩
  · exact ((((smooth_T l).continuous.add (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul continuous_id)).add continuous_const)
  · intro x
    obtain ⟨u,hu,hu'⟩ := q_large hl hne h a b c
    obtain ⟨v,hv,_,hv'⟩ := grow J.dp hu hu' x
    obtain ⟨w,_,hw,hw'⟩ := grow J.dP hv hv' x
    exact ⟨w+1,by linarith,zero_lt_one.trans_le (hw' _ (by linarith))⟩

/-- Both signs of the linear coefficient, with automatic verification
of nontriviality from the unique leading term in Appendix D. -/
theorem all_cases {l : Tail} {N : ℕ} {d : ℝ} (hd : d ≠ 0) (hN : 3 ≤ N)
    (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N)
    (h : ∀ z > 0, 0 ≤ P₃ ((N,d)::l) z) (a b c : ℝ) :
    let m := (N,d)::l
    (c < 0 ∧ Cases (P m a b c) (P₁ m a b) (P₂ m a)) ∨
    (0 ≤ c ∧ PositiveCases (P m a b c) (P₁ m a b) (P₂ m a)) := by
  have H : High ((N,d)::l) := by
    intro jd hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hN
    · exact (hl jd hj).1
  have hn := leading_witness hd (fun jd hj => (hl jd hj).2)
  rcases lt_or_ge c 0 with hc|hc
  · exact Or.inl ⟨hc,classify_tail H hn h a b c hc⟩
  · exact Or.inr ⟨hc,classify_nonneg H hn h a b c hc⟩
end Rotor.OddRoots
end
