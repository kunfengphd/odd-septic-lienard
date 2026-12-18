import OddRoots

/-! Classification by sign, including all tangencies.  In the one-root
case a flat crossing need not have order exactly three. -/
open Set Filter Rotor.AnalyticFlow Rotor.OddJet T35.Shape
open scoped Topology
noncomputable section
namespace Rotor.OddRoots

structure One (f g q : ℝ → ℝ) (u : ℝ) : Prop where
  pos : 0 < u
  hit : f u = 0
  before : ∀ x ∈ Ioo 0 u, f x < 0
  after : ∀ x > u, 0 < f x
  slope : 0 < g u ∨ g u = 0 ∧ q u = 0

structure Two (f g q : ℝ → ℝ) (u v : ℝ) : Prop where
  pos : 0 < u
  order : u < v
  hit : f u = 0
  hit' : f v = 0
  before : ∀ x ∈ Ioo 0 u, f x < 0
  after : ∀ x > v, 0 < f x
  inner :
    ((∀ x ∈ Ioo u v, f x < 0) ∧ g u = 0 ∧ q u < 0 ∧ 0 < g v) ∨
    ((∀ x ∈ Ioo u v, 0 < f x) ∧ 0 < g u ∧ g v = 0 ∧ 0 < q v)

structure Three (f g : ℝ → ℝ) (u v z : ℝ) : Prop where
  pos : 0 < u
  uv : u < v
  vz : v < z
  hit : f u = 0
  hit' : f v = 0
  hit'' : f z = 0
  before : ∀ x ∈ Ioo 0 u, f x < 0
  gap : ∀ x ∈ Ioo u v, 0 < f x
  nextGap : ∀ x ∈ Ioo v z, f x < 0
  after : ∀ x > z, 0 < f x
  slope : 0 < g u
  slope' : g v < 0
  slope'' : 0 < g z

def Cases (f g q : ℝ → ℝ) : Prop :=
  (∃ u, One f g q u) ∨ (∃ u v, Two f g q u v) ∨ (∃ u v z, Three f g u v z)

variable {f g q r : ℝ → ℝ} {u v z s t x : ℝ}

theorem cross (cf : Continuous f) (huv : u < v) (hu : f u < 0) (hv : 0 < f v) :
    ∃ y ∈ Ioo u v, f y = 0 := by
  obtain ⟨y,⟨hy,hy'⟩,h⟩ := intermediate_value_Icc huv.le cf.continuousOn
    (show (0:ℝ) ∈ Icc (f u) (f v) from ⟨hu.le,hv.le⟩)
  exact ⟨y,⟨hy.lt_of_ne (fun e => hu.ne (e.symm ▸ h)),
    hy'.lt_of_ne (fun e => hv.ne' (e ▸ h))⟩,h⟩

theorem roll (df : ∀ x > 0, HasDerivAt f (g x) x)
    (hu : 0 < u) (huv : u < v) (hfu : f u = 0) (hfv : f v = 0) :
    ∃ y ∈ Ioo u v, g y = 0 := by
  obtain ⟨y,hy,he⟩ := increment df hu huv
  exact ⟨y,hy,(mul_eq_zero.mp (show (v-u)*g y=0 by
    rw [← he,hfu,hfv,sub_zero])).resolve_left (sub_pos.mpr huv).ne'⟩

theorem up (df : ∀ x > 0, HasDerivAt f (g x) x)
    (hu : 0 < u) (huv : u < v) (hg : ∀ y ∈ Ioo u v, 0 < g y) :
    f u < f v := by
  obtain ⟨y,hy,he⟩ := increment df hu huv
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr huv) (hg y hy))

theorem down (df : ∀ x > 0, HasDerivAt f (g x) x)
    (hu : 0 < u) (huv : u < v) (hg : ∀ y ∈ Ioo u v, g y < 0) :
    f v < f u := by
  obtain ⟨y,hy,he⟩ := increment df hu huv
  exact sub_neg.mp (he.symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr huv) (hg y hy))

theorem same_sign (cf : Continuous f) (nz : ∀ w ∈ Ioo u v, f w ≠ 0) :
    (∀ w ∈ Ioo u v, f w < 0) ∨ (∀ w ∈ Ioo u v, 0 < f w) := by
  by_cases neg : ∀ w ∈ Ioo u v, f w < 0
  · exact .inl neg
  push Not at neg
  obtain ⟨x,hx,h⟩ := neg
  have hpos := h.lt_of_ne (nz x hx).symm
  right
  intro y hy
  by_contra! hbad
  have hneg := hbad.lt_of_ne (nz y hy)
  rcases lt_trichotomy y x with h₁ | h₁ | h₁
  · obtain ⟨s,hs,he⟩ := cross cf h₁ hneg hpos
    exact nz s ⟨hy.1.trans hs.1, hs.2.trans hx.2⟩ he
  · exact hneg.not_ge (h₁.symm ▸ hpos.le)
  · obtain ⟨s,hs,he⟩ := cross cf.neg h₁ (neg_neg_of_pos hpos) (neg_pos.mpr hneg)
    exact nz s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩ (neg_eq_zero.mp he)

namespace Profile
variable (D : Profile f g q r)
include D

theorem before (nz : ∀ x ∈ Ioo 0 u, f x ≠ 0) :
    ∀ x ∈ Ioo 0 u, f x < 0 := by
  intro x hx
  by_contra! hf
  obtain ⟨y,hy,he⟩ := cross D.ct hx.1 D.zero (hf.lt_of_ne (nz x hx).symm)
  exact nz y ⟨hy.1,hy.2.trans hx.2⟩ he

theorem after (nz : ∀ x > u, f x ≠ 0) : ∀ x > u, 0 < f x := by
  intro x hx
  by_contra! hf
  obtain ⟨z,hz,hf'⟩ := D.far x
  obtain ⟨y,hy,he⟩ := cross D.ct hz (hf.lt_of_ne (nz x hx)) hf'
  exact nz y (hx.trans hy.1) he

/-- Strict convexity of f' in a form convenient for sign counting. -/
theorem valley (hs : 0 < s) (hst : s < t) (hs' : g s = 0) (ht' : g t = 0) :
    q s < 0 ∧ 0 < q t ∧ (∀ y ∈ Ioo 0 s, 0 < g y) ∧
    (∀ y ∈ Ioo s t, g y < 0) ∧ (∀ y > t, 0 < g y) := by
  obtain ⟨w,hw,he⟩ := roll D.jet.dp hs hst hs' ht'
  have hqs := (D.mono hs (hs.trans hw.1) hw.1).trans_eq he
  have hqt := he.symm.trans_lt (D.mono (hs.trans hw.1) (hs.trans hst) hw.2)
  refine ⟨hqs,hqt,?_,?_,?_⟩
  · intro y hy
    rw [← hs']
    exact down D.jet.dp hy.1 hy.2 (fun x hx =>
      (D.mono (hy.1.trans hx.1) hs hx.2).trans hqs)
  · intro y hy
    rcases le_total y w with h | h
    · rw [← hs']
      exact down D.jet.dp hs hy.1 (fun x hx =>
        (D.mono (hs.trans hx.1) (hs.trans hw.1) (hx.2.trans_le h)).trans_eq he)
    · rw [← ht']
      exact up D.jet.dp (hs.trans hy.1) hy.2 (fun x hx =>
        he.symm.trans_lt (D.mono (hs.trans hw.1) ((hs.trans hy.1).trans hx.1)
          (h.trans_lt hx.1)))
  · intro y hy
    rw [← ht']
    exact up D.jet.dp (hs.trans hst) hy (fun x hx =>
      hqt.trans (D.mono (hs.trans hst) ((hs.trans hst).trans hx.1) hx.1))

theorem three (hu : 0 < u) (huv : u < v) (hvz : v < z)
    (hfu : f u = 0) (hfv : f v = 0) (hfz : f z = 0) : Three f g u v z := by
  obtain ⟨s,hs,hgs⟩ := roll D.jet.dP hu huv hfu hfv
  obtain ⟨t,ht,hgt⟩ := roll D.jet.dP (hu.trans huv) hvz hfv hfz
  obtain ⟨_,_,l,m,r'⟩ := D.valley (hu.trans hs.1) (hs.2.trans ht.1) hgs hgt
  refine ⟨hu,huv,hvz,hfu,hfv,hfz,?_,?_,?_,?_,l u ⟨hu,hs.1⟩,m v ⟨hs.2,ht.1⟩,r' z ht.2⟩
  · intro x hx
    rw [← hfu]
    exact up D.jet.dP hx.1 hx.2 (fun y hy => l y ⟨hx.1.trans hy.1,hy.2.trans hs.1⟩)
  · intro x hx
    rcases le_total x s with h | h
    · rw [← hfu]
      exact up D.jet.dP hu hx.1 (fun y hy => l y ⟨hu.trans hy.1,hy.2.trans_le h⟩)
    · rw [← hfv]
      exact down D.jet.dP (hu.trans hx.1) hx.2
        (fun y hy => m y ⟨h.trans_lt hy.1,hy.2.trans ht.1⟩)
  · intro x hx
    rcases le_total x t with h | h
    · rw [← hfv]
      exact down D.jet.dP (hu.trans huv) hx.1
        (fun y hy => m y ⟨hs.2.trans hy.1,hy.2.trans_le h⟩)
    · rw [← hfz]
      exact up D.jet.dP ((hu.trans huv).trans hx.1) hx.2 (fun y hy => r' y (h.trans_lt hy.1))
  · intro x hx
    rw [← hfz]
    exact up D.jet.dP ((hu.trans huv).trans hvz) hx (fun y hy => r' y (ht.2.trans hy.1))

theorem one (hu : 0 < u) (hfu : f u = 0)
    (left : ∀ x ∈ Ioo 0 u, f x < 0) (right : ∀ x > u, 0 < f x) : One f g q u := by
  refine ⟨hu,hfu,left,right,?_⟩
  have hg : 0 ≤ g u := by
    by_contra! h
    have ev : ∀ᶠ x in 𝓝 u, g x < 0 :=
      (D.jet.dp u hu).continuousAt.eventually (gt_mem_nhds h)
    obtain ⟨a,b,⟨ha,hb⟩,H⟩ := ev.exists_Ioo_subset
    have h₁ := down D.jet.dP hu hb (fun x hx => H ⟨ha.trans hx.1,hx.2⟩)
    exact (right b hb).not_ge (h₁.le.trans_eq hfu)
  rcases hg.eq_or_lt with hg|hg
  · refine Or.inr ⟨hg.symm,?_⟩
    rcases lt_trichotomy (q u) 0 with h|h|h
    · have ev : ∀ᶠ x in 𝓝 u, q x < 0 :=
        (D.jet.dq u hu).continuousAt.eventually (gt_mem_nhds h)
      obtain ⟨a,b,⟨ha,hb⟩,H⟩ := ev.exists_Ioo_subset
      have h₁ : ∀ x ∈ Ioo u b, g x < 0 := by
        intro x hx
        exact (down D.jet.dp hu hx.1 (fun y hy =>
          H ⟨ha.trans hy.1, hy.2.trans hx.2⟩)).trans_eq hg.symm
      exact ((right b hb).not_ge ((down D.jet.dP hu hb h₁).le.trans_eq hfu)).elim
    · exact h
    · have ev : ∀ᶠ x in 𝓝 u, 0 < q x :=
        (D.jet.dq u hu).continuousAt.eventually (lt_mem_nhds h)
      obtain ⟨a,b,⟨ha,hb⟩,H⟩ := ev.exists_Ioo_subset
      obtain ⟨w,hw,hwu⟩ := exists_between (max_lt ha hu)
      have hw₀ := (le_max_right a 0).trans_lt hw
      have h₁ : ∀ x ∈ Ioo w u, g x < 0 := by
        intro x hx
        exact (up D.jet.dp (hw₀.trans hx.1) hx.2 (fun y hy =>
          H ⟨(((le_max_left a 0).trans_lt hw).trans hx.1).trans hy.1,hy.2.trans hb⟩)).trans_eq hg.symm
      exact ((left w ⟨hw₀,hwu⟩).not_ge (hfu.symm.trans_le (down D.jet.dP hw₀ hwu h₁).le)).elim
  · exact Or.inl hg

theorem two (hu : 0 < u) (huv : u < v) (hfu : f u = 0) (hfv : f v = 0)
    (left : ∀ x ∈ Ioo 0 u, f x < 0) (right : ∀ x > v, 0 < f x)
    (nz : ∀ x ∈ Ioo u v, f x ≠ 0) : Two f g q u v := by
  obtain ⟨s,hs,hgs⟩ := roll D.jet.dP hu huv hfu hfv
  refine ⟨hu,huv,hfu,hfv,left,right,?_⟩
  rcases same_sign D.ct nz with hm|hm
  · have he : IsLocalMax f u := by
      filter_upwards [Ioo_mem_nhds hu huv] with x hx
      rcases lt_trichotomy x u with h|h|h
      · exact (left x ⟨hx.1,h⟩).le.trans_eq hfu.symm
      · exact le_of_eq (congrArg f h)
      · exact (hm x ⟨h,hx.2⟩).le.trans_eq hfu.symm
    have hgu := (D.jet.dP u hu).deriv.symm.trans he.deriv_eq_zero
    obtain ⟨h₁,_,_,_,h₂⟩ := D.valley hu hs.1 hgu hgs
    exact Or.inl ⟨hm,hgu,h₁,h₂ v hs.2⟩
  · have he : IsLocalMin f v := by
      filter_upwards [Ioo_mem_nhds huv (lt_add_one v)] with x hx
      rcases lt_trichotomy x v with h|h|h
      · exact hfv.trans_le (hm x ⟨hx.1,h⟩).le
      · exact le_of_eq (congrArg f h.symm)
      · exact hfv.trans_le (right x h).le
    have hgv := (D.jet.dP v (hu.trans huv)).deriv.symm.trans he.deriv_eq_zero
    obtain ⟨_,h₁,h₂,_,_⟩ := D.valley (hu.trans hs.1) hs.2 hgs hgv
    exact Or.inr ⟨hm,h₂ u ⟨hu,hs.1⟩,hgv,h₁⟩

theorem classify : Cases f g q := by
  by_cases h3 : ∃ u v z, Three f g u v z
  · exact Or.inr (Or.inr h3)
  by_cases h2 : ∃ u v, 0 < u ∧ u < v ∧ f u = 0 ∧ f v = 0
  · obtain ⟨u,v,hu,huv,hfu,hfv⟩ := h2
    refine Or.inr (Or.inl ⟨u,v,D.two hu huv hfu hfv (D.before ?_) (D.after ?_) ?_⟩)
    · intro x hx he
      exact h3 ⟨x,u,v,D.three hx.1 hx.2 huv he hfu hfv⟩
    · intro x hx he
      exact h3 ⟨u,v,x,D.three hu huv hx hfu hfv he⟩
    · intro x hx he
      exact h3 ⟨u,x,v,D.three hu hx.1 hx.2 hfu he hfv⟩
  · obtain ⟨v,hv,hfv⟩ := D.far 0
    obtain ⟨u,hu,hfu⟩ := cross D.ct hv D.zero hfv
    exact Or.inl ⟨u,D.one hu.1 hfu (D.before (fun x hx he => h2 ⟨x,u,hx.1,hx.2,he,hfu⟩))
      (D.after (fun x hx he => h2 ⟨u,x,hu.1,hx,hfu,he⟩))⟩

end Profile

/-- All sign and tangency configurations for the polynomial in Appendix D4. -/
theorem classify_tail {l : Tail} (hl : High l) (hne : poly l ≠ 0)
    (h : ∀ z > 0, 0 ≤ P₃ l z) (a b c : ℝ) (hc : c < 0) :
    Cases (P l a b c) (P₁ l a b) (P₂ l a) :=
  (profile hl hne h a b c hc).classify
end Rotor.OddRoots
end
