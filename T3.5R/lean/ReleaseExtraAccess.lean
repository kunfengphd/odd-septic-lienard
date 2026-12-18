import BasinTheorem

/-! Access to the outer limiting motion after a static release.
The initial velocity condition is imposed in the original mechanical variable.
The conclusions concern arbitrary forward solutions at that initial state. -/
open Set Filter
open scoped Topology ContDiff ENat
noncomputable section
namespace Rotor.Release
open OddOrbit OddRotate DGlobal

variable {μ : Model} {p q l r t s c C u : ℝ}

/-- The measured release uses zero mechanical velocity. -/
def Released (μ : Model) (u : ℝ) (x y : ℝ → ℝ) : Prop :=
  Forward μ x y ∧ x 0 = u ∧ y 0 = force μ u

/-- The two positive intercepts are ordered geometrically. When c > 0
their presence forces two simple cycles, the outer one attracting. -/
def Access (μ : Model) (u : ℝ) : Prop :=
  ∃ p q, p < q ∧ p ∈ returnZeros μ ∧ q ∈ returnZeros μ ∧
    ∃ x y, Released μ u x y ∧ ToCycle μ q x y

theorem hit_release (hu : 0 < u) (he : u^2/2 = t) (ht : live μ t)
    {x y : ℝ → ℝ} (h : Released μ u x y) :
    ∃ s ≥ 0, x s = 0 ∧ |y s| = β μ t := by
  have e := ht.excursion
  have hz : Xp μ 0 t = u := by
    have hx : 0 < Xp μ 0 t := e.positive _ ⟨e.left,e.right⟩
    have he' : Xp μ 0 t ^ 2 / 2 = t := e.peak
    nlinarith
  have hr : (x (R μ t),y (R μ t)) = (Xp μ (R μ t) t,Yp μ (R μ t) t) :=
    odd_unique (t := R μ t) (x := x) (y := y) (X := fun i => Xp μ i t)
      (Y := fun i => Yp μ i t)
      (fun _ hi => h.1 _ hi.1) (fun _ hi => ht.ode ⟨e.left.le.trans hi.1,hi.2⟩)
      (h.2.1.trans hz.symm)
      (h.2.2.trans ((congrArg (force μ) hz.symm).trans e.turn.symm))
      (right_mem_Icc.mpr e.right.le)
  refine ⟨_,e.right.le,(congrArg Prod.fst hr).trans e.finish,?_⟩
  have hy : y (R μ t) = Yp μ (R μ t) t := congrArg Prod.snd hr
  have hd : β μ t = -Yp μ (R μ t) t := rfl
  rw [hy,← abs_neg,← hd,abs_of_pos ht.β_pos]

theorem fixed_pair_unique (h : coeff μ) (hc : 0 < μ.c)
    (hpq : p < q) (hp : p ∈ returnZeros μ) (hq : q ∈ returnZeros μ)
    (hlr : l < r) (hl : l ∈ returnZeros μ) (hr : r ∈ returnZeros μ) :
    p = l ∧ q = r := by
  have hi := (distinct_cycles μ).trans (bound_two h.adm hc.le)
  rw [orbit_card] at hi
  simp only [pair_exhausts hi hp hq hpq.ne,mem_insert_iff,mem_singleton_iff] at hl hr
  rcases hl with f|f <;> rcases hr with g|g <;> constructor <;> linarith

theorem Access.below (h : coeff μ) (hf : Fold (vary μ) C)
    (hs : Access (vary μ c) u) : c < C := by
  by_contra! hh
  obtain ⟨p,q,hpq,hp,hq,_⟩ := hs
  have hi := (distinct_cycles (vary μ c)).trans (bound_two h.adm (hf.1.le.trans hh))
  rw [orbit_card] at hi
  have hd : {Γ | Orbit (vary μ c) Γ}.encard = 2 := by
    rw [orbit_card,pair_exhausts hi hp hq hpq.ne,encard_pair hpq.ne]
  rcases hh.eq_or_lt with he|he
  · subst c
    rw [(h.cSweep.at_fold hf).1.1] at hd
    norm_num at hd
  · rw [show {Γ | Orbit (vary μ c) Γ} = ∅ from h.cSweep.above hf he] at hd
    norm_num at hd

theorem outside_iff (h : coeff μ) (hc : 0 < μ.c)
    (hpq : p < q) (ha : AxisRule μ p q)
    (hu : 0 < u) (he : u^2/2 = t) (ht : live μ t)
    {x y : ℝ → ℝ} (hxy : Released μ u x y) :
    (ToCycle μ q x y ↔ p < α μ t) ∧
      (α μ t < p → ToOrigin x y) ∧ (α μ t = p → ToCycle μ p x y) := by
  have hp := pos_start ha.1.1.1
  obtain ⟨v,hv,hx,hy⟩ := hit_release hu he ht hxy
  obtain ⟨h₁,h₂,h₃⟩ := (ha.destinations h hc x y hxy.1).2 v hv hx
  rw [hy] at h₁ h₂ h₃
  have h₄ := (zero_iff_matched.mp ha.1).ordered ht.right
  have h₅ := ht.right.ordered (zero_iff_matched.mp ha.1)
  have eq : α μ t = p → β μ t = p := by
    intro hh
    exact le_antisymm (le_of_not_gt fun e => hh.le.not_gt (h₄.mpr e))
      (le_of_not_gt fun e => hh.ge.not_gt (h₅.mpr e))
  refine ⟨⟨fun hg => ?_,fun hg => h₃ (h₄.mp hg)⟩,fun hg => h₁ (h₅.mp hg),
    fun hg => h₂ (eq hg)⟩
  rcases lt_trichotomy (α μ t) p with e|e|e
  · exact (hg.ne_origin (hp.trans hpq) (h₁ (h₅.mp e))).elim
  · exact (hpq.ne ((h₂ (eq e)).unique hg hp (hp.trans hpq))).elim
  exact e

theorem access_iff (h : coeff μ) (hc : 0 < μ.c)
    (hpq : p < q) (ha : AxisRule μ p q)
    (hu : 0 < u) (he : u^2/2 = t) (ht : live μ t) :
    Access μ u ↔ p < α μ t := by
  constructor
  · rintro ⟨l,r,hlr,hl,hr,x,y,hxy,hs⟩
    have heq := (fixed_pair_unique h hc hpq ha.1 ha.2.1 hlr hl hr).2
    rw [← heq] at hs
    exact (outside_iff h hc hpq ha hu he ht hxy).1.mp hs
  · intro hlt
    obtain ⟨x,y,hx,hy,hf,_⟩ := existence_unique h u (force μ u)
    have hxy : Released μ u x y := ⟨hf,hx,hy⟩
    exact ⟨p,q,hpq,ha.1,ha.2.1,x,y,hxy,(outside_iff h hc hpq ha hu he ht hxy).1.mpr hlt⟩

theorem test (h : coeff μ) (hc : 0 < μ.c) (hm : pair μ)
    (hs : live μ s) (hn : E μ s < 0)
    (hu : 0 < u) (he : u^2/2 = t) (ht : live μ t) :
    Access μ u ↔ s ≤ t ∨ E μ t < 0 := by
  obtain ⟨p,q,hpq,hp,hq,hd⟩ := pair_signs h hc hm
  obtain ⟨l,r,hlr,hrule,_⟩ := two_rules h hc hm
  obtain ⟨ea,eb⟩ := fixed_pair_unique h hc hpq hp hq hlr hrule.1 hrule.2.1
  rw [← ea,← eb] at hrule
  rw [access_iff h hc hpq hrule hu he ht]
  have mid (z : ℝ) (hz : live μ z) (hz' : E μ z < 0) : p < α μ z ∧ α μ z < q := by
    have ha := (sign_next hz).2 hz'
    have hd' := hd _ hz.start
    constructor
    · rcases lt_trichotomy (α μ z) p with f|f|f
      · exact (ha.not_gt (hd'.1 f)).elim
      · rw [f,(right_next.mp (zero_iff_matched.mp hp)).2] at ha
        exact (lt_irrefl _ ha).elim
      exact f
    · rcases lt_trichotomy (α μ z) q with f|f|f
      · exact f
      · rw [f,(right_next.mp (zero_iff_matched.mp hq)).2] at ha
        exact (lt_irrefl _ ha).elim
      exact (ha.not_gt (hd'.2.2 f)).elim
  obtain ⟨ha,hb⟩ := mid _ hs hn
  constructor
  · intro hp'
    refine or_iff_not_imp_left.mpr fun hst => ?_
    have hlo := (hd _ ht.start).2.1 hp' ((α_strict μ ht hs (lt_of_not_ge hst)).trans hb)
    by_contra! hle
    rcases hle.eq_or_lt with e|e
    · rw [ht.next,← ht.zero.mp e.symm] at hlo
      exact (lt_irrefl _ hlo).elim
    exact hlo.not_gt ((sign_next ht).1 e)
  · rintro (hge|hlt)
    · exact ha.trans_le ((α_strict μ).monotoneOn hs ht hge)
    exact (mid _ ht hlt).1

end Rotor.Release
end
