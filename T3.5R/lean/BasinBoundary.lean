import BasinGlobal
import BasinUpPlaneData

/-! Identification of the full basin boundary using a continuous
separator of the innermost cycle. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {x y : ℝ → ℝ} {p q : ℝ} {Γ Λ : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}

theorem near_common (h : NearOrbit Γ x y) (g : NearOrbit Λ x y)
    (hc : IsCompact Γ) (hc' : IsCompact Λ) :
    ∃ w ∈ Γ, w ∈ Λ := by
  obtain ⟨_,a,ha,_⟩ := (h 1 zero_lt_one).exists
  obtain ⟨_,b,hb,_⟩ := (g 1 zero_lt_one).exists
  obtain ⟨⟨u,v⟩,hu,hmin⟩ := (hc.prod hc').exists_isMinOn ⟨(a,b),ha,hb⟩
    (continuous_fst.dist continuous_snd).continuousOn
  by_cases he : u = v
  · exact ⟨u,hu.1,he.symm ▸ (show v ∈ Λ from hu.2)⟩
  have hp := half_pos (dist_pos.mpr he)
  obtain ⟨t,⟨j,hj,hj'⟩,k,hk,hk'⟩ := ((h _ hp).and (g _ hp)).exists
  have hle : dist u v ≤ dist j k := hmin (show (j,k) ∈ Γ ×ˢ Λ from ⟨hj,hk⟩)
  linarith [dist_triangle_left j k (x t,y t)]

theorem ToCycle.ne_origin (h : ToCycle μ p x y) (hp : 0 < p) : ¬ ToOrigin x y := by
  intro hn
  obtain ⟨Γ,hΓ,ht,hg⟩ := h
  have hz : NearOrbit {(0,0)} x y := by
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (hn.1.prodMk_nhds hn.2) ε he] with t hu
    exact ⟨_,rfl,hu⟩
  obtain ⟨w,hw,hw'⟩ := near_common hg hz hΓ.compact isCompact_singleton
  rw [mem_singleton_iff] at hw'
  rw [hw'] at hw
  obtain ⟨X,Y,_,_,_,_,k,_,rfl⟩ := hΓ
  obtain ⟨i,hi⟩ := hw
  obtain ⟨j,hj⟩ := ht
  have eq := global_unique k (zero_orbit μ) (s := i) (congrArg Prod.fst hi) (congrArg Prod.snd hi) j
  exact hp.ne (congrArg Prod.snd (eq.symm.trans hj))

theorem ToCycle.unique (h : ToCycle μ p x y) (g : ToCycle μ q x y)
    (hp : 0 < p) (hq : 0 < q) : p = q := by
  obtain ⟨Γ,hΓ,h₁,h₂⟩ := h
  obtain ⟨Λ,hΛ,h₃,h₄⟩ := g
  obtain ⟨_,hu,hv⟩ := near_common h₂ h₄ hΓ.compact hΛ.compact
  have he := hΓ.common hΛ hu hv
  subst Λ
  exact (hΓ.section_spec.2.2.2 _ hp h₁).trans (hΓ.section_spec.2.2.2 _ hq h₃).symm

theorem stays_on (hΓ : Orbit μ Γ) (ode : Forward μ x y) (hin : (x 0,y 0) ∈ Γ) :
    ∀ t ≥ 0, (x t,y t) ∈ Γ := by
  obtain ⟨X,Y,_,_,_,_,k,_,rfl⟩ := hΓ
  obtain ⟨i,hi⟩ := hin
  intro t ht
  refine ⟨t+i,?_⟩
  have hz := odd_unique (t := t) (x := fun j => X (j+i)) (y := fun j => Y (j+i))
    (fun j _ => time_shift k i j) (fun _ hj => ode _ hj.1)
    (by rw [zero_add]; exact congrArg Prod.fst hi)
    (by rw [zero_add]; exact congrArg Prod.snd hi)
  exact hz (right_mem_Icc.mpr ht)

def Regions (μ : Model) (p q : ℝ) (Γ : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) :=
  ∀ x y, Forward μ x y →
    (ToOrigin x y ↔ F (x 0,y 0) < 0) ∧
    (F (x 0,y 0) = 0 → (∀ t ≥ 0, (x t,y t) ∈ Γ) ∧ ToCycle μ p x y) ∧
    (0 < F (x 0,y 0) → ToCycle μ q x y) ∧
    (p < q → ((ToCycle μ q x y ↔ 0 < F (x 0,y 0)) ∧
      (ToCycle μ p x y ↔ F (x 0,y 0) = 0))) ∧
    (p = q → (ToCycle μ p x y ↔ 0 ≤ F (x 0,y 0)))

theorem partition_rule (h : coeff μ) (hc : 0 < μ.c)
    (hs : PlaneDomain μ p Γ F) (r : AxisRule μ p q) : Regions μ p q Γ F := by
  intro x y ode
  have hd := (r.destinations h hc x y ode).2
  have hp := pos_start r.1.1.1
  have hq := pos_start r.2.1.1.1
  have hi (hl : F (x 0,y 0) < 0) : ToOrigin x y := by
    rcases hs.interior ode hl with hh|⟨s,ht,hx,hy⟩
    · exact hh
    exact (hd s ht hx).1 hy.2
  have he (hl : F (x 0,y 0) = 0) : ToCycle μ p x y := by
    obtain ⟨s,ht,hx,hy⟩ := hs.edge ode hl
    exact (hd s ht hx).2.1 hy
  have ho (hl : 0 < F (x 0,y 0)) : ToCycle μ q x y := by
    obtain ⟨s,ht,hx,hy⟩ := hs.exterior ode hl
    exact (hd s ht hx).2.2 hy
  refine ⟨⟨?_,hi⟩,fun hl => ⟨stays_on hs.orbit ode ((hs.boundary _).mp hl),he hl⟩,ho,?_,?_⟩
  · intro e
    exact lt_of_not_ge fun hh => hh.eq_or_lt.elim (fun hu => (he hu.symm).ne_origin hp e)
      (fun hu => (ho hu).ne_origin hq e)
  · intro hl
    refine ⟨⟨fun h' => lt_of_not_ge fun hh => hh.eq_or_lt.elim
      (fun e => hl.ne ((he e).unique h' hp hq)) (fun e => h'.ne_origin hq (hi e)),ho⟩,?_,he⟩
    intro h'
    exact le_antisymm (le_of_not_gt fun e => hl.ne (h'.unique (ho e) hp hq))
      (le_of_not_gt fun e => h'.ne_origin hp (hi e))
  · rintro rfl
    exact ⟨fun h' => le_of_not_gt fun he' => h'.ne_origin hp (hi he'),
      fun hh => hh.eq_or_lt.elim (fun e => he e.symm) ho⟩

end Rotor.DGlobal
end
