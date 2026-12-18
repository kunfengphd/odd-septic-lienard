import ReleaseExtraChart

/-! The speed threshold is an infimum of an open half-interval of actual
responses. The interval may be chosen arbitrarily around the fold. -/
open Set Filter
open scoped Topology ContDiff ENat
noncomputable section
namespace Rotor.Release
open OddOrbit OddRotate DGlobal

variable {μ : Model} {p₀ p : Param} {c t L ν C Q s q b Ωref cref : ℝ} {I : Set ℝ}

def speed (ν Ωref cref c : ℝ) := Ωref + (cref - c)/ν
def damping (ν Ωref cref Ω : ℝ) := cref - ν*(Ω - Ωref)
def thresholdC (ν C q Q b : ℝ) := C - ν*(max (q-Q) 0)^2*b

def triggering (μ : Model) (L ν Ωref cref : ℝ) (I : Set ℝ) (z : Point) :=
  {Ω ∈ I | Access (vary (model μ z.1) (damping ν Ωref cref Ω)) (z.2/L)}

def threshold (μ : Model) (L ν Ωref cref : ℝ) (I : Set ℝ) (z : Point) :=
  sInf (triggering μ L ν Ωref cref I z)

/-- At the threshold on the active side the entire forward trajectory
lies in the inner repelling periodic orbit. -/
def AtInner (μ : Model) (u : ℝ) :=
  ∃ p q Γ, p < q ∧ p ∈ returnZeros μ ∧ q ∈ returnZeros μ ∧ Repelling μ p ∧
    Attracting μ q ∧ Orbit μ Γ ∧ (0,p) ∈ Γ ∧
    ∀ x y, Released μ u x y → ∀ i ≥ 0, (x i,y i) ∈ Γ

theorem atInner (h : coeff μ) (hc : 0 < μ.c) (hm : pair μ)
    {u : ℝ} (hu : 0 < u) (he : u^2/2 = t) (ht : live μ t)
    (hz : E μ t = 0) (hn : ¬ Access μ u) : AtInner μ u := by
  obtain ⟨p,q,hpq,ha,_⟩ := two_rules h hc hm
  have hi := (distinct_cycles μ).trans (bound_two h.adm hc.le)
  rw [orbit_card] at hi
  have hx := ht.return_zero_of_energy hz
  have hs : α μ t = p := by
    simp only [pair_exhausts hi ha.1 ha.2.1 hpq.ne,mem_insert_iff,mem_singleton_iff] at hx
    exact hx.resolve_right (fun e => hn ((access_iff h hc hpq ha hu he ht).mpr (e.symm ▸ hpq)))
  obtain ⟨l,r,_,hlr,hl,hr,el,er,_,_,h₁,h₂⟩ := hm.stability
  obtain ⟨f,g⟩ := fixed_pair_unique h hc hpq ha.1 ha.2.1 hlr
    (hl.return_zero_of_energy el) (hr.return_zero_of_energy er)
  obtain ⟨_,Γ,D,hΓ,reg,_⟩ := partition_plane h hc ha
  refine ⟨p,q,Γ,hpq,ha.1,ha.2.1,f.symm ▸ h₁,g.symm ▸ h₂,hΓ.orbit,hΓ.top,?_⟩
  intro x y hxy
  obtain ⟨_,hstay,_,hb,_⟩ := reg x y hxy.1
  have hp := (outside_iff h hc hpq ha hu he ht hxy).2.2 hs
  exact (hstay ((hb hpq).2.mp hp)).1

theorem height_lt (hL : 0 < L) (hQ : 0 < Q) (hq : 0 < q) :
    ht L Q < ht L q ↔ Q < q := by
  have hl := div_pos hQ hL
  have hr := div_pos hq hL
  rw [← show Q/L < q/L ↔ Q < q from div_lt_div_iff_of_pos_right hL]
  unfold ht
  constructor <;> intro a <;> nlinarith

theorem pointwise (h : coeff μ) (hL : 0 < L) (hν : 0 < ν)
    (hQ : 0 < Q) (hq : 0 < q) (hb : 0 < b)
    (hC : 0 < C) (hs : critical (vary μ C) (ht L q))
    (hu : 0 < C - ν*(q-Q)^2*b)
    (he : E (vary μ (C - ν*(q-Q)^2*b)) (ht L Q) = 0)
    (hl : ∀ y ∈ Icc (C - ν*(q-Q)^2*b) C, live (vary μ y) (ht L Q)) :
    (∀ y > 0, Access (vary μ y) (Q/L) ↔ y < thresholdC ν C q Q b) ∧
    (Q < q → AtInner (vary μ (thresholdC ν C q Q b)) (Q/L)) := by
  let d := C - ν*(q-Q)^2*b
  have hd : d ≤ C := sub_le_self _ (by positivity)
  have hp := hl d ⟨le_rfl,hd⟩
  have hf : Fold (vary μ) C := ⟨hC,_,hs⟩
  have ha (y : ℝ) (hy : 0 < y) (hy' : y < C) (ht' : live (vary μ y) (ht L Q)) :
      Access (vary μ y) (Q/L) ↔ ht L q ≤ ht L Q ∨ E (vary μ y) (ht L Q) < 0 := by
    have hn := h.cSweep.descend (c := C) (t := ht L q) ⟨hs.1,hs.2.1.le⟩ hy.le hy'
    exact test (μ := vary μ y) h hy (h.cSweep.under hf hy hy').2 hn.1 hn.2
      (div_pos hQ hL) rfl ht'
  rcases lt_or_ge Q q with e|e
  · have hs' := (height_lt hL hQ hq).mpr e
    have hd' : d < C := sub_lt_self _ (mul_pos (mul_pos hν (sq_pos_of_pos (sub_pos.mpr e))) hb)
    have iff (y : ℝ) (hy : 0 < y) : Access (vary μ y) (Q/L) ↔ y < d := by
      constructor
      · intro hx
        have hy' := Access.below h hf hx
        by_contra! hn
        have ht' := hl y ⟨hn,hy'.le⟩
        have hen := ((ha y hy hy' ht').mp hx).resolve_left hs'.not_ge
        rcases hn.eq_or_lt with f|f
        · exact (show E (vary μ d) (ht L Q) = 0 from he).not_lt (f.symm ▸ hen)
        exact (show E (vary μ d) (ht L Q) = 0 from he).not_lt
          (h.cSweep.descend (c := y) (t := ht L Q) ⟨ht',hen.le⟩ hu.le f).2
      · intro hy'
        have hn := h.cSweep.descend (c := d) (t := ht L Q) ⟨hp,he.le⟩ hy.le hy'
        exact (ha y hy (hy'.trans hd') hn.1).mpr (.inr hn.2)
    have hde : thresholdC ν C q Q b = d := by
      simp only [thresholdC,max_eq_left (sub_nonneg.mpr e.le),d]
    rw [hde]
    exact ⟨iff,fun _ => atInner (μ := vary μ d) h hu (h.cSweep.under hf hu hd').2
      (div_pos hQ hL) rfl hp he ((iff d hu).not.mpr (lt_irrefl d))⟩
  · have hs' := le_of_not_gt (mt (height_lt hL hQ hq).mp e.not_gt)
    have hde : thresholdC ν C q Q b = C := by
      simp [thresholdC,max_eq_right (sub_nonpos.mpr e)]
    rw [hde]
    refine ⟨fun y hy => ⟨Access.below h hf,fun hy' => ?_⟩,fun f => (e.not_gt f).elim⟩
    have hn := h.cSweep.descend (c := C) (t := ht L q) ⟨hs.1,hs.2.1.le⟩ hy.le hy'
    have ht' : live (vary μ y) (ht L Q) := by
      rcases hs'.eq_or_lt with f|f
      · exact f ▸ hn.1
      exact live.higher hn.1 f
    exact (ha y hy hy' ht').mpr (.inl hs')

theorem threshold_glb {Ω : ℝ} (hI : IsOpen I) (hΩ : Ω ∈ I) :
    (I ∩ Ioi Ω).Nonempty ∧ IsGLB (I ∩ Ioi Ω) Ω := by
  have hv (v : ℝ) (h : Ω < v) : ∃ y ∈ I ∩ Ioi Ω, y < v := by
    obtain ⟨y,hy,hy'⟩ := (((eventually_mem_set.mpr (hI.mem_nhds hΩ)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi Ω))).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT h))).exists
    exact ⟨y,⟨hy,hy'.1⟩,hy'.2⟩
  obtain ⟨y,hy,_⟩ := hv _ (lt_add_one Ω)
  refine ⟨⟨y,hy⟩,fun x hx => le_of_lt hx.2,?_⟩
  intro u hu
  by_contra! h
  obtain ⟨z,hz,hz'⟩ := hv u h
  exact hz'.not_ge (hu hz)

theorem speed_lt_iff (hν : 0 < ν) {Ω : ℝ} :
    damping ν Ωref cref Ω < c ↔ speed ν Ωref cref c < Ω := by
  unfold speed damping
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hν]
  constructor <;> intro h <;> linarith

theorem speed_eq (hν : 0 < ν) : damping ν Ωref cref (speed ν Ωref cref c) = c := by
  unfold speed damping
  field_simp
  ring

theorem speed_law (hν : 0 < ν) :
    speed ν Ωref cref (thresholdC ν C q Q b) =
    Ωref + (cref-C)/ν + (max (q-Q) 0)^2*b := by
  unfold speed thresholdC
  field_simp
  ring

end Rotor.Release
end
