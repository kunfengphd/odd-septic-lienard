module
public import Crossing
public import Uniqueness
public import Assemble

@[expose] public section
/-!
# Periodic trajectories and the conditional count

A chart must parametrize pairs of consecutive axial hits, not just cycles.
The interval for the comparison estimate may be strictly smaller than
the chart domain. Its cutoff is imposed only there.
-/
open Set
namespace Septic.Physical
open Septic.Section
noncomputable section

variable {ε a b c : ℝ} {Γ Δ : Set (ℝ × ℝ)} {I J : Set ℝ} {A B : ℝ → ℝ}

theorem Orbit.common (p : Orbit ε a b c Γ) (q : Orbit ε a b c Δ)
    {v : ℝ × ℝ} (h : v ∈ Γ) (k : v ∈ Δ) : Γ = Δ := by
  obtain ⟨x,y,_,_,_,_,f,_,rfl⟩ := p
  obtain ⟨X,Y,_,_,_,_,g,_,rfl⟩ := q
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  obtain ⟨hx,hy⟩ := Prod.mk.inj (hs.trans ht.symm)
  exact same_image f g hx hy

/-- An open regular chart of all right arcs with two axial hits. -/
structure Chart (ε a b c : ℝ) (I : Set ℝ) (A B : ℝ → ℝ) : Prop where
  interval : I.OrdConnected
  isOpen : IsOpen I
  upper : Ends I A
  lower : Ends I B
  cover : ∀ u v, Right ε a b c u v ↔ ∃ t ∈ I, A t = u ∧ B t = v

def halfReturn (I : Set ℝ) (A B : ℝ → ℝ) := B ∘ Function.invFunOn A I

theorem Chart.relation (H : Chart ε a b c I A B) (t : ℝ) (ht : t ∈ I) :
    halfReturn I A B (A t) = B t :=
  congrArg B ((H.upper.strict H.interval).injOn.leftInvOn_invFunOn ht)

theorem Chart.graph (H : Chart ε a b c I A B) (u v : ℝ) :
    Right ε a b c u v ↔ u ∈ A '' I ∧ halfReturn I A B u = v := by
  rw [H.cover]
  constructor
  · rintro ⟨t,ht,rfl,rfl⟩
    exact ⟨mem_image_of_mem A ht, H.relation t ht⟩
  · rintro ⟨⟨t,ht,rfl⟩,hv⟩
    exact ⟨t,ht,rfl,(H.relation t ht).symm.trans hv⟩

theorem Chart.representative (H : Chart ε a b c I A B) (p : Orbit ε a b c Γ) :
    ∃ s ∈ domain A (halfReturn I A B) I, 0 < s ∧ (0,s) ∈ Γ ∧
      ReturnMap.displacement (halfReturn I A B) s = 0 := by
  obtain ⟨s,hs,hp,hfix,hmem,_⟩ := p.crossing (fun u v => (H.graph u v).mp)
    (strict_return H.interval H.upper H.lower H.relation)
  refine ⟨s, ⟨hs, hfix.symm ▸ hs⟩, hp, hmem, ?_⟩
  simp [ReturnMap.displacement, hfix]

/-- A section selector is injective on geometric orbits, independently
of the chosen periods or time origins of their parametrizations. -/
theorem Chart.injection (H : Chart ε a b c I A B) :
    ∃ σ : {Γ // Orbit ε a b c Γ} → ℝ, Function.Injective σ ∧
      ∀ g, σ g ∈ domain A (halfReturn I A B) I ∧ 0 < σ g ∧ (0,σ g) ∈ g.val ∧
        ReturnMap.displacement (halfReturn I A B) (σ g) = 0 := by
  have exists_hit (g : {Γ // Orbit ε a b c Γ}) := H.representative g.property
  let σ := fun g => Classical.choose (exists_hit g)
  have spec := fun g => Classical.choose_spec (exists_hit g)
  refine ⟨σ, ?_, spec⟩
  intro g h e
  apply Subtype.ext
  have hg : (0,σ g) ∈ g.val := (spec g).2.2.1
  rw [e] at hg
  exact g.property.common h.property hg (spec h).2.2.1

/-- The analytic obligations are restricted to J. All matched peaks
in the larger domain I have to be eligible for this restriction. -/
structure Estimates (I J : Set ℝ) (A B : ℝ → ℝ) (d m : ℝ) where
  interval : J.OrdConnected
  isOpen : IsOpen J
  sub : J ⊆ I
  eligible : ∀ t ∈ I, gap A B t = 0 → t ∈ J
  cutoff : ∀ t ∈ J, Flow.ratioLog (velocity A) (velocity B) t = 0 → d < t
  early : ∀ t ∈ J, d < t → t ≤ m → deriv (Flow.ratioLog (velocity A) (velocity B)) t < 0
  arcs : ∀ t ∈ J, m < t → ArcData d m t (Flow.Z (velocity A) (velocity B) t)
    (deriv (Flow.ratioLog (velocity A) (velocity B)) t)

variable {d m : ℝ}

theorem Estimates.gap_bound (E : Estimates I J A B d m) (hi : Ends I A) (hj : Ends I B)
    {w x y z : ℝ} (r : Count.Four (gap A B) I w x y z) : False := by
  have hw := E.eligible w r.abc.ab.lo r.abc.ab.za
  have hx := E.eligible x r.abc.bc.lo r.abc.bc.za
  have hy := E.eligible y r.bcd.bc.lo r.bcd.bc.za
  have hz := E.eligible z r.bcd.bc.hi r.bcd.bc.zb
  have ab : Count.Two (gap A B) J w x := {r.abc.ab with lo := hw, hi := hx}
  have bc : Count.Two (gap A B) J x y := {r.abc.bc with lo := hx, hi := hy}
  have cd : Count.Two (gap A B) J y z := {r.bcd.bc with lo := hy, hi := hz}
  have h : Count.Four (gap A B) J w x y z :=
    ⟨⟨ab,bc,r.abc.thrice⟩, ⟨bc,cd,r.bcd.thrice⟩, r.four⟩
  exact bound_from_arc_data E.interval E.isOpen
    (fun _ ht => (gap_deriv hi hj (E.sub ht)).continuousAt.continuousWithinAt)
    (fun _ ht => hi.vel (E.sub ht)) (fun _ ht => hj.vel (E.sub ht))
    (fun _ ht => (gap_deriv hi hj (E.sub ht)).deriv) E.cutoff E.early E.arcs h

theorem Chart.count (H : Chart ε a b c I A B) (E : Estimates I J A B d m)
    {w x y z : ℝ} (r : Count.Four (ReturnMap.displacement (halfReturn I A B))
      (domain A (halfReturn I A B) I) w x y z) : False := by
  obtain ⟨_,_,_,_,roots⟩ :=
    pull_back H.interval H.isOpen H.upper H.lower H.relation r
  exact E.gap_bound H.upper H.lower roots

/-- A conditional joint result. The two remaining inputs are a regular
chart for the actual system and comparison estimates on the eligible set. -/
theorem conditional_orbits (H : Chart ε a b c I A B) (E : Estimates I J A B d m) :
    ∃ σ : {Γ // Orbit ε a b c Γ} → ℝ, Function.Injective σ ∧
      (∀ g, σ g ∈ domain A (halfReturn I A B) I ∧ 0 < σ g ∧ (0,σ g) ∈ g.val ∧
        ReturnMap.displacement (halfReturn I A B) (σ g) = 0) ∧
      ∀ w x y z, ¬Count.Four (ReturnMap.displacement (halfReturn I A B))
        (domain A (halfReturn I A B) I) w x y z := by
  obtain ⟨σ,hi,hs⟩ := H.injection
  exact ⟨σ,hi,hs, fun _ _ _ _ => H.count E⟩

end
end Septic.Physical
end
