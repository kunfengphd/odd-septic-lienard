import Mathlib.Dynamics.OmegaLimit

open Set Filter
open scoped Topology

namespace Rotor.LimitSet
variable {X : Type*} [TopologicalSpace X] {P : X → X} {B C : Set X}

/-- The limit set of a family of forward orbits under a single map. -/
def limit (P : X → X) (B : Set X) : Set X := omegaLimit atTop (fun n : ℕ => P^[n]) B

/-- The same late time works for every starting point in B. -/
def Attracts (P : X → X) (B K : Set X) : Prop :=
  ∀ U, IsOpen U → K ⊆ U → ∀ᶠ n : ℕ in atTop, MapsTo P^[n] B U

/-- Any eventual closed constraint survives on the entire limit set. -/
theorem limit_subset_closed (hC : IsClosed C)
    (ht : ∀ᶠ n : ℕ in atTop, MapsTo P^[n] B C) : limit P B ⊆ C :=
  (omegaLimit_subset_closure_image2 atTop (fun n : ℕ => P^[n]) B
    (u := {n | MapsTo P^[n] B C}) ht).trans
      (closure_minimal (image2_subset_iff.mpr (fun _ h => h)) hC)

/-- The forward inclusion uses only continuity. -/
theorem forward_limit (hP : Continuous P) : P '' limit P B ⊆ limit P B := by
  apply image_subset_iff.mpr
  intro x hx
  change P x ∈ ⋂ u ∈ (atTop : Filter ℕ), closure (image2 (fun n : ℕ => P^[n]) u B)
  apply mem_iInter₂.mpr
  intro u hu
  have hev : ∀ᶠ n : ℕ in atTop, MapsTo P^[n] B
      (P ⁻¹' closure (image2 (fun k : ℕ => P^[k]) u B)) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually_mem hu] with n hn
    intro y hy
    change P (P^[n] y) ∈ closure (image2 (fun k : ℕ => P^[k]) u B)
    rw [← Function.iterate_succ_apply' P n y]
    exact subset_closure (mem_image2_of_mem hn hy)
  exact limit_subset_closed (isClosed_closure.preimage hP) hev hx

variable [T2Space X]

/-- Compact absorption gives nonemptiness, compactness, and uniform attraction
in the sense of arbitrary open neighbourhoods of the limiting family. -/
theorem compact_attracting_limit (hB : B.Nonempty) (hC : IsCompact C)
    (ht : ∀ᶠ n : ℕ in atTop, MapsTo P^[n] B C) :
    (limit P B).Nonempty ∧ IsCompact (limit P B) ∧ Attracts P B (limit P B) := by
  refine ⟨?_, ?_, ?_⟩
  · apply nonempty_omegaLimit_of_isCompact_absorbing atTop (fun n : ℕ => P^[n]) B hC _ hB
    exact ⟨{n | MapsTo P^[n] B C}, ht,
      closure_minimal (image2_subset_iff.mpr (fun _ h => h)) hC.isClosed⟩
  · exact hC.of_isClosed_subset (isClosed_omegaLimit _ _ _) (limit_subset_closed hC.isClosed ht)
  · intro U hU hKU
    exact eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
      atTop (fun n : ℕ => P^[n]) B hC ht hU hKU

/-- A point outside the compact image has an open neighbourhood avoided by
all sufficiently late successors. No inverse of P is assumed. -/
theorem invariant_limit (hP : Continuous P) (hK : IsCompact (limit P B))
    (ha : Attracts P B (limit P B)) : P '' limit P B = limit P B := by
  refine Subset.antisymm (forward_limit hP) ?_
  intro x hx
  by_contra hn
  obtain ⟨U,V,hU,hV,hKU,hxV,hdis⟩ := (hK.image hP).separation_of_notMem hn
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ha _ (hU.preimage hP) (image_subset_iff.mp hKU))
  have he : ∀ᶠ n : ℕ in atTop, MapsTo P^[n] B (closure U) := by
    apply eventually_atTop.mpr
    refine ⟨m+1, ?_⟩
    rintro (_ | n) hn'
    · exact False.elim (Nat.not_succ_le_zero _ hn')
    · intro y hy
      rw [Function.iterate_succ_apply']
      exact subset_closure (hm n (Nat.le_of_succ_le_succ hn') hy)
  exact disjoint_left.mp (hdis.closure_left hV) (limit_subset_closed isClosed_closure he hx) hxV

/-- A nonempty family with relatively compact forward orbit has a compact
invariant limit set attracting that whole family uniformly. -/
theorem precompact_limit (hP : Continuous P) (hB : B.Nonempty)
    (hpre : IsCompact (closure (image2 (fun n : ℕ => P^[n]) univ B))) :
    (limit P B).Nonempty ∧ IsCompact (limit P B) ∧
    P '' limit P B = limit P B ∧ Attracts P B (limit P B) := by
  have ht : ∀ᶠ n : ℕ in atTop, MapsTo P^[n] B
      (closure (image2 (fun n : ℕ => P^[n]) univ B)) :=
    Eventually.of_forall fun n _ hy => subset_closure
      (mem_image2_of_mem (mem_univ n) hy)
  obtain ⟨hn,hc,ha⟩ := compact_attracting_limit hB hpre ht
  exact ⟨hn, hc, invariant_limit hP hc ha, ha⟩

variable {Y : Type*} [TopologicalSpace Y] {F : X → Y} {I J : Set Y} {A : Set X}

omit [T2Space X] in
/-- The observable is evaluated at one fixed phase. -/
theorem observable_limit (hF : Continuous F) (hI : IsClosed I)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ B, F (P^[n] x) ∈ I) :
    MapsTo F (limit P B) I :=
  limit_subset_closed (hI.preimage hF) (P := P) (B := B) h

/-- The abstract implication of R2 for any two nonempty families, including
open balls, and arbitrary disjoint closed sets of observable values. -/
theorem two_responses (hP : Continuous P) (hA : A.Nonempty) (hB : B.Nonempty)
    (hpreA : IsCompact (closure (image2 (fun n : ℕ => P^[n]) univ A)))
    (hpreB : IsCompact (closure (image2 (fun n : ℕ => P^[n]) univ B)))
    (hF : Continuous F) (hI : IsClosed I) (hJ : IsClosed J) (hd : Disjoint I J)
    (hlo : ∀ᶠ n : ℕ in atTop, ∀ x ∈ A, F (P^[n] x) ∈ I)
    (hhi : ∀ᶠ n : ℕ in atTop, ∀ x ∈ B, F (P^[n] x) ∈ J) :
    (limit P A).Nonempty ∧ (limit P B).Nonempty ∧
    IsCompact (limit P A) ∧ IsCompact (limit P B) ∧
    P '' limit P A = limit P A ∧ P '' limit P B = limit P B ∧
    Attracts P A (limit P A) ∧ Attracts P B (limit P B) ∧
    MapsTo F (limit P A) I ∧ MapsTo F (limit P B) J ∧
    Disjoint (limit P A) (limit P B) ∧ SeparatedNhds (limit P A) (limit P B) := by
  obtain ⟨an,ac,ai,aa⟩ := precompact_limit hP hA hpreA
  obtain ⟨bn,bc,bi,ba⟩ := precompact_limit hP hB hpreB
  have al := observable_limit hF hI hlo
  have bh := observable_limit hF hJ hhi
  have hsep : Disjoint (limit P A) (limit P B) :=
    disjoint_left.mpr (fun _ ha hb => disjoint_left.mp hd (al ha) (bh hb))
  exact ⟨an,bn,ac,bc,ai,bi,aa,ba,al,bh,hsep,SeparatedNhds.of_isCompact_isCompact ac bc hsep⟩

#print axioms two_responses

end Rotor.LimitSet
