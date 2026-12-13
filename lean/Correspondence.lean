module
public import OrbitBound
public import Closing
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sort

@[expose] public section
/-!
# A bijection, with multiplicities, conditional on the half-arc chart

The bound uses extended cardinality, so an infinite set cannot satisfy it.
The comparison assumptions are needed for the bound but not the bijection.
-/
namespace Septic.Physical
open Set Septic.Section
open scoped Topology
noncomputable section
variable {ε a b c d m : ℝ} {I J : Set ℝ} {A B : ℝ → ℝ}

def zeros (I : Set ℝ) (A B : ℝ → ℝ) :=
  {s ∈ domain A (halfReturn I A B) I | ReturnMap.displacement (halfReturn I A B) s = 0}

theorem Chart.closed_hit (H : Chart ε a b c I A B) {s : ℝ} (hs : s ∈ zeros I A B) :
    0 < s ∧ ∃ Γ, Orbit ε a b c Γ ∧ (0,s) ∈ Γ ∧ (0,-s) ∈ Γ ∧
      ∀ v, (0,v) ∈ Γ → v = s ∨ v = -s := by
  obtain ⟨t,ht,rfl⟩ := hs.1.1
  have hm := strict_return H.interval H.upper H.lower H.relation
  have h₂ := hs.1.2
  rw [H.relation t ht] at h₂
  have e := ReturnMap.matched_on (A := A) (B := B) (t := t) hm hs.1.1 h₂
    (H.relation t ht) hs.2
  exact ⟨H.upper.pos t ht, ((H.cover (A t) (A t)).mpr ⟨t, ht, rfl, e.symm⟩).close_section⟩

theorem Chart.bijection (H : Chart ε a b c I A B) :
    ∃ f : {Γ // Orbit ε a b c Γ} ≃ ↥(zeros I A B),
      ∀ g, (0,(f g).val) ∈ g.val ∧ ∀ v, 0 < v → (0,v) ∈ g.val → v = (f g).val := by
  obtain ⟨σ, hi, hp⟩ := H.injection
  let τ : {Γ // Orbit ε a b c Γ} → ↥(zeros I A B) :=
    fun g => ⟨σ g, (hp g).1, (hp g).2.2.2⟩
  have unique (g : {Γ // Orbit ε a b c Γ}) (v : ℝ) (hv : 0 < v) (h : (0,v) ∈ g.val) :
      v = σ g := by
    obtain ⟨hs, Γ, hΓ, hhit, _, only⟩ := H.closed_hit (τ g).property
    have he := g.property.common hΓ (hp g).2.2.1 hhit
    rw [he] at h
    exact (only v h).resolve_right (by linarith)
  have inj : Function.Injective τ := fun _ _ e => hi (congrArg Subtype.val e)
  have sur : Function.Surjective τ := by
    intro s
    obtain ⟨hs, Γ, hΓ, hhit, _, _⟩ := H.closed_hit s.property
    exact ⟨⟨Γ,hΓ⟩, Subtype.ext (unique ⟨Γ,hΓ⟩ s.val hs hhit).symm⟩
  exact ⟨Equiv.ofBijective τ ⟨inj,sur⟩, fun g => ⟨(hp g).2.2.1, unique g⟩⟩

/-- Order matching at the unique positive hit. The third derivative
test also detects all roots of order at least four. -/
theorem Chart.order (H : Chart ε a b c I A B) {s : ℝ} (hs : s ∈ zeros I A B) :
    ∃! t, t ∈ I ∧ A t = s ∧ B t = s ∧
      ReturnMap.SameOrder (ReturnMap.displacement (halfReturn I A B)) s (gap A B) t := by
  obtain ⟨t,ht,rfl⟩ := hs.1.1
  have h₂ := hs.1.2
  rw [H.relation t ht] at h₂
  have e := ReturnMap.matched_of_image (H.upper.strict H.interval)
    (H.lower.strict H.interval) H.relation ht h₂ hs.2
  refine ⟨t, ⟨ht,rfl,e.symm,?_⟩, fun y hy =>
    (H.upper.strict H.interval).injOn hy.1 ht hy.2.1⟩
  exact ReturnMap.return_order_on H.isOpen H.interval H.upper.reg H.lower.reg
    H.upper.inc H.lower.inc H.relation ht (H.upper.pos t ht) h₂ hs.2 Filter.EventuallyEq.rfl

theorem Chart.distinct (H : Chart ε a b c I A B) (E : Estimates I J A B d m) :
    {Γ | Orbit ε a b c Γ}.encard ≤ 3 := by
  obtain ⟨f,_⟩ := H.bijection
  rw [Set.encard_congr (s := {Γ | Orbit ε a b c Γ}) (t := zeros I A B) f]
  by_contra! h
  have h4 : ((4 : ℕ) : ℕ∞) ≤ (zeros I A B).encard := by
    exact (show (3 : ℕ∞) + 1 ≤ (zeros I A B).encard from Order.add_one_le_of_lt h)
  obtain ⟨s,hs,hc⟩ := Set.exists_subset_encard_eq h4
  have hf := Set.finite_of_encard_le_coe hc.le
  rw [hf.encard_eq_coe_toFinset_card] at hc
  have hcard : hf.toFinset.card = 4 := by exact_mod_cast hc
  let g := hf.toFinset.orderEmbOfFin hcard
  have mem (i : Fin 4) : g i ∈ zeros I A B :=
    hs (hf.mem_toFinset.mp (hf.toFinset.orderEmbOfFin_mem hcard i))
  have pair (i j : Fin 4) (hij : i < j) :
      Count.Two (ReturnMap.displacement (halfReturn I A B)) (domain A (halfReturn I A B) I)
        (g i) (g j) :=
    ⟨(mem i).1, (mem j).1, (g.strictMono hij).le, (mem i).2, (mem j).2,
      fun he => ((g.strictMono hij).ne he).elim⟩
  apply H.count E (w := g 0) (x := g 1) (y := g 2) (z := g 3)
  exact ⟨⟨pair 0 1 (by decide), pair 1 2 (by decide),
      fun he => ((g.strictMono (show 0 < 2 by decide)).ne he).elim⟩,
    ⟨pair 1 2 (by decide), pair 2 3 (by decide),
      fun he => ((g.strictMono (show 1 < 3 by decide)).ne he).elim⟩,
    fun he => ((g.strictMono (show 0 < 3 by decide)).ne he).elim⟩

end
end Septic.Physical
end
