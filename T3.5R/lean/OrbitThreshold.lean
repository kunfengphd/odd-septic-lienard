import MainBound
import ScaleOrbit

/-!
T3. Results for the original differential equation, with no assumptions on
smooth dependence on parameters. The upper cut is expressed by an order
property so that no convention for the supremum of the empty set is needed.
-/
namespace Septic.Fold
open Septic.Physical Set
noncomputable section

variable {ε a b c x y q : ℝ}

/-- A nonsimple periodic point at nonnegative offset is exactly double
and is the only first-return zero. -/
theorem only_double (hε : 0 < ε) (hc : 0 ≤ c) (hx : x ∈ returnZeros ε a b c)
    (hd : deriv (ReturnMap.displacement (nextHit ε a b c)) x = 0) :
    deriv (deriv (ReturnMap.displacement (nextHit ε a b c))) x ≠ 0 ∧
    ∀ y ∈ returnZeros ε a b c, y = x := by
  have h := upper_two a b hε hc
  have p : Count.Two (ReturnMap.displacement (nextHit ε a b c))
      (returnDomain ε a b c) x x := ⟨hx.1,hx.1,le_rfl,hx.2,hx.2,fun _ => hd⟩
  constructor
  · intro d
    exact h x x x ⟨p,p,fun _ => d⟩
  · intro y hy
    rcases lt_trichotomy y x with hlt | he | hgt
    · exact (h y x x ⟨⟨hy.1,hx.1,hlt.le,hy.2,hx.2,fun e => (hlt.ne e).elim⟩,
        p,fun e => (hlt.ne e).elim⟩).elim
    · exact he
    · exact (h x x y ⟨p,⟨hx.1,hy.1,hgt.le,hx.2,hy.2,fun e => (hgt.ne e).elim⟩,
        fun e => (hgt.ne e).elim⟩).elim

/-- The set of offsets exhibiting exactly two distinct orbit images. -/
def pairSet (ε a b : ℝ) : Set ℝ :=
  {d | 0 < d ∧ {Γ | Orbit ε a b d Γ}.encard = 2}

theorem pair_scale (hq : 0 < q) :
    q^6*c ∈ pairSet ε (q^2*a) (q^4*b) ↔ c ∈ pairSet (ε*q^6) a b := by
  have hq6 : 0 < q^6 := pow_pos hq _
  change 0 < q^6*c ∧ _ ↔ 0 < c ∧ _
  rw [← Scale.orbit_eq (δ := ε*q^6) (ε := ε) a b c hq rfl, mul_pos_iff_of_pos_left hq6]

/-- A positive upper cut, characterized by the full open sublevel set. -/
def IsCut (ε a b C : ℝ) : Prop := 0 < C ∧ pairSet ε a b = Ioo 0 C

theorem cut_unique {u v : ℝ} (hu : IsCut ε a b u) (hv : IsCut ε a b v) : u = v := by
  have h := hu.2.symm.trans hv.2
  rcases lt_trichotomy u v with hlt | he | hgt
  · have hh : u ∈ Ioo 0 v := ⟨hu.1,hlt⟩
    rw [← h] at hh
    exact (lt_irrefl _ hh.2).elim
  · exact he
  · have hh : v ∈ Ioo 0 u := ⟨hv.1,hgt⟩
    rw [h] at hh
    exact (lt_irrefl _ hh.2).elim

theorem cut_scale (hq : 0 < q) {C : ℝ} (h : IsCut (ε*q^6) a b C) :
    IsCut ε (q^2*a) (q^4*b) (q^6*C) := by
  have hq6 : 0 < q^6 := pow_pos hq _
  refine ⟨mul_pos hq6 h.1,?_⟩
  ext d
  obtain ⟨c,rfl⟩ : ∃ c, d = q^6*c := ⟨d/q^6, (mul_div_cancel₀ _ hq6.ne').symm⟩
  rw [pair_scale hq,h.2,mem_Ioo,mem_Ioo,mul_pos_iff_of_pos_left hq6,
      mul_lt_mul_iff_right₀ hq6]

end
end Septic.Fold
#print axioms Septic.Fold.only_double
#print axioms Septic.Fold.pair_scale
#print axioms Septic.Fold.cut_unique
#print axioms Septic.Fold.cut_scale
