module
public import SmallCount
public import Mathlib.Data.Prod.Lex

@[expose] public section
/-!
# Cardinality with multiplicity

A point is marked once for each vanishing test it passes. The fourth
mark is present for every zero whose first three derivatives vanish,
including a flat zero. A bound by three excludes all such points.
-/
namespace Septic
open Set Physical
noncomputable section

def weight (f : ℝ → ℝ) (x : ℝ) : ℕ :=
  if f x = 0 then
    if deriv f x = 0 then
      if deriv (deriv f) x = 0 then
        if deriv (deriv (deriv f)) x = 0 then 4 else 3
      else 2
    else 1
  else 0

variable {f g : ℝ → ℝ} {x y ε a b c : ℝ} {I : Set ℝ}

theorem ReturnMap.SameOrder.weight_eq (h : ReturnMap.SameOrder f x g y) :
    weight f x = weight g y := by
  unfold weight
  by_cases e : f x = 0
  · rw [ite_eq_left e,ite_eq_left (h.zero.mp e)]
    by_cases e₁ : deriv f x = 0
    · rw [ite_eq_left e₁,ite_eq_left ((h.one e).mp e₁)]
      by_cases e₂ : deriv (deriv f) x = 0
      · rw [ite_eq_left e₂,ite_eq_left ((h.two e e₁).mp e₂)]
        simp only [h.three e e₁ e₂]
      rw [ite_eq_right e₂,ite_eq_right (mt (h.two e e₁).mpr e₂)]
    rw [ite_eq_right e₁,ite_eq_right (mt (h.one e).mpr e₁)]
  rw [ite_eq_right e,ite_eq_right (mt h.zero.mpr e)]

def marks (f : ℝ → ℝ) (I : Set ℝ) : Set (ℝ ×ₗ ℕ) :=
  {p | (ofLex p).1 ∈ I ∧ (ofLex p).2 < weight f (ofLex p).1}

namespace Count
variable {p q r s : ℝ ×ₗ ℕ}

theorem marked_root (hp : p ∈ marks f I) : f (ofLex p).1 = 0 := by
  by_contra h
  have h₁ := hp.2
  simp [weight,h] at h₁

theorem marked_pair (hp : p ∈ marks f I) (hq : q ∈ marks f I) (h : p < q) :
    Two f I (ofLex p).1 (ofLex q).1 := by
  obtain ⟨hl,hr⟩ := Prod.Lex.lt_iff'.mp h
  refine ⟨hp.1,hq.1,hl,marked_root hp,marked_root hq,?_⟩
  intro he
  have hn := hr he
  have hu := hq.2
  rw [he]
  by_contra ne
  rw [weight,ite_eq_left (marked_root hq),ite_eq_right ne] at hu
  omega

theorem marked_three (hp : p ∈ marks f I) (hq : q ∈ marks f I) (hr : r ∈ marks f I)
    (h : p < q) (k : q < r) : Three f I (ofLex p).1 (ofLex q).1 (ofLex r).1 := by
  have a := marked_pair hp hq h
  have b := marked_pair hq hr k
  refine ⟨a,b,?_⟩
  intro e
  have ea := a.le.antisymm (b.le.trans e.ge)
  have eb := ea.symm.trans e
  have ha := (Prod.Lex.lt_iff'.mp h).2 ea
  have hb := (Prod.Lex.lt_iff'.mp k).2 eb
  have hd := b.twice eb
  rw [eb] at hd
  have hu := hr.2
  rw [e]
  by_contra ne
  rw [weight,ite_eq_left b.zb,ite_eq_left hd,ite_eq_right ne] at hu
  omega

theorem marked_four (hp : p ∈ marks f I) (hq : q ∈ marks f I) (hr : r ∈ marks f I)
    (hs : s ∈ marks f I) (h : p < q) (k : q < r) (m : r < s) :
    Four f I (ofLex p).1 (ofLex q).1 (ofLex r).1 (ofLex s).1 := by
  have a := marked_three hp hq hr h k
  have b := marked_three hq hr hs k m
  refine ⟨a,b,?_⟩
  intro e
  have ea := a.ab.le.antisymm (b.ab.le.trans (b.bc.le.trans e.ge))
  have eb := b.ab.le.antisymm (b.bc.le.trans (e.ge.trans ea.le))
  have ec := (ea.trans eb).symm.trans e
  have ha := (Prod.Lex.lt_iff'.mp h).2 ea
  have hb := (Prod.Lex.lt_iff'.mp k).2 eb
  have hc := (Prod.Lex.lt_iff'.mp m).2 ec
  have hd := b.bc.twice ec
  have he := b.thrice (eb.trans ec)
  rw [ec] at hd
  rw [eb,ec] at he
  have hu := hs.2
  rw [e]
  by_contra ne
  rw [weight,ite_eq_left b.bc.zb,ite_eq_left hd,ite_eq_left he,ite_eq_right ne] at hu
  omega

theorem choose_marks {n : ℕ} (h : (n : ℕ∞) ≤ (marks f I).encard) :
    ∃ a : Fin n ↪o (ℝ ×ₗ ℕ), ∀ i, a i ∈ marks f I := by
  obtain ⟨s,hs,hc⟩ := Set.exists_subset_encard_eq h
  have hf := Set.finite_of_encard_le_coe hc.le
  rw [hf.encard_eq_coe_toFinset_card] at hc
  have hcard : hf.toFinset.card = n := by exact_mod_cast hc
  exact ⟨hf.toFinset.orderEmbOfFin hcard,
    fun i => hs (hf.mem_toFinset.mp (hf.toFinset.orderEmbOfFin_mem hcard i))⟩

end Count

def totalOrder (ε a b c : ℝ) :=
  (marks (ReturnMap.displacement (nextHit ε a b c)) (returnDomain ε a b c)).encard

theorem BoundThree.total (h : BoundThree ε a b c) : totalOrder ε a b c ≤ 3 := by
  by_contra! hn
  have h₄ : ((4 : ℕ) : ℕ∞) ≤ totalOrder ε a b c :=
    (show (3 : ℕ∞) + 1 ≤ totalOrder ε a b c from Order.add_one_le_of_lt hn)
  unfold totalOrder at h₄
  obtain ⟨p,hp⟩ := Count.choose_marks h₄
  exact h _ _ _ _ (Count.marked_four (hp 0) (hp 1) (hp 2) (hp 3)
    (p.strictMono (by decide)) (p.strictMono (by decide)) (p.strictMono (by decide)))

theorem BoundTwo.total (h : BoundTwo ε a b c) : totalOrder ε a b c ≤ 2 := by
  by_contra! hn
  have h₃ : ((3 : ℕ) : ℕ∞) ≤ totalOrder ε a b c :=
    (show (2 : ℕ∞) + 1 ≤ totalOrder ε a b c from Order.add_one_le_of_lt hn)
  unfold totalOrder at h₃
  obtain ⟨p,hp⟩ := Count.choose_marks h₃
  exact h _ _ _ (Count.marked_three (hp 0) (hp 1) (hp 2)
    (p.strictMono (by decide)) (p.strictMono (by decide)))

theorem orbit_le_total (ε a b c : ℝ) : {Γ | Orbit ε a b c Γ}.encard ≤ totalOrder ε a b c := by
  rw [orbit_card]
  apply Set.encard_le_encard_of_injOn (f := fun x => toLex (x,(0:ℕ)))
  · intro x hx
    exact ⟨hx.1,by
      change 0 < weight (ReturnMap.displacement (nextHit ε a b c)) x
      rw [weight,ite_eq_left hx.2]
      split_ifs <;> decide⟩
  · intro x _ y _ e
    exact congrArg (fun k : ℝ ×ₗ ℕ => (ofLex k).1) e

/-- Even a single root with the first three derivatives zero contradicts
the three-mark bound. -/
theorem BoundThree.finite_order (h : BoundThree ε a b c) (hx : x ∈ returnZeros ε a b c) :
    let D := ReturnMap.displacement (nextHit ε a b c)
    deriv D x ≠ 0 ∨ deriv (deriv D) x ≠ 0 ∨ deriv (deriv (deriv D)) x ≠ 0 := by
  dsimp only
  by_contra! h₀
  have q : Count.Two (ReturnMap.displacement (nextHit ε a b c)) (returnDomain ε a b c) x x :=
    ⟨hx.1,hx.1,le_rfl,hx.2,hx.2,fun _ => h₀.1⟩
  exact h x x x x ⟨⟨q,q,fun _ => h₀.2.1⟩,⟨q,q,fun _ => h₀.2.1⟩,fun _ => h₀.2.2⟩

end
end Septic
end
