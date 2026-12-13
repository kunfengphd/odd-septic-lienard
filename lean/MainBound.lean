module
public import Joining
public import FlowBundle

@[expose] public section
/-!
# Upper bounds for the odd septic Liénard system

There are no auxiliary analytic hypotheses in the theorems below.
Orbit images are counted without a prior isolation hypothesis. The
multiplicity is tested on the positive y-axis by the second iterate
of the half-map. Sharpness is a separate existence problem.
-/

open Set
namespace Septic
open Physical Axis
noncomputable section
variable {ε a b c t x : ℝ}

theorem Axis.all_panels (ht : t ∈ heights ε a b c) : panelsAt ε a b c t := by
  obtain ⟨X,Y,L,R,H⟩ := bundle ht
  have h : Moving ε a b c X Y L R t := ⟨H.exc,H.lc,H.rc,H.xc,H.yc⟩
  exact h.panels

theorem upper_three (a b c : ℝ) (hε : 0 < ε) : BoundThree ε a b c :=
  general_count hε (fun _ h => canonical_extension h) (fun _ h => all_panels h.1)

theorem upper_two (a b : ℝ) (hε : 0 < ε) (hc : 0 ≤ c) : BoundTwo ε a b c :=
  few_count hε (fun _ h => canonical_extension h) (fun _ h => all_panels h.1)
    (Classification.few_of_nonneg hε le_rfl hc)

/-- The count with multiplicities on the actual section. -/
theorem upper_bounds (a b c : ℝ) (hε : 0 < ε) :
    {Γ | Orbit ε a b c Γ}.encard ≤ totalOrder ε a b c ∧
    totalOrder ε a b c ≤ 3 ∧ (0 ≤ c → totalOrder ε a b c ≤ 2) :=
  ⟨orbit_le_total ε a b c,(upper_three a b c hε).total,
    fun hc => (upper_two a b hε hc).total⟩

theorem geometric_bounds (a b c : ℝ) (hε : 0 < ε) :
    {Γ | Orbit ε a b c Γ}.encard ≤ 3 ∧ (0 ≤ c → {Γ | Orbit ε a b c Γ}.encard ≤ 2) := by
  obtain ⟨h,h₃,h₂⟩ := upper_bounds a b c hε
  exact ⟨h.trans h₃,fun hc => h.trans (h₂ hc)⟩

theorem root_order (hε : 0 < ε) (hx : x ∈ returnZeros ε a b c) :
    let D := ReturnMap.displacement (nextHit ε a b c)
    (deriv D x ≠ 0 ∨ deriv (deriv D) x ≠ 0 ∨ deriv (deriv (deriv D)) x ≠ 0) ∧
    ∃! t, t ∈ heights ε a b c ∧ topEnd ε a b c t = x ∧ botEnd ε a b c t = x ∧
      ReturnMap.SameOrder D x (Section.gap (topEnd ε a b c) (botEnd ε a b c)) t ∧
      weight D x = weight (Section.gap (topEnd ε a b c) (botEnd ε a b c)) t := by
  have H := canonical_chart ε a b c
  refine ⟨(upper_three a b c hε).finite_order hx,?_⟩
  obtain ⟨v,hv,rfl,hb⟩ := (H.cover x x).mp (zero_iff_matched.mp hx)
  have h := H.next_order hv hx
  exact ⟨v,⟨hv,rfl,hb,h,h.weight_eq⟩,fun y hy =>
    (H.upper.strict H.interval).injOn hy.1 hv hy.2.1⟩

/-- A nonsimple zero costs at least one extra mark. -/
theorem extra_mark (hx : x ∈ returnZeros ε a b c)
    (hd : deriv (ReturnMap.displacement (nextHit ε a b c)) x = 0) :
    {Γ | Orbit ε a b c Γ}.encard + 1 ≤ totalOrder ε a b c := by
  let M := marks (ReturnMap.displacement (nextHit ε a b c)) (returnDomain ε a b c)
  let j := fun u : ℝ => toLex (u,(0:ℕ))
  let s := j '' returnZeros ε a b c
  let p := toLex (x,(1:ℕ))
  have hi : InjOn j (returnZeros ε a b c) :=
    fun _ _ _ _ h => congrArg (fun k : ℝ ×ₗ ℕ => (ofLex k).1) h
  have eq : s.encard = (returnZeros ε a b c).encard := hi.encard_image
  have hn : p ∉ s := by
    rintro ⟨v,_,he⟩
    have : (0 : ℕ) = 1 := congrArg (fun k : ℝ ×ₗ ℕ => (ofLex k).2) he
    exact zero_ne_one this
  have hs : insert p s ⊆ M := by
    rintro w (e|⟨v,hv,rfl⟩)
    · subst w
      refine ⟨hx.1,?_⟩
      change 1 < weight (ReturnMap.displacement (nextHit ε a b c)) x
      rw [weight,ite_eq_left hx.2,ite_eq_left hd]
      split_ifs <;> decide
    · refine ⟨hv.1,?_⟩
      change 0 < weight (ReturnMap.displacement (nextHit ε a b c)) v
      rw [weight,ite_eq_left hv.2]
      split_ifs <;> decide
  rw [orbit_card,← eq,← Set.encard_insert_of_notMem hn]
  exact Set.encard_le_encard hs

theorem simple_when_sharp {n : ℕ} (h : totalOrder ε a b c ≤ n)
    (h₀ : (n : ℕ∞) ≤ {Γ | Orbit ε a b c Γ}.encard) (hx : x ∈ returnZeros ε a b c) :
    deriv (ReturnMap.displacement (nextHit ε a b c)) x ≠ 0 := by
  intro hd
  have he := (add_le_add_left h₀ 1).trans ((extra_mark hx hd).trans h)
  exact (show (n : ℕ∞) < n + 1 by exact_mod_cast Nat.lt_succ_self n).not_ge he

end
end Septic
end
