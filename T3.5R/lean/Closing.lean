module

public import Crossing
public import Uniqueness
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-!
# Closing a matched right arc

Reflecting the finite arc through the origin and translating time by its
duration gives an antiperiodic extension. At a join the two derivatives
agree because both are values of the same autonomous vector field at the
common endpoint. No global existence hypothesis is involved.
-/

open Set Filter
open scoped Topology

namespace Septic.Physical

noncomputable section

variable {ε a b c l r s p u : ℝ} {x y X Y : ℝ → ℝ}

/-- Antiperiodic continuation of scalar data on one half-period. -/
def alternate (hp : 0 < p) (l : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (toIcoDiv hp l t) * x (toIcoMod hp l t)

theorem alternate_anti (hp : 0 < p) (l : ℝ) (x : ℝ → ℝ) :
    Function.Antiperiodic (alternate hp l x) p := by
  intro t
  unfold alternate
  rw [toIcoDiv_add_right, toIcoMod_add_right, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

theorem alternate_on (hp : 0 < p) (h : x (l + p) = -x l) :
    EqOn (alternate hp l x) x (Icc l (l + p)) := by
  have H : EqOn (alternate hp l x) x (Ico l (l + p)) := by
    intro t ht
    have d : toIcoDiv hp l t = 0 := (toIcoDiv_eq_iff hp).mpr (by simpa using ht)
    unfold alternate
    rw [d, zpow_zero, one_mul, (toIcoMod_eq_self hp).mpr ht]
  intro t ht
  rcases ht.2.eq_or_lt with e | k
  · rw [e, alternate_anti hp l x l, H (left_mem_Ico.mpr (lt_add_of_pos_right l hp)), h]
  · exact H ⟨ht.1, k⟩

theorem SolvesAt.shift (h : SolvesAt ε a b c x y (s + p)) :
    SolvesAt ε a b c (fun t => x (t + p)) (fun t => y (t + p)) s := by
  have d := (hasDerivAt_id' s).add_const p
  have h₁ := h.dx.comp s d
  have h₂ := h.dy.comp s d
  rw [mul_one] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem SolvesAt.anti_shift (h : SolvesAt ε a b c X Y (s + p))
    (hx : Function.Antiperiodic X p) (hy : Function.Antiperiodic Y p) :
    SolvesAt ε a b c X Y s := by
  have d := h.shift.central
  have ex : (fun t => -X (t + p)) = X := funext fun t => by rw [hx t, neg_neg]
  have ey : (fun t => -Y (t + p)) = Y := funext fun t => by rw [hy t, neg_neg]
  rwa [ex, ey] at d

/-- The statement that the extended curve solves the equation is itself
periodic with the shorter period p. -/
theorem solves_periodic (hx : Function.Antiperiodic X p) (hy : Function.Antiperiodic Y p) :
    Function.Periodic (fun t => SolvesAt ε a b c X Y t) p := by
  intro t
  apply propext
  constructor
  · exact fun h => h.anti_shift hx hy
  · intro h
    apply SolvesAt.anti_shift (s := t + p) (p := -p) _ hx.neg hy.neg
    rwa [add_neg_cancel_right]

theorem within_vector {S : Set ℝ} (h : SolvesAt ε a b c x y s)
    (hx : EqOn X x S) (hy : EqOn Y y S) (hs : s ∈ S) :
    HasDerivWithinAt (fun t => (X t, Y t)) (field ε a b c (X s, Y s)) S s := by
  rw [hx hs, hy hs]
  exact h.vector.hasDerivWithinAt.congr_of_mem (fun t ht => Prod.ext (hx ht) (hy ht)) hs

theorem solve_at_join (hp : 0 < p) (hx : Function.Antiperiodic X p)
    (hy : Function.Antiperiodic Y p) (ex : EqOn X x (Icc l (l + p)))
    (ey : EqOn Y y (Icc l (l + p))) (h₀ : SolvesAt ε a b c x y l)
    (h₁ : SolvesAt ε a b c x y (l + p)) : SolvesAt ε a b c X Y l := by
  have left : ∀ {f g : ℝ → ℝ}, Function.Antiperiodic f p →
      EqOn f g (Icc l (l + p)) → EqOn f (fun t => -g (t + p)) (Icc (l - p) l) := by
    intro f g h e t ht
    have m : t + p ∈ Icc l (l + p) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change f t = -g (t + p)
    rw [← e m, h t, neg_neg]
  have L := within_vector h₁.shift.central (left hx ex) (left hy ey)
    (show l ∈ Icc (l - p) l from ⟨by linarith, le_rfl⟩)
  have R := within_vector h₀ ex ey (show l ∈ Icc l (l + p) from ⟨le_rfl, by linarith⟩)
  have d := L.union R
  rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at d
  exact solvesAt_of_vector (d.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith)))

theorem extended_solution (hp : 0 < p) (hx : Function.Antiperiodic X p)
    (hy : Function.Antiperiodic Y p) (ex : EqOn X x (Icc l (l + p)))
    (ey : EqOn Y y (Icc l (l + p))) (h : ∀ t ∈ Icc l (l + p), SolvesAt ε a b c x y t) :
    ∀ t, SolvesAt ε a b c X Y t := by
  intro t
  obtain ⟨s, hs, he⟩ := (solves_periodic (ε := ε) (a := a) (b := b) (c := c) hx hy).exists_mem_Ico hp t l
  rw [he]
  rcases hs.1.eq_or_lt with e | lt
  · rw [← e]
    exact solve_at_join hp hx hy ex ey (h l ⟨le_rfl, by linarith⟩)
      (h (l + p) ⟨by linarith, le_rfl⟩)
  · have m := Ico_subset_Icc_self hs
    exact solvesAt_of_vector ((within_vector (h s m) ex ey m).hasDerivAt (Icc_mem_nhds lt hs.2))

/-- The zeros in the continued first coordinate occur precisely at
integer translates of the initial time by a half-period. -/
theorem alternate_zero_iff (hp : 0 < p) (xl : x l = 0)
    (pos : ∀ t ∈ Ioo l (l + p), 0 < x t) (t : ℝ) :
    alternate hp l x t = 0 ↔ ∃ n : ℤ, t = l + n • p := by
  have h0 : (-1 : ℝ) ^ (toIcoDiv hp l t) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have m := toIcoMod_mem_Ico hp l t
  unfold alternate
  rw [mul_eq_zero, or_iff_right h0]
  constructor
  · intro hz
    have e : toIcoMod hp l t = l := by
      rcases m.1.eq_or_lt with e | k
      · exact e.symm
      · exact ((pos _ ⟨k, m.2⟩).ne' hz).elim
    exact ((toIcoMod_eq_iff hp).mp e).2
  · intro h
    have e : toIcoMod hp l t = l := (toIcoMod_eq_iff hp).mpr
      ⟨left_mem_Ico.mpr (lt_add_of_pos_right l hp), h⟩
    rw [e, xl]

/-- A finite matched right excursion closes to a nonconstant periodic
solution, containing both original axis points. -/
theorem Right.close_details (h : Right ε a b c u u) :
    ∃ Γ, Orbit ε a b c Γ ∧ (0, u) ∈ Γ ∧ (0, -u) ∈ Γ ∧
      (∀ v, (0, v) ∈ Γ → v = u ∨ v = -u) ∧
      ∃ (X Y : ℝ → ℝ) (l p : ℝ), 0 < p ∧ Function.Antiperiodic X p ∧
        Function.Antiperiodic Y p ∧ (∀ t, SolvesAt ε a b c X Y t) ∧
        Γ = range (fun t => (X t, Y t)) ∧ Y l = u ∧
        (∀ t ∈ Ioo l (l + p), 0 < X t) ∧
        (∀ t ∈ Ioo (l + p) (l + 2 * p), X t < 0) ∧
        ∀ t, X t = 0 ↔ ∃ n : ℤ, t = l + n • p := by
  obtain ⟨x, y, l, r, hlr, ode, xl, yl, xr, yr, pos⟩ := h
  let p := r - l
  have hp : 0 < p := sub_pos.mpr hlr
  have he : l + p = r := by unfold p; ring
  let X := alternate hp l x
  let Y := alternate hp l y
  have hx : Function.Antiperiodic X p := alternate_anti hp l x
  have hy : Function.Antiperiodic Y p := alternate_anti hp l y
  have ex : EqOn X x (Icc l (l + p)) := alternate_on hp (by rw [he, xr, xl, neg_zero])
  have ey : EqOn Y y (Icc l (l + p)) := alternate_on hp (by rw [he, yr, yl])
  have d := extended_solution hp hx hy ex ey
    (show ∀ t ∈ Icc l (l + p), SolvesAt ε a b c x y t by rwa [he])
  rw [he] at ex ey
  have L : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have R : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hlr
  have ne : (X l, Y l) ≠ (X s, Y s) := by
    intro eq
    have k : X l = X s := congrArg Prod.fst eq
    rw [ex L, xl, ex (Ioo_subset_Icc_self hs)] at k
    exact (pos s hs).ne k
  have hits : Function.Periodic (fun t => X t = 0 → Y t = u ∨ Y t = -u) p := by
    intro t
    change (X (t + p) = 0 → Y (t + p) = u ∨ Y (t + p) = -u) =
      (X t = 0 → Y t = u ∨ Y t = -u)
    rw [hx t, hy t, neg_eq_zero, neg_inj, neg_eq_iff_eq_neg, or_comm]
  have hpos : ∀ t ∈ Ioo l (l + p), 0 < X t := by
    rw [he]
    intro t ht
    rw [ex (Ioo_subset_Icc_self ht)]
    exact pos t ht
  have hneg : ∀ t ∈ Ioo (l + p) (l + 2 * p), X t < 0 := by
    intro t ht
    have m : t - p ∈ Ioo l (l + p) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h₀ := hx (t - p)
    rw [sub_add_cancel] at h₀
    rw [h₀]
    exact neg_lt_zero.mpr (hpos _ m)
  have hzeros : ∀ t, X t = 0 ↔ ∃ n : ℤ, t = l + n • p :=
    alternate_zero_iff hp xl (by rwa [he])
  refine ⟨range (fun t => (X t, Y t)),
    ⟨X, Y, 2 * p, mul_pos two_pos hp, hx.periodic_two_mul, hy.periodic_two_mul,
      d, ⟨l, s, ne⟩, rfl⟩,
    ⟨l, Prod.ext ((ex L).trans xl) ((ey L).trans yl)⟩,
    ⟨r, Prod.ext ((ex R).trans xr) ((ey R).trans yr)⟩, ?_,
    ⟨X, Y, l, p, hp, hx, hy, d, rfl, (ey L).trans yl, hpos, hneg, hzeros⟩⟩
  rintro v ⟨t, ht⟩
  have hv : Y t = v := congrArg Prod.snd ht
  have hz : X t = 0 := congrArg Prod.fst ht
  obtain ⟨w, hw, eq⟩ := hits.exists_mem_Ico hp t l
  rw [he] at hw
  have hw' : X w = 0 → Y w = u ∨ Y w = -u := by
    intro z
    rcases hw.1.eq_or_lt with e | hlt
    · exact Or.inl (by rw [← e, ey L, yl])
    · rw [ex (Ico_subset_Icc_self hw)] at z
      exact ((pos w ⟨hlt, hw.2⟩).ne' z).elim
  rw [← hv]
  exact (eq.mpr hw') hz

theorem Right.close_section (h : Right ε a b c u u) :
    ∃ Γ, Orbit ε a b c Γ ∧ (0, u) ∈ Γ ∧ (0, -u) ∈ Γ ∧
      ∀ v, (0, v) ∈ Γ → v = u ∨ v = -u := by
  obtain ⟨Γ, hΓ, hu, hv, hits, _⟩ := h.close_details
  exact ⟨Γ, hΓ, hu, hv, hits⟩

theorem Right.close (h : Right ε a b c u u) :
    ∃ Γ, Orbit ε a b c Γ ∧ (0, u) ∈ Γ ∧ (0, -u) ∈ Γ := by
  obtain ⟨Γ, hΓ, hu, hv, _⟩ := h.close_section
  exact ⟨Γ, hΓ, hu, hv⟩

end

end Septic.Physical
