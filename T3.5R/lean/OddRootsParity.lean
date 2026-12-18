import OddRootsCases
import Mathlib.Analysis.Analytic.Order

/-! Multiplicity at a flat crossing. The shape inequality allows a
vanishing third derivative. The explicit degree-eleven force below
realizes a fifth-order crossing of its derivative on the z-axis. -/
open Set Filter Rotor.AnalyticFlow Rotor.OddJet
open scoped Topology ENat
noncomputable section
namespace Rotor.OddRoots

theorem analytic_T (l : Tail) (u : ℝ) : AnalyticAt ℝ (T l) u := by
  induction l with
  | nil => exact analyticAt_const
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    exact (analyticAt_const.mul (analyticAt_id.pow j)).add ih

theorem analytic_P (l : Tail) (a b c u : ℝ) : AnalyticAt ℝ (P l a b c) u :=
  ((((analytic_T l u).add (analyticAt_const.mul (analyticAt_id.pow 2))).add
    (analyticAt_const.mul analyticAt_id)).add analyticAt_const)

variable {f g q : ℝ → ℝ} {u : ℝ}

theorem One.odd_order (H : One f g q u) (ha : AnalyticAt ℝ f u) :
    ∃ n : ℕ, Odd n ∧ analyticOrderAt f u = (n : ℕ∞) := by
  have hfin : analyticOrderAt f u ≠ ⊤ := by
    intro he
    obtain ⟨a,b,⟨hu,hb⟩,ha'⟩ := (analyticOrderAt_eq_top.mp he).exists_Ioo_subset
    obtain ⟨x,hx,hx'⟩ := exists_between hb
    exact (H.after x hx).ne' (ha' ⟨hu.trans hx,hx'⟩)
  let n := analyticOrderNatAt f u
  have hn : analyticOrderAt f u = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  obtain ⟨p,hp,hpu,he⟩ := ha.analyticOrderAt_eq_natCast.mp hn
  have hpos : 0 < p u := by
    by_contra! h
    have ev : ∀ᶠ x in 𝓝 u, p x < 0 := hp.continuousAt.eventually (gt_mem_nhds (h.lt_of_ne hpu))
    obtain ⟨a,b,⟨hu,hb⟩,hs⟩ := (he.and ev).exists_Ioo_subset
    obtain ⟨x,hx,hx'⟩ := exists_between hb
    obtain ⟨hex,hpx⟩ := hs (show x ∈ Ioo a b from ⟨hu.trans hx,hx'⟩)
    have hfx := H.after x hx
    rw [hex,smul_eq_mul] at hfx
    exact hfx.not_ge (mul_nonpos_of_nonneg_of_nonpos (pow_pos (sub_pos.mpr hx) n).le hpx.le)
  refine ⟨n,?_,hn⟩
  rcases Nat.even_or_odd n with ⟨k,hk⟩|hodd
  · have ev : ∀ᶠ x in 𝓝 u, 0 < p x := hp.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨a,b,⟨hu,hb⟩,hs⟩ := (he.and ev).exists_Ioo_subset
    obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hu H.pos)
    obtain ⟨hax,hx₀⟩ := max_lt_iff.mp hx
    obtain ⟨hex,hpx⟩ := hs (show x ∈ Ioo a b from ⟨hax,hx'.trans hb⟩)
    have hfx := H.before x ⟨hx₀,hx'⟩
    rw [hex,smul_eq_mul,hk,pow_add] at hfx
    exact (hfx.not_ge (mul_nonneg (mul_self_nonneg _) hpx.le)).elim
  · exact hodd

theorem One.flat_order (H : One f g q u) (ha : AnalyticAt ℝ f u)
    (hd : HasDerivAt f 0 u) :
    ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ analyticOrderAt f u = (n : ℕ∞) := by
  obtain ⟨n,ho,hn⟩ := H.odd_order ha
  have hne : n ≠ 1 := by
    intro he
    obtain ⟨p,hp,hpu,heq⟩ := ha.analyticOrderAt_eq_natCast.mp hn
    have h := ((hasDerivAt_id' u).sub_const u).mul hp.differentiableAt.hasDerivAt
    simp only [one_mul,sub_self,zero_mul,add_zero] at h
    have h' : HasDerivAt f (p u) u := h.congr_of_eventuallyEq
      (heq.mono fun x hx => by simpa only [Pi.mul_apply,he,pow_one,smul_eq_mul] using hx)
    exact hpu (h'.unique hd)
  refine ⟨n,?_,ho,hn⟩
  obtain ⟨k,hk⟩ := ho
  omega

theorem simple_order {l : Tail} {a b c : ℝ} (h : ∀ z > 0, 0 ≤ P₃ l z)
    (hu : 0 < u) (hf : P l a b c u = 0) (hg : P₁ l a b u ≠ 0) :
    analyticOrderAt (P l a b c) u = 1 := by
  apply (analytic_P _ _ _ _ _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf
  rw [((profile_jet l a b c h).dP u hu).deriv]
  exact hg

theorem contact_order {l : Tail} {a b c : ℝ} (h : ∀ z > 0, 0 ≤ P₃ l z)
    (hu : 0 < u) (hf : P l a b c u = 0) (hg : P₁ l a b u = 0) (hq : P₂ l a u ≠ 0) :
    analyticOrderAt (P l a b c) u = 2 := by
  have J := profile_jet l a b c h
  have he : deriv (P l a b c) =ᶠ[𝓝 u] P₁ l a b :=
    (lt_mem_nhds hu).mono (fun x hx => (J.dP x hx).deriv)
  have hz := he.eq_of_nhds.trans hg
  have hs : deriv (deriv (P l a b c)) u ≠ 0 := by
    rw [he.deriv_eq,(J.dp u hu).deriv]
    exact hq
  have ha := analytic_P l a b c u
  have h₁ := ha.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hs
  have ho : analyticOrderAt (deriv (P l a b c)) u + 1 = analyticOrderAt (P l a b c) u := by
    simpa [hf] using ha.analyticOrderAt_deriv_add_one
  rw [← ho,h₁]
  norm_num

/-- No bound of three on the order of a single crossing is imposed. -/
theorem flat_crossing {l : Tail} {a b c : ℝ}
    (H : One (P l a b c) (P₁ l a b) (P₂ l a) u) (h : ∀ z > 0, 0 ≤ P₃ l z)
    (hd : P₁ l a b u = 0) :
    ∃ n : ℕ, 3 ≤ n ∧ Odd n ∧ analyticOrderAt (P l a b c) u = (n : ℕ∞) := by
  have h' := (profile_jet l a b c h).dP u H.pos
  rw [hd] at h'
  exact H.flat_order (analytic_P _ _ _ _ _) h'

theorem fifth_identity (z : ℝ) : P exampleTail (-2) (5/3) (-1) z = (z-1)^5 := by
  rw [P,mixed_T]
  ring

theorem fifth_example :
    High exampleTail ∧ poly exampleTail ≠ 0 ∧ (∀ z > 0, 0 ≤ P₃ exampleTail z) ∧
    One (P exampleTail (-2) (5/3) (-1)) (P₁ exampleTail (-2) (5/3)) (P₂ exampleTail (-2)) 1 ∧
    P₁ exampleTail (-2) (5/3) 1 = 0 ∧ P₂ exampleTail (-2) 1 = 0 ∧
    analyticOrderAt (P exampleTail (-2) (5/3) (-1)) 1 = 5 := by
  have hl : High exampleTail := by
    intro jd hj
    simp only [exampleTail,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> decide
  have hn : poly exampleTail ≠ 0 := by
    apply leading_witness (by norm_num)
    intro jd hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> decide
  have h : ∀ z > 0, 0 ≤ P₃ exampleTail z := fun z _ => by rw [mixed_third]; positivity
  have D := profile hl hn h (-2) (5/3) (-1) (by norm_num)
  have H := D.one (u := 1) zero_lt_one (by rw [fifth_identity]; norm_num)
    (fun x hx => by rw [fifth_identity]; exact (by decide : Odd 5).pow_neg (sub_neg.mpr hx.2))
    (fun x hx => by rw [fifth_identity]; exact pow_pos (sub_pos.mpr hx) _)
  have h₁ : P₁ exampleTail (-2) (5/3) 1 = 0 := by
    have hp : P exampleTail (-2) (5/3) (-1) = fun z => (z-1)^5 := funext fifth_identity
    have hd := D.jet.dP 1 zero_lt_one
    rw [hp] at hd
    have he := hd.unique (((hasDerivAt_id' (1:ℝ)).sub_const 1).pow 5)
    norm_num at he
    exact he
  refine ⟨hl,hn,h,H,h₁,(H.slope.resolve_left h₁.symm.not_lt).2,?_⟩
  change analyticOrderAt _ _ = ((5:ℕ) : ℕ∞)
  apply (analytic_P _ _ _ _ _).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun _ => 1,analyticAt_const,one_ne_zero,Eventually.of_forall ?_⟩
  intro x
  rw [fifth_identity,smul_eq_mul,mul_one]

end Rotor.OddRoots
end
