import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Rigorous domain of a Taylor step for an autonomous reference arc. -/
open Set
noncomputable section
namespace Rotor.Enclosure

/-- Derivatives need only hold in the open step. -/
structure Arc (x v : ℝ → ℝ) (A : ℝ → ℝ → ℝ) (h : ℝ) : Prop where
  cx : ContinuousOn x (Icc 0 h)
  cv : ContinuousOn v (Icc 0 h)
  dx : ∀ s ∈ Ioo 0 h, HasDerivAt x (v s) s
  dv : ∀ s ∈ Ioo 0 h, HasDerivAt v (A (x s) (v s)) s

variable {x v : ℝ → ℝ} {A : ℝ → ℝ → ℝ} {h : ℝ}

theorem increment {u p : ℝ → ℝ} {t : ℝ} (hc : ContinuousOn u (Icc 0 h))
    (hd : ∀ s ∈ Ioo 0 h, HasDerivAt u (p s) s) (ht : 0 < t) (le : t ≤ h) :
    ∃ s ∈ Ioo 0 t, u t = u 0 + t * p s := by
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope u p ht
    (hc.mono (Icc_subset_Icc_right le))
    (fun r hr => hd r ⟨hr.1, lt_of_lt_of_le hr.2 le⟩)
  rw [sub_zero, eq_div_iff ht.ne'] at e
  exact ⟨s,hs,by linarith⟩

/-- A strict Picard box guards a whole step. The coordinate mean-value
points need not be the same. No a priori enclosure of the true path is used. -/
theorem tube {X V : Set ℝ} (sol : Arc x v A h) (hx : IsOpen X) (hv : IsOpen V)
    (init : x 0 ∈ X ∧ v 0 ∈ V)
    (inside : ∀ t ∈ Icc 0 h, ∀ a ∈ X, ∀ b ∈ V,
      x 0 + t*b ∈ X ∧ v 0 + t*A a b ∈ V) :
    ∀ t ∈ Icc 0 h, x t ∈ X ∧ v t ∈ V := by
  let bad := (Icc 0 h ∩ x ⁻¹' Xᶜ) ∪ (Icc 0 h ∩ v ⁻¹' Vᶜ)
  have closed : IsClosed bad :=
    (sol.cx.preimage_isClosed_of_isClosed isClosed_Icc hx.isClosed_compl).union
      (sol.cv.preimage_isClosed_of_isClosed isClosed_Icc hv.isClosed_compl)
  have sub : bad ⊆ Icc 0 h := union_subset inter_subset_left inter_subset_left
  have neg : ∀ s ∈ Icc 0 h, s ∉ bad → x s ∈ X ∧ v s ∈ V := by
    intro s hs hn
    constructor
    · by_contra H
      exact hn (.inl ⟨hs,H⟩)
    · by_contra H
      exact hn (.inr ⟨hs,H⟩)
  intro s hs
  apply neg s hs
  intro fail
  obtain ⟨t,ht,first⟩ := (isCompact_Icc.of_isClosed_subset closed sub).exists_isLeast ⟨s,fail⟩
  have tt := sub ht
  have pos : 0 < t := by
    refine lt_of_le_of_ne tt.1 ?_
    rintro rfl
    exact ht.elim (fun e => e.2 init.1) (fun e => e.2 init.2)
  have safe : ∀ r ∈ Ioo 0 t, x r ∈ X ∧ v r ∈ V := by
    intro r hr
    exact neg r ⟨hr.1.le,hr.2.le.trans tt.2⟩ (fun e => hr.2.not_ge (first e))
  obtain ⟨r,hr,er⟩ := increment sol.cx sol.dx pos tt.2
  obtain ⟨p,hp,ep⟩ := increment sol.cv sol.dv pos tt.2
  rcases ht with f | f
  · exact f.2 (er.symm ▸ (inside t tt _ (safe r hr).1 _ (safe r hr).2).1)
  · exact f.2 (ep.symm ▸ (inside t tt _ (safe p hp).1 _ (safe p hp).2).2)

/-- Physical corner acceleration in the parametrization of the manuscript. -/
def accel (a b c U X V : ℝ) : ℝ :=
  U - X - 0.015 * (7 * X^6 + 5*a*X^4 + 3*b*X^2 + c) * V

def corner : ℝ → ℝ → ℝ := accel (-6.900625) 10.944931640625 0.04 (-0.007)

theorem corner_range {X V : ℝ} (hx : X ∈ Ioo 2.199 2.201)
    (hv : V ∈ Ioo (-0.04) 0.04) : -2.32 < corner X V ∧ corner X V < -2.09 := by
  rcases hx with ⟨hl,hu⟩
  rcases hv with ⟨vl,vu⟩
  let w := X^2
  have h₁ : 4.835 < w := by unfold w; nlinarith
  have h₂ : w < 4.845 := by unfold w; nlinarith
  let e := 7*w - 5*6.900625
  have e₁ : -0.66 < e := by unfold e; linarith
  have e₂ : e < -0.58 := by unfold e; linarith
  let f := 3*10.944931640625 + w*e
  have f₁ : 29 < f := by unfold f; nlinarith
  have f₂ : f < 31 := by unfold f; nlinarith
  let d := 0.015 * (0.04 + w*f)
  have d₁ : 0 < d := by unfold d; nlinarith
  have d₂ : d < 2.6 := by unfold d; nlinarith
  have ed : corner X V = -0.007-X-d*V := by unfold corner accel d f e w; ring
  rw [ed]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left vl d₁,mul_lt_mul_of_pos_left vu d₁]

theorem corner_tube (sol : Arc x v corner (1/64)) (hx : x 0 = 2.2) (hv : v 0 = 0) :
    ∀ t ∈ Icc (0:ℝ) (1/64), x t ∈ Ioo 2.199 2.201 ∧ v t ∈ Ioo (-0.04) 0.04 := by
  apply tube sol isOpen_Ioo isOpen_Ioo
  · rw [hx,hv]
    norm_num
  intro t ht a ha b hb
  obtain ⟨al,au⟩ := corner_range ha hb
  rw [hx,hv]
  rcases ht with ⟨tl,tu⟩
  rcases hb with ⟨bl,bu⟩
  simp only [mem_Ioo]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [mul_le_mul_of_nonneg_left bl.le tl,
    mul_le_mul_of_nonneg_left bu.le tl, mul_le_mul_of_nonneg_left al.le tl,
    mul_le_mul_of_nonneg_left au.le tl]

theorem first_step (sol : Arc x v corner (1/64)) (hx : x 0 = 2.2) (hv : v 0 = 0) :
    ∀ t ∈ Ioc (0:ℝ) (1/64), 2.199 < x t ∧ x t < 2.2 ∧ -2.32*t < v t ∧ v t < -2.09*t := by
  have tb := corner_tube sol hx hv
  have speed : ∀ t ∈ Ioc (0:ℝ) (1/64), -2.32*t < v t ∧ v t < -2.09*t := by
    intro t ht
    obtain ⟨s,hs,he⟩ := increment sol.cv sol.dv ht.1 ht.2
    obtain ⟨ax,av⟩ := tb s ⟨hs.1.le,hs.2.le.trans ht.2⟩
    obtain ⟨ll,uu⟩ := corner_range ax av
    rw [he,hv]
    exact ⟨by linarith [mul_lt_mul_of_pos_left ll ht.1],
           by linarith [mul_lt_mul_of_pos_left uu ht.1]⟩
  intro t ht
  obtain ⟨s,hs,he⟩ := increment sol.cx sol.dx ht.1 ht.2
  have neg := (speed s ⟨hs.1,hs.2.le.trans ht.2⟩).2
  have neg' : v s < 0 := by linarith [hs.1]
  exact ⟨(tb t ⟨ht.1.le,ht.2⟩).1.1, by linarith [mul_neg_of_pos_of_neg ht.1 neg'],speed t ht⟩

/-! Normalized Taylor jets.  The moving base point is s and the target
is t. Differentiating the moving sum cancels all terms except the last.
In particular we do not need endpoint derivatives or an analytic extension. -/

def partialSum (p : ℕ → ℝ → ℝ) (t : ℝ) : ℕ → ℝ → ℝ
  | 0, s => p 0 s
  | n+1, s => partialSum p t n s + p (n+1) s * (t-s)^(n+1)

theorem sum_at_target (p : ℕ → ℝ → ℝ) (t : ℝ) (n : ℕ) :
    partialSum p t n t = p 0 t := by
  induction n with
  | zero => rfl
  | succ n ih => simp [partialSum, ih]

theorem sum_continuous {p : ℕ → ℝ → ℝ} (t : ℝ) (n : ℕ)
    (hc : ∀ k ≤ n, ContinuousOn (p k) (Icc 0 h)) :
    ContinuousOn (partialSum p t n) (Icc 0 h) := by
  induction n with
  | zero => exact hc 0 le_rfl
  | succ n ih =>
    exact (ih fun k hk => hc k (Nat.le_succ_of_le hk)).add
      ((hc _ le_rfl).mul ((continuousOn_const.sub continuousOn_id).pow _))

theorem sum_deriv {p : ℕ → ℝ → ℝ} (t s : ℝ) (n : ℕ)
    (hd : ∀ k ≤ n, HasDerivAt (p k) (((k:ℝ)+1) * p (k+1) s) s) :
    HasDerivAt (partialSum p t n) (((n:ℝ)+1) * p (n+1) s * (t-s)^n) s := by
  induction n with
  | zero => simpa [partialSum] using hd 0 le_rfl
  | succ n ih =>
    have dh := ih fun k hk => hd k (Nat.le_succ_of_le hk)
    have d := ((hasDerivAt_id' s).const_sub t).fun_pow (n+1)
    convert dh.add ((hd (n+1) le_rfl).mul d) using 1
    all_goals first | rfl | (simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring)

/-- Degree n approximation with a single, normalized order n+1 remainder.
Taking n = 14 gives the order of the mechanical-coordinate checker. -/
theorem taylor {p : ℕ → ℝ → ℝ} (n : ℕ)
    (hc : ∀ k ≤ n, ContinuousOn (p k) (Icc 0 h))
    (hd : ∀ k ≤ n, ∀ s ∈ Ioo 0 h, HasDerivAt (p k) (((k:ℝ)+1) * p (k+1) s) s)
    {t : ℝ} (ht : t ∈ Ioc 0 h) :
    ∃ s ∈ Ioo 0 t, p 0 t = partialSum p t n 0 + p (n+1) s * t^(n+1) := by
  have dh (s : ℝ) (hs : s ∈ Ioo 0 t) :=
    sum_deriv (p := p) t s n (fun k hk => hd k hk s ⟨hs.1, hs.2.trans_le ht.2⟩)
  have dg (s : ℝ) (_ : s ∈ Ioo 0 t) :
      HasDerivAt (fun r => (t-r)^(n+1)) (-(((n:ℝ)+1) * (t-s)^n)) s := by
    simpa using ((hasDerivAt_id' s).const_sub t).fun_pow (n+1)
  obtain ⟨s,hs,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (partialSum p t n) (fun r => ((n:ℝ)+1) * p (n+1) r * (t-r)^n)
    ht.1 ((sum_continuous t n hc).mono (Icc_subset_Icc_right ht.2)) dh
    (fun r => (t-r)^(n+1)) (fun r => -(((n:ℝ)+1) * (t-r)^n))
    ((continuousOn_const.sub continuousOn_id).pow _) dg
  simp only [sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero, sum_at_target] at he
  have hp : 0 < t-s := sub_pos.mpr hs.2
  have hn : 0 < ((n:ℝ)+1) * (t-s)^n := by positivity
  refine ⟨s,hs,mul_left_cancel₀ hn.ne' ?_⟩
  linarith only [he]

/-- A concrete second-order enclosure over the whole first descending step. -/
theorem corner_quadratic (sol : Arc x v corner (1/64)) (hx : x 0 = 2.2) (hv : v 0 = 0)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/64)) :
    2.2 - 1.16*t^2 < x t ∧ x t < 2.2 - 1.045*t^2 := by
  let p : ℕ → ℝ → ℝ
    | 0 => x
    | 1 => v
    | _+2 => fun s => corner (x s) (v s) / 2
  have hc : ∀ k ≤ 1, ContinuousOn (p k) (Icc 0 (1/64)) := by
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact sol.cx
    · exact sol.cv
  have hd : ∀ k ≤ 1, ∀ s ∈ Ioo 0 (1/64), HasDerivAt (p k) (((k:ℝ)+1) * p (k+1) s) s := by
    intro k hk s hs
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa [p] using sol.dx s hs
    · convert sol.dv s hs using 1
      simp [p]
      ring
  obtain ⟨s,hs,he⟩ := taylor 1 hc hd ht
  obtain ⟨ax,av⟩ := corner_tube sol hx hv s ⟨hs.1.le,hs.2.le.trans ht.2⟩
  obtain ⟨ll,uu⟩ := corner_range ax av
  simp [partialSum, p, hx, hv] at he
  have hp := pow_pos ht.1 2
  constructor <;> linarith only [he, mul_lt_mul_of_pos_right ll hp, mul_lt_mul_of_pos_right uu hp]

theorem corner_endpoint (sol : Arc x v corner (1/64)) (hx : x 0 = 2.2) (hv : v 0 = 0) :
    x (1/64) ∈ Ioo 2.199716 2.199745 ∧ v (1/64) ∈ Ioo (-0.03626) (-0.03265) := by
  have ht : (1/64:ℝ) ∈ Ioc 0 (1/64) := ⟨by norm_num, le_rfl⟩
  obtain ⟨xl,xu⟩ := corner_quadratic sol hx hv ht
  obtain ⟨_,_,vl,vu⟩ := first_step sol hx hv _ ht
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Rotor.Enclosure
