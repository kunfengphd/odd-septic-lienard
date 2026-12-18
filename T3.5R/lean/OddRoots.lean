import OddJet
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! Root classification on the positive z-axis.  A finite tail is allowed
to have mixed coefficients or repeated powers. Nontriviality refers to the
polynomial after collecting like terms. -/
open Set Filter Rotor.AnalyticFlow Rotor.OddJet T35.Shape
noncomputable section
namespace Rotor.OddRoots

def poly : Tail → Polynomial ℝ
  | [] => 0
  | (j,d)::l => Polynomial.C (d * (2*(j:ℝ)+1)) * Polynomial.X^j + poly l

theorem eval_poly (l : Tail) (z : ℝ) : (poly l).eval z = T l z := by
  induction l with
  | nil => simp [poly,T]
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    simp [poly,T,ih]

theorem eval_two (l : Tail) (z : ℝ) :
    (poly l).derivative.derivative.eval z = deriv (deriv (T l)) z := by
  have h : T l = fun x => (poly l).eval x := funext (fun x => (eval_poly l x).symm)
  have g : deriv (T l) = fun x => (poly l).derivative.eval x := by
    rw [h]
    funext x
    exact (poly l).deriv
  rw [g]
  exact (poly l).derivative.deriv.symm

def High (l : Tail) : Prop := ∀ jd ∈ l, 3 ≤ jd.1

theorem low_coeff {l : Tail} (h : High l) {n : ℕ} (hn : n < 3) :
    (poly l).coeff n = 0 := by
  induction l with
  | nil => simp [poly]
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    have h₁ : 3 ≤ j := h (j,d) (by simp)
    have h₂ : High l := fun k hk => h k (by exact List.mem_cons_of_mem _ hk)
    have hj : j ≠ n := (hn.trans_le h₁).ne'
    rw [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj),
      ih h₂,add_zero]

theorem degree {l : Tail} (h : High l) (hne : poly l ≠ 0) :
    3 ≤ (poly l).natDegree := by
  by_contra! bad
  exact (Polynomial.leadingCoeff_ne_zero.mpr hne) (low_coeff h bad)

theorem leading_witness {l : Tail} {N : ℕ} {d : ℝ} (hd : d ≠ 0)
    (hl : ∀ jd ∈ l, jd.1 < N) : poly ((N,d)::l) ≠ 0 := by
  have hzero : (poly l).coeff N = 0 := by
    induction l with
    | nil => simp [poly]
    | cons jd l ih =>
      rcases jd with ⟨j,v⟩
      have hj : j < N := hl (j,v) (by simp)
      have h' := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      rw [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,ite_eq_right hj.ne',h',add_zero]
  intro e
  have h := congrArg (fun f : Polynomial ℝ => f.coeff N) e
  have hp : 0 < 2*(N:ℝ)+1 := by positivity
  change (poly ((N,d)::l)).coeff N = (0 : Polynomial ℝ).coeff N at h
  rw [poly,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,hzero,
      add_zero,Polynomial.coeff_zero] at h
  exact (mul_ne_zero hd hp.ne') h

theorem at_zero {l : Tail} (hl : High l) (a b c : ℝ) : P l a b c 0 = c := by
  have h : T l 0 = 0 := by
    induction l with
    | nil => rfl
    | cons jd l ih =>
      rcases jd with ⟨j,v⟩
      have hj : 3 ≤ j := hl (j,v) (by simp)
      have h' := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      simp [T,h',show j ≠ 0 by omega]
  simp [P,h]

theorem two_degree {l : Tail} (hl : High l) (hne : poly l ≠ 0) :
    0 < (poly l).derivative.derivative.degree := by
  rw [← Polynomial.natDegree_pos_iff_degree_pos, Polynomial.natDegree_derivative,
    Polynomial.natDegree_derivative]
  have := degree hl hne
  omega

theorem strictly {l : Tail} (hl : High l) (hne : poly l ≠ 0)
    (h : ∀ z > 0, 0 ≤ P₃ l z) (a b c : ℝ) :
    StrictMonoOn (P₂ l a) (Ioi 0) := by
  have J := profile_jet l a b c h
  intro x hx y _ hxy
  refine (J.q_mono hx hxy).lt_of_ne ?_
  intro he
  have id := (poly l).derivative.derivative.eq_of_infinite_eval_eq
    (Polynomial.C (deriv (deriv (T l)) x)) (by
      apply (Ioo_infinite hxy).mono
      intro z hz
      have hxz := J.q_mono hx hz.1
      have hzy := J.q_mono (lt_trans hx hz.1) hz.2
      simp only [mem_ofPred_eq,Polynomial.eval_C,eval_two]
      unfold P₂ at hxz hzy he
      linarith)
  have hpos := two_degree hl hne
  rw [id] at hpos
  exact (not_lt.mpr Polynomial.degree_C_le) hpos

theorem q_large {l : Tail} (hl : High l) (hne : poly l ≠ 0)
    (h : ∀ z > 0, 0 ≤ P₃ l z) (a b c : ℝ) :
    ∃ u > 0, ∀ y > u, 1 ≤ P₂ l a y := by
  let Q := (poly l).derivative.derivative
  have H := Q.abs_tendsto_atTop (two_degree hl hne)
  have H' := H.eventually_gt_atTop (|Q.eval 1| + |10*a| + 1)
  obtain ⟨u,hu,hu'⟩ := ((eventually_gt_atTop (1:ℝ)).and H').exists
  have J := profile_jet l a b c h
  refine ⟨u,zero_lt_one.trans hu,fun y hy => ?_⟩
  apply le_trans _ (J.q_mono (zero_lt_one.trans hu) hy)
  have Hm := J.q_mono zero_lt_one hu
  dsimp [Q] at hu'
  rw [eval_two,eval_two] at hu'
  unfold P₂ at Hm ⊢
  rcases lt_abs.mp hu' with h₁|h₁
  · linarith [neg_le_abs (10*a), abs_nonneg (deriv (deriv (T l)) 1)]
  · linarith [neg_le_abs (deriv (deriv (T l)) 1), abs_nonneg (10*a)]

theorem grow {f g : ℝ → ℝ} (df : ∀ x > 0, HasDerivAt f (g x) x)
    {u : ℝ} (hu : 0 < u) (hg : ∀ y > u, 1 ≤ g y) (x : ℝ) :
    ∃ v, 0 < v ∧ x < v ∧ ∀ y > v, 1 ≤ f y := by
  obtain ⟨v,hv⟩ := exists_gt (max (max u x) (u+1-f u))
  have huv := lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_left _ _) hv)
  refine ⟨v,hu.trans huv,lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_left _ _) hv),?_⟩
  intro y hy
  obtain ⟨t,ht,he⟩ := increment df hu (huv.trans hy)
  have hs := mul_le_mul_of_nonneg_left (hg t ht.1) (sub_pos.mpr (huv.trans hy)).le
  linarith [lt_of_le_of_lt (le_max_right _ _) hv]

/-- Growth and strict increase of P'' are consequences of nontriviality.
No leading-sign or nonvanishing of P''' at a particular point is required. -/
structure Profile (f g q r : ℝ → ℝ) : Prop where
  jet : Jet f g q r
  ct : Continuous f
  zero : f 0 < 0
  mono : StrictMonoOn q (Ioi 0)
  far : ∀ x, ∃ z > x, 0 < f z

theorem profile {l : Tail} (hl : High l) (hne : poly l ≠ 0)
    (h : ∀ z > 0, 0 ≤ P₃ l z) (a b c : ℝ) (hc : c < 0) :
    Profile (P l a b c) (P₁ l a b) (P₂ l a) (P₃ l) := by
  have J := profile_jet l a b c h
  refine ⟨J,?_,by rwa [at_zero hl],strictly hl hne h a b c,?_⟩
  · exact ((((smooth_T l).continuous.add (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul continuous_id)).add continuous_const)
  · intro x
    obtain ⟨u,hu,hu'⟩ := q_large hl hne h a b c
    obtain ⟨v,hv,_,hv'⟩ := grow J.dp hu hu' x
    obtain ⟨w,_,hw,hw'⟩ := grow J.dP hv hv' x
    exact ⟨w+1,by linarith,zero_lt_one.trans_le (hw' _ (by linarith))⟩

end Rotor.OddRoots
end
