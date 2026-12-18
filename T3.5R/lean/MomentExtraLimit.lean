import MomentExtraRayleigh
import MomentExtraArc
import Mathlib.Analysis.SpecificLimits.Normed

/-! The upper endpoint is recovered even after the normalization by 2n+1.
An upper bound below the endpoint would force geometric decay of every
moment relative to a smaller interior comparison level. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.MMoment

variable {a b T : ℝ} {w Z : ℝ → ℝ} {m : ℕ → ℝ}

theorem Positive.ratios (h : Positive T m) :
    StrictMono (fun n : ℕ => m (n+1) / m n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let u : Vec 1 := ![-m (n+1),m n]
  have h₁ := h.entry_pos n
  have h₂ := h.entry_pos (n+1)
  have hu : u ≠ 0 := fun e => h₁.ne' (congrFun e 1)
  have he : form m n u = m n * (m (n+1+1) * m n - m (n+1) * m (n+1)) := by
    simp [form,Fin.sum_univ_two,u]
    ring
  have hp := h.direct n 1 u hu
  rw [he,mul_pos_iff_of_pos_left h₁,sub_pos] at hp
  exact (div_lt_div_iff₀ h₁ h₂).mpr hp

theorem monomial_test (m : ℕ → ℝ) (q : ℕ) :
    ∃ u : Vec q, u ≠ 0 ∧ ∀ r : ℕ, form m r u = m (r+2*q) := by
  induction q with
  | zero =>
    refine ⟨fun _ => 1,fun h => one_ne_zero (congrFun h 0),?_⟩
    intro r
    simp [form]
  | succ q ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨shiftX u,shiftX_ne hu,?_⟩
    intro r
    rw [shiftX_form,he,show r+2+2*q = r+2*(q+1) by omega]

theorem Positive.ratio_bound (h : Positive T m) (q : ℕ) :
    m (q+1)/m q ≤ maximum m q := by
  obtain ⟨u,hu,he⟩ := monomial_test m q
  apply le_trans (h.ratios.monotone (show q ≤ 2*q by omega))
  apply (h.greatest q).2
  refine ⟨u,hu,?_⟩
  rw [ratio,he,he,zero_add,add_comm 1]

theorem Positive.geometric (h : Positive T m) {x : ℝ} (hmax : ∀ q, maximum m q ≤ x) :
    0 < x ∧ ∀ n : ℕ, m n ≤ x^n := by
  have hc (n : ℕ) := (h.ratio_bound n).trans (hmax n)
  have hx := (div_pos (h.entry_pos (0+1)) (h.entry_pos 0)).trans_le (hc 0)
  refine ⟨hx,?_⟩
  intro n
  induction n with
  | zero => simp [h.normalize]
  | succ n ih =>
    rw [pow_succ']
    exact ((div_le_iff₀ (h.entry_pos n)).mp (hc n)).trans
      (mul_le_mul_of_nonneg_left ih hx.le)

theorem FullArc.exceeds (h : FullArc a b T w Z) {x : ℝ} (hx : x < T) :
    ∃ q, x < maximum (data a b w Z) q := by
  by_contra! hm
  obtain ⟨hx₀,hd⟩ := h.toArcData.positive.geometric hm
  obtain ⟨y,hxy,hyT⟩ := exists_between hx
  have hy := hx₀.trans hxy
  obtain ⟨c,hc,hb⟩ := h.lower hy hyT
  have hr := div_nonneg hx₀.le hy.le
  have hr' := (div_lt_one hy).mpr hxy
  have hl : Tendsto (fun n : ℕ => 2*((n:ℝ)*(x/y)^n) + (x/y)^n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_self_mul_const_pow_of_lt_one hr hr').const_mul 2).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hc)).exists
  have e : raw a b w Z n / (2*(n:ℝ)+1) ≤ x^n := hd n
  have hle : c*y^n ≤ x^n * (2*(n:ℝ)+1) :=
    (hb n).trans ((div_le_iff₀ (by positivity)).mp e)
  apply (not_lt_of_ge (show c ≤ 2*((n:ℝ)*(x/y)^n) + (x/y)^n from ?_)) hn
  rw [div_pow,show 2*((n:ℝ)*(x^n/y^n)) + x^n/y^n = x^n * (2*(n:ℝ)+1) / y^n by ring]
  exact (le_div_iff₀ (pow_pos hy n)).mpr hle

theorem FullArc.strict_compare (h : FullArc a b T w Z) (q : ℕ) :
    maximum (data a b w Z) q < maximum (raw a b w Z) q :=
  h.positive_raw.strict_compare h.toArcData.positive q

theorem FullArc.limit_data (h : FullArc a b T w Z) :
    Tendsto (maximum (data a b w Z)) atTop (𝓝 T) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨q,hq⟩ := h.exceeds hx
    exact (eventually_ge_atTop q).mono
      fun _ hn => hq.trans_le (h.toArcData.positive.max_mono hn)
  intro x hx
  exact Eventually.of_forall fun n => (h.toArcData.positive.max_lt n).trans hx

theorem FullArc.limit_raw (h : FullArc a b T w Z) :
    Tendsto (maximum (raw a b w Z)) atTop (𝓝 T) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact ((tendsto_order.mp h.limit_data).1 x hx).mono
      fun n hn => hn.trans (h.strict_compare n)
  intro x hx
  exact Eventually.of_forall fun n => (h.positive_raw.max_lt n).trans hx

theorem Positive.slope (h : Positive T m) : (m 1)^2 < m 2 := by
  have hs : m 1/m 0 < m 2/m 1 := h.ratios (show 0 < 1 by decide)
  rwa [h.normalize,div_one,lt_div_iff₀ (h.entry_pos 1),← sq] at hs

structure BothBounds (T : ℝ) (m d : ℕ → ℝ) : Prop where
  original : Conclusions T m
  normalized : Conclusions T d
  formula : d = dilute m
  slope : m 1 ^ 2 < m 2
  strict : ∀ q, maximum d q < maximum m q
  grow_raw : StrictMono (maximum m)
  grow_normalized : StrictMono (maximum d)
  limit_raw : Tendsto (maximum m) atTop (𝓝 T)
  limit_normalized : Tendsto (maximum d) atTop (𝓝 T)

theorem FullArc.both (h : FullArc a b T w Z) :
    BothBounds T (raw a b w Z) (data a b w Z) :=
  ⟨h.positive_raw.conclusions,h.toArcData.positive.conclusions,rfl,h.positive_raw.slope,
    h.strict_compare,h.positive_raw.strict_max,h.toArcData.positive.strict_max,
    h.limit_raw,h.limit_data⟩

end Rotor.MMoment
