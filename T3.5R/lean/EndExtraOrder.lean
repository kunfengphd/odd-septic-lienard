import EndExtraSign

/-! Strict comparison for the extended energy gap. The lower energy is
nonnegative and decreases wherever positive. This prevents any increase
after a lost crossing, without differentiating at the missing crossing. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.EndTrace
open OddOrbit

variable {μ : Model} {d : ShapeStep} {t p q : ℝ}

theorem nonnegative_anti {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ p, 0 ≤ f p)
    (hd : ∀ p, 0 < f p → deriv f p < 0) : Antitone f := by
  intro p q hle
  by_contra! hf
  have hk : IsCompact (Icc p q ∩ {r | f r ≤ f p}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨r,hr,hm⟩ := hk.exists_isMaxOn
    ⟨p,left_mem_Icc.mpr hle,show f p ≤ f p from le_rfl⟩ continuous_id.continuousOn
  have hrp : f r ≤ f p := hr.2
  have hrq : r < q := hr.1.2.lt_of_ne (fun e => by rw [e] at hrp; exact hf.not_ge hrp)
  have hdec : StrictAntiOn f (Icc r q) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro x hx
    apply hd
    apply lt_of_le_of_lt (h p)
    by_contra! hx'
    have hxr : x ≤ r := hm (show x ∈ Icc p q ∩ {r | f r ≤ f p} from
      ⟨⟨hr.1.1.trans hx.1.le,hx.2.le⟩,hx'⟩)
    exact hx.1.not_ge hxr
  exact hf.not_ge ((hdec (left_mem_Icc.mpr hrq.le) (right_mem_Icc.mpr hrq.le) hrq).le.trans hrp)

theorem halves_continuous (hl : OddRoots.High μ.tail) (ht : 0 < t) (d : ShapeStep) :
    Continuous (half μ d t (-1)) ∧ Continuous (half μ d t 1) := by
  have hc (p) := traces_continuous (μ := along μ d p) hl ht
  constructor
  · exact continuous_iff_continuousAt.mpr fun p =>
      (((hc p).1.comp (f := coord μ d t) (coord_smooth μ d t p).continuousAt).pow 2).div_const 2
  · exact continuous_iff_continuousAt.mpr fun p =>
      (((hc p).2.comp (f := coord μ d t) (coord_smooth μ d t p).continuousAt).pow 2).div_const 2

theorem lower_anti (hl : OddRoots.High μ.tail) (ht : 0 < t)
    (hd : ∀ x > 0, 0 < bump μ d x) : Antitone (half μ d t 1) := by
  apply nonnegative_anti (halves_continuous hl ht d).2 (fun _ => by unfold half; positivity)
  intro u hu
  apply lower_deriv ht hd
  apply trace_ne.mp
  intro he
  simp [half,he] at hu

theorem upper_strict (hl : OddRoots.High μ.tail) (ht : 0 < t)
    (hd : ∀ x > 0, 0 < bump μ d x) (hpq : p < q)
    (hc : ∀ r ∈ Icc p q, 0 ≤ (along μ d r).c) :
    half μ d t (-1) p < half μ d t (-1) q := by
  have hh : StrictMonoOn (half μ d t (-1)) (Icc p q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (halves_continuous hl ht d).1.continuousOn
    rw [interior_Icc]
    exact fun r hr => upper_deriv ht hd
      ((one_hit (μ := along μ d r) hl ht).1 (hc r (Ioo_subset_Icc_self hr)))
  exact hh (left_mem_Icc.mpr hpq.le) (right_mem_Icc.mpr hpq.le) hpq

def gap (μ : Model) (d : ShapeStep) (t p : ℝ) := extended μ.tail (coord μ d t p)

theorem gap_eq (μ : Model) (d : ShapeStep) (t : ℝ) :
    gap μ d t = half μ d t (-1) - half μ d t 1 := by
  funext r
  simp only [gap,extended,Pi.sub_apply,half,sub_div]

theorem gap_strict (hl : OddRoots.High μ.tail) (ht : 0 < t)
    (hd : ∀ x > 0, 0 < bump μ d x) (hpq : p < q)
    (hc : ∀ r ∈ Icc p q, 0 ≤ (along μ d r).c) :
    gap μ d t p < gap μ d t q := by
  rw [gap_eq]
  simp only [Pi.sub_apply]
  linarith only [upper_strict hl ht hd hpq hc,lower_anti hl ht hd hpq.le]

theorem gap_deriv (ht : 0 < t) (hd : ∀ x > 0, 0 < bump μ d x)
    (hp : live (along μ d p) t) : 0 < deriv (gap μ d t) p := by
  obtain ⟨h₁,h₂⟩ := (both (p := coord μ d t p) ht).mp hp
  have h := upper_deriv ht hd h₁
  have k := lower_deriv ht hd h₂
  rw [gap_eq,deriv_sub (differentiableAt_of_deriv_ne_zero h.ne')
    (differentiableAt_of_deriv_ne_zero k.ne)]
  exact sub_pos.mpr (k.trans h)

end Rotor.EndTrace
end
