import MMomentWeighted

/-! An extremizing vector exists in each degree. Zero extension proves
the comparison between consecutive degrees without uniqueness of an
eigenvector. -/
open Set Metric
noncomputable section
namespace Rotor.MMoment

variable {m : ℕ → ℝ} {q : ℕ} {T : ℝ} {u : Vec q}

def ratio (m : ℕ → ℝ) {q : ℕ} (u : Vec q) := form m 1 u / form m 0 u
def quotients (m : ℕ → ℝ) (q : ℕ) := {r | ∃ u : Vec q, u ≠ 0 ∧ ratio m u = r}
def maximum (m : ℕ → ℝ) (q : ℕ) := sSup (quotients m q)

theorem form_smul (m : ℕ → ℝ) (r : ℕ) (c : ℝ) (u : Vec q) :
    form m r (c • u) = c^2 * form m r u := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ratio_smul (m : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0) (u : Vec q) :
    ratio m (c • u) = ratio m u := by
  rw [ratio,form_smul,form_smul,mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  rfl

theorem Positive.ratio_lt (h : Positive T m) (hu : u ≠ 0) : ratio m u < T := by
  have hh := h.bounded 0 _ u hu
  rw [form_slack,sub_pos] at hh
  exact (div_lt_iff₀ (h.direct 0 _ u hu)).mpr hh

theorem unit_vec (hu : u ≠ 0) : (‖u‖⁻¹:ℝ) • u ∈ sphere (0 : Vec q) 1 := by
  rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem sphere_ne {q : ℕ} {u : Vec q} (hu : u ∈ sphere (0 : Vec q) 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

theorem Positive.greatest (h : Positive T m) (q : ℕ) :
    IsGreatest (quotients m q) (maximum m q) := by
  have hc (r : ℕ) : Continuous (fun v : Vec q => form m r v) := by
    unfold form
    fun_prop
  have hq : ContinuousOn (fun v : Vec q => ratio m v) (sphere (0 : Vec q) 1) :=
    (hc 1).continuousOn.div (hc 0).continuousOn (fun v hv => (h.direct 0 _ v (sphere_ne hv)).ne')
  have hv : (fun _ : Fin (q+1) => (1:ℝ)) ≠ 0 := by
    intro hn
    exact one_ne_zero (congrFun hn 0)
  obtain ⟨v,hv',hmax⟩ := (isCompact_sphere (0 : Vec q) 1).exists_isMaxOn
    ⟨_,unit_vec hv⟩ hq
  have top : IsGreatest (quotients m q) (ratio m v) := by
    refine ⟨⟨v,sphere_ne hv',rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hle : ratio m ((‖x‖⁻¹:ℝ) • x) ≤ ratio m v := hmax (unit_vec hx)
    rwa [ratio_smul _ (inv_ne_zero (norm_ne_zero_iff.mpr hx))] at hle
  rw [maximum,top.csSup_eq]
  exact top

theorem Positive.max_lt (h : Positive T m) (q : ℕ) : maximum m q < T := by
  obtain ⟨u,hu,he⟩ := (h.greatest q).1
  exact he ▸ h.ratio_lt hu

def extend (u : Vec q) : Vec (q+1) := Fin.snoc (α := fun _ => ℝ) u 0

theorem extend_ne (hu : u ≠ 0) : extend u ≠ 0 := by
  intro he
  apply hu
  funext i
  simpa only [extend,Fin.snoc_castSucc,Pi.zero_apply] using congrFun he i.castSucc

theorem form_extend (m : ℕ → ℝ) (r : ℕ) (u : Vec q) :
    form m r (extend u) = form m r u := by
  unfold form
  rw [Fin.sum_univ_castSucc]
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,zero_mul,
    mul_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,mul_zero,add_zero]

theorem Positive.max_mono (h : Positive T m) : Monotone (maximum m) := by
  apply monotone_nat_of_le_succ
  intro q
  obtain ⟨u,hu,he⟩ := (h.greatest q).1
  exact (h.greatest (q+1)).2 ⟨extend u,extend_ne hu,by simpa only [ratio,form_extend] using he⟩

theorem Positive.entry_pos (h : Positive T m) (r : ℕ) : 0 < m r := by
  have ne : (fun _ : Fin 1 => (1:ℝ)) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  simpa [form] using h.direct r 0 _ ne

theorem Positive.last (h : Positive T m) :
    m 2 / m 1 < m 3 / m 2 ∧ m 3 / m 2 ≤ maximum m 1 ∧ maximum m 1 < T := by
  let u : Vec 1 := ![-m 2,m 1]
  let v : Vec 1 := ![0,1]
  have h₁ := h.entry_pos 1
  have h₂ := h.entry_pos 2
  have hu : u ≠ 0 := fun e => h₁.ne' (congrFun e 1)
  have hv : v ≠ 0 := fun e => one_ne_zero (congrFun e 1)
  refine ⟨?_,(h.greatest 1).2 ⟨v,hv,?_⟩,h.max_lt 1⟩
  · have he : form m 1 u = m 1 * (m 3 * m 1 - m 2 * m 2) := by
      simp [form,Fin.sum_univ_two,u]
      ring
    have hp := h.direct 1 1 u hu
    rw [he,mul_pos_iff_of_pos_left h₁,sub_pos] at hp
    exact (div_lt_div_iff₀ h₁ h₂).mpr hp
  · simp [ratio,form,Fin.sum_univ_two,v]

end Rotor.MMoment
