import CaptureTheorem

/-! Well-posedness of the physical initial value problem.
The a.e. equation gives a continuous right-hand side after subtracting
the primitives of the two loads. We prove the resulting right derivative
on a closed time interval, including time zero. -/
open Set MeasureTheory Filter
open scoped Interval Topology
noncomputable section
namespace Rotor.Trap

variable {a b c t v : ℝ} {x p w y f g x' p' w' y' : ℝ → ℝ}

theorem ac_right {d : ℝ → ℝ} (ac : AbsolutelyContinuousOnInterval x 0 t)
    (hc : ContinuousOn d (Icc 0 t))
    (hd : ∀ᵐ z, z ∈ Icc 0 t → HasDerivAt x (d z) z)
    (j : ℝ) (hj : j ∈ Ico 0 t) : HasDerivWithinAt x (d j) (Ici j) j := by
  have hmem : Icc 0 t ∈ 𝓝[≥] j :=
    Filter.mem_of_superset (Icc_mem_nhdsGE hj.2) (Icc_subset_Icc hj.1 le_rfl)
  have hint : IntervalIntegrable d volume 0 j := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hj.1]
    exact hc.mono (Icc_subset_Icc le_rfl hj.2.le)
  have hmem' : Icc 0 t ∈ 𝓝[>] j :=
    (nhdsWithin_mono j Ioi_subset_Ici_self) hmem
  have hm : StronglyMeasurableAtFilter d (𝓝[>] j) volume :=
    ⟨Icc 0 t,hmem',hc.aestronglyMeasurable measurableSet_Icc⟩
  have hD : HasDerivWithinAt (fun i => ∫ z in (0:ℝ)..i, d z) (d j) (Ici j) j :=
    intervalIntegral.integral_hasDerivWithinAt_right hint hm
      ((hc j (Ico_subset_Icc_self hj)).mono_of_mem_nhdsWithin hmem')
  apply (hD.add_const (x 0)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [hmem] with k hk
  have hk' : [[0,k]] ⊆ [[0,t]] := by
    rw [uIcc_of_le hk.1,uIcc_of_le (hk.1.trans hk.2)]
    exact Icc_subset_Icc le_rfl hk.2
  have hInt : (∫ z in (0:ℝ)..k, d z) = ∫ z in (0:ℝ)..k, deriv x z := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with z hz hzk
    have ht := hk' (uIoc_subset_uIcc hzk)
    rw [uIcc_of_le (hk.1.trans hk.2)] at ht
    exact (hz ht).deriv.symm
  rw [hInt,(ac.mono hk').integral_deriv_eq_sub,sub_add_cancel]

def path4 (x p w y : ℝ → ℝ) (j : ℝ) : State := ((x j,p j),(w j,y j))

theorem System.path_cont (h : System a b c x p w y f g 0 t) :
    ContinuousOn (path4 x p w y) (Icc 0 t) := by
  rw [← uIcc_of_le h.ord]
  exact (h.acX.continuousOn.prodMk h.acV.continuousOn).prodMk
    (h.acW.continuousOn.prodMk h.acY.continuousOn)

theorem System.shifted_right (h : System a b c x p w y f g 0 t) (hf : Load f) (hg : Load g)
    (j : ℝ) (hj : j ∈ Ico 0 t) :
    HasDerivWithinAt (path4 x p w y - shift f g)
      (rotor a b c (path4 x p w y j)) (Ici j) j := by
  have hc := (rotor_c1 a b c).continuous.comp_continuousOn h.path_cont
  have h₁ := ac_right h.acX hc.fst.fst (by
    filter_upwards [h.dyn] with z hz hs
    exact (hz hs).1) j hj
  have h₂ := ac_right (h.acV.sub (hf.ac t)) hc.fst.snd (by
    filter_upwards [h.dyn,hf.deriv] with z hz df hs
    apply ((hz hs).2.1.sub df).congr_deriv
    simp only [Function.comp_apply,rotor,path4]
    ring) j hj
  have h₃ := ac_right h.acW hc.snd.fst (by
    filter_upwards [h.dyn] with z hz hs
    exact (hz hs).2.2.1) j hj
  have h₄ := ac_right (h.acY.sub (hg.ac t)) hc.snd.snd (by
    filter_upwards [h.dyn,hg.deriv] with z hz dg hs
    apply ((hz hs).2.2.2.1.sub dg).congr_deriv
    simp only [Function.comp_apply,rotor,path4]
    ring) j hj
  have he : path4 x p w y - shift f g = path4 x (p-primitive f) w (y-primitive g) := by
    funext i
    simp [path4,shift]
  rw [he]
  exact (h₁.prodMk h₂).prodMk (h₃.prodMk h₄)

theorem System.unique (h : System a b c x p w y f g 0 t)
    (k : System a b c x' p' w' y' f g 0 t)
    (hf : Load f) (hg : Load g)
    (h₀ : path4 x p w y 0 = path4 x' p' w' y' 0) :
    EqOn (path4 x p w y) (path4 x' p' w' y') (Icc 0 t) := by
  let I := Icc 0 t
  let R := path4 x p w y
  let R' := path4 x' p' w' y'
  let U := shift f g
  let S := R '' I ∪ R' '' I
  have hc : IsCompact S := (isCompact_Icc.image_of_continuousOn h.path_cont).union
    (isCompact_Icc.image_of_continuousOn k.path_cont)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (rotor_c1 a b c).locallyLipschitz.locallyLipschitzOn
  have hu : Continuous U := shift_cont hf hg
  have eq : EqOn (R-U) (R'-U) I := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun j z => rotor a b c (z+U j))
      (s := fun j => {z | z+U j ∈ S}) (fun j _ => Shift.shifted_lip hK (U j))
      (h.path_cont.sub hu.continuousOn) ?_ ?_ (k.path_cont.sub hu.continuousOn) ?_ ?_ ?_
    · intro j hj
      simp only [Pi.sub_apply,sub_add_cancel]
      exact h.shifted_right hf hg j hj
    · intro j hj
      simp only [mem_ofPred_eq,Pi.sub_apply,sub_add_cancel]
      exact Or.inl (mem_image_of_mem R (Ico_subset_Icc_self hj))
    · intro j hj
      simp only [Pi.sub_apply,sub_add_cancel]
      exact k.shifted_right hf hg j hj
    · intro j hj
      simp only [mem_ofPred_eq,Pi.sub_apply,sub_add_cancel]
      exact Or.inr (mem_image_of_mem R' (Ico_subset_Icc_self hj))
    · simp only [R,R',Pi.sub_apply,h₀]
  intro j hj
  have hEq := eq hj
  simpa only [Pi.sub_apply,sub_left_inj] using hEq

theorem Physical.unique (h : Physical a b c f g v x p w y)
    (k : Physical a b c f g v x' p' w' y')
    (hf : Load f) (hg : Load g) (ht : 0 ≤ t) :
    x t = x' t ∧ p t = p' t ∧ w t = w' t ∧ y t = y' t := by
  have he := (h.sol t ht).unique (k.sol t ht) hf hg
    (by simp [path4,h.hx,h.hp,h.hw,h.hy,k.hx,k.hp,k.hw,k.hy]) (right_mem_Icc.mpr ht)
  simpa only [path4,Prod.mk.injEq,and_assoc] using he

end Rotor.Trap
end
