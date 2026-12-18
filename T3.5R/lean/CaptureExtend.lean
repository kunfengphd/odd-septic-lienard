import CapturePicard

/-! Global extension under a finite-horizon a priori estimate. -/
open Set Metric Filter
open scoped Topology NNReal
noncomputable section
namespace Rotor.Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {u f g : ℝ → E} {s t T : ℝ} {q : E}

theorem Path.restrict (h : Path F u f q t) (hs : s ≤ t) : Path F u f q s :=
  ⟨h.1,fun _ hj => h.2 _ (Icc_subset_Icc le_rfl hs hj)⟩

theorem Path.unique (hF : ContDiff ℝ 1 F) (hu : Continuous u)
    (h : Path F u f q t) (k : Path F u g q t) : EqOn f g (Icc 0 t) := by
  let I := Icc 0 t
  have fc : ContinuousOn f I := fun j hj => (h.2 j hj).continuousAt.continuousWithinAt
  have gc : ContinuousOn g I := fun j hj => (k.2 j hj).continuousAt.continuousWithinAt
  let S := (f+u) '' I ∪ (g+u) '' I
  have hc : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (fc.add hu.continuousOn)).union
      (isCompact_Icc.image_of_continuousOn (gc.add hu.continuousOn))
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hF.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t z => F (z+u t))
    (s := fun t => {z | z+u t ∈ S}) (fun t _ => shifted_lip hK (u t))
    fc (fun j hj => (h.2 j (Ico_subset_Icc_self hj)).hasDerivWithinAt)
    (fun j hj => Or.inl (mem_image_of_mem (f+u) (Ico_subset_Icc_self hj)))
    gc (fun j hj => (k.2 j (Ico_subset_Icc_self hj)).hasDerivWithinAt)
    (fun j hj => Or.inr (mem_image_of_mem (g+u) (Ico_subset_Icc_self hj)))
    (h.1.trans k.1.symm)

theorem Law.within {S : Set ℝ} (h : Law F u f s) (he : EqOn g f S) (hs : s ∈ S) :
    HasDerivWithinAt g (F (g s + u s)) S s := by
  rw [he hs]
  exact h.hasDerivWithinAt.congr_of_mem he hs

theorem Path.extend (h : Path F u f q s) (hs : 0 ≤ s) (ht : s ≤ t)
    (he : g s = f s) (hg : ∀ j ∈ Icc s t, Law F u g j) : ∃ p, Path F u p q t := by
  let p j := if j ≤ s then f j else g j
  have hl : EqOn p f (Iic s) := fun _ hj => ite_eq_left hj
  have hr : EqOn p g (Ici s) := by
    intro j hj
    unfold p
    split
    · next he' => rw [le_antisymm he' hj,he]
    · rfl
  refine ⟨p,(hl hs).trans h.1,?_⟩
  intro j hj
  rcases lt_trichotomy j s with hjs|rfl|hjs
  · exact ((h.2 j ⟨hj.1,hjs.le⟩).within hl hjs.le).hasDerivAt (Iic_mem_nhds hjs)
  · have H := ((h.2 j ⟨hs,le_rfl⟩).within hl (mem_Iic.mpr le_rfl)).union
      ((hg j ⟨le_rfl,ht⟩).within hr (mem_Ici.mpr le_rfl))
    rw [Iic_union_Ici] at H
    exact H.hasDerivAt univ_mem
  · exact ((hg j ⟨hjs.le,hj.2⟩).within hr hjs.le).hasDerivAt (Ici_mem_nhds hjs)

variable [CompleteSpace E] [ProperSpace E]

def Estimate (F : E → E) (u : ℝ → E) (q : E) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ R : ℝ, ∀ s ∈ Icc 0 T, ∀ f, Path F u f q s → ‖f s + u s‖ ≤ R

theorem finite (hF : ContDiff ℝ 1 F) (hu : Continuous u) (hb : Estimate F u q)
    (hT : 0 ≤ T) : ∃ p, Path F u p q T := by
  obtain ⟨R,hR⟩ := hb T hT
  obtain ⟨d,hd,H⟩ := uniform hF hu T R
  have step (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ (n:ℝ)*d → ∃ p, Path F u p q t := by
    induction n with
    | zero =>
      rintro t ht he
      rw [Nat.cast_zero,zero_mul] at he
      have h0 : t = 0 := le_antisymm he ht.1
      subst t
      let p := fun j : ℝ => q + j • F (q+u 0)
      have hq : p 0 = q := by simp [p]
      refine ⟨p,hq,?_⟩
      rintro j hj
      have hj' : j = 0 := le_antisymm hj.2 hj.1
      subst j
      unfold Law
      rw [hq]
      simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const (F (q+u 0))).const_add q
    | succ n ih =>
      rintro t ht he
      by_cases hs : t ≤ (n:ℝ)*d
      · exact ih t ht hs
      have hn : (n:ℝ)*d ∈ Icc 0 T := ⟨by positivity,(not_le.mp hs).le.trans ht.2⟩
      obtain ⟨p,hp⟩ := ih _ hn le_rfl
      obtain ⟨g,hg,hg'⟩ := H _ hn (p _) (hR _ hn p hp)
      rw [Nat.cast_succ,add_mul,one_mul] at he
      exact hp.extend hn.1 (not_le.mp hs).le hg (fun _ hj => hg' _ (Icc_subset_Icc le_rfl he hj))
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  exact step n T ⟨hT,le_rfl⟩ ((div_lt_iff₀ hd).mp hn).le

theorem exists_all (hF : ContDiff ℝ 1 F) (hu : Continuous u) (hb : Estimate F u q) :
    ∃ p, ∀ T, 0 ≤ T → Path F u p q T := by
  choose f hf using fun t : ℝ => finite hF hu hb (T := max t 0) (le_max_right _ _)
  let p := fun j => if j < 0 then f 1 j else f j j
  have eq (t : ℝ) (j : ℝ) (hj : j ∈ Icc 0 t) : p j = f t j := by
    have h1 := (hf t).restrict (le_max_left t 0)
    have h2 := (hf j).restrict (le_max_left j 0)
    rw [show p j = f j j from ite_eq_right hj.1.not_gt]
    exact h2.unique hF hu (h1.restrict hj.2) ⟨hj.1,le_rfl⟩
  refine ⟨p,fun T hT => ⟨(eq T 0 ⟨le_rfl,hT⟩).trans (hf T).1,?_⟩⟩
  intro j hj
  let a := j+1
  have hnear : p =ᶠ[𝓝 j] f a := by
    have hn : ∀ᶠ z in 𝓝 j, 0 ≤ z ∨ j = 0 := by
      rcases hj.1.eq_or_lt with e | h
      · exact Eventually.of_forall (fun _ => Or.inr e.symm)
      exact (eventually_gt_nhds h).mono fun _ hl => Or.inl hl.le
    filter_upwards [eventually_lt_nhds (show j < a by unfold a; linarith),hn] with z hz hn'
    rcases lt_or_ge z 0 with h|h
    · simp only [p,ite_eq_left h]
      have hje : j = 0 := hn'.resolve_left h.not_ge
      simp [a,hje]
    · exact eq _ z ⟨h,hz.le⟩
  have e : j ∈ Icc 0 (max a 0) := ⟨hj.1,(show j ≤ a by unfold a; linarith).trans (le_max_left _ _)⟩
  unfold Law
  rw [hnear.eq_of_nhds]
  exact (hf a).2 j e |>.congr_of_eventuallyEq hnear

end Rotor.Shift
end
