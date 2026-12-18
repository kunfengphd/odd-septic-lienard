module
public import ShotDomain

@[expose] public section
/-!
# A barrier on the positive side of the axis

While x stays positive, a trajectory shot from a higher peak cannot meet
an already realized lower excursion. This gives a uniform bound away
from the origin without requiring a priori continuity in the peak.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace Septic.Axis
open Septic.Physical
noncomputable section

variable {ε a b c t l r s u v w z : ℝ} {x y X Y : ℝ → ℝ}

/-- A segment starting at a turning point and remaining strictly positive. -/
structure Run (ε a b c : ℝ) (x y : ℝ → ℝ) (r : ℝ) : Prop where
  time : 0 ≤ r
  sol : ∀ s ∈ Icc 0 r, SolvesAt ε a b c x y s
  pos : ∀ s ∈ Icc 0 r, 0 < x s
  turn : y 0 = ε * F a b c (x 0)

theorem reverse_at (h : SolvesAt ε a b c x y (-s)) :
    SolvesAt (-ε) a b c (fun j => x (-j)) (fun j => -y (-j)) s := by
  constructor
  · convert! h.dx.comp s (hasDerivAt_id' s).neg using 1
    ring
  · convert! (h.dy.comp s (hasDerivAt_id' s).neg).neg using 1
    ring

theorem Excursion.reverse (h : Excursion ε a b c t x y l r) :
    Excursion (-ε) a b c t (fun j => x (-j)) (fun j => -y (-j)) (-r) (-l) := by
  refine ⟨neg_neg_of_pos h.right, neg_pos.mpr h.left, ?_, by simpa using h.peak,
    by simp [h.turn], by simp [h.finish], by simp [h.start], ?_⟩
  · exact fun j hj => reverse_at (h.ode _ ⟨by linarith [hj.2],by linarith [hj.1]⟩)
  · exact fun j hj => h.positive _ ⟨by linarith [hj.2],by linarith [hj.1]⟩

theorem Run.velocity (h : Run ε a b c x y r) (hs : s ∈ Icc 0 r) :
    y s - ε * F a b c (x s) ≤ 0 := by
  let K := fun q => ε * P a b c (x q ^ 2)
  let W := fun q => y q - ε * F a b c (x q)
  let D := fun q => ∫ u in (0 : ℝ)..q, K u
  have hx : ContinuousOn x (Icc 0 r) :=
    fun q hq => (h.sol q hq).dx.continuousAt.continuousWithinAt
  have hy : ContinuousOn y (Icc 0 r) :=
    fun q hq => (h.sol q hq).dy.continuousAt.continuousWithinAt
  have hk : ContinuousOn K (Icc 0 r) := by unfold K P;fun_prop
  have hw : ContinuousOn W (Icc 0 r) := by unfold W F;fun_prop
  have hi : IntervalIntegrable K volume 0 r := hk.intervalIntegrable_of_Icc h.time
  have hd : ContinuousOn D (Icc 0 r) := by
    rw [← uIcc_of_le h.time]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hder (q) (hq : q ∈ Ioo 0 r) :
      HasDerivAt (fun j => W j * Real.exp (D j)) (-x q * Real.exp (D q)) q := by
    have hD : HasDerivAt D (K q) q := by
      refine intervalIntegral.integral_hasDerivAt_right (a := 0) (b := q) (f := K) ?_ ?_ ?_
      · apply hi.mono_set
        rw [uIcc_of_le hq.1.le, uIcc_of_le h.time]
        exact Icc_subset_Icc le_rfl hq.2.le
      · exact (hk.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo q hq
      · exact hk.continuousAt (Icc_mem_nhds hq.1 hq.2)
    have d := h.sol q (Ioo_subset_Icc_self hq)
    have dW := d.dy.fun_sub (((F_derivative a b c _).comp q d.dx).const_mul ε)
    convert! dW.mul hD.exp using 1
    simp only [Function.comp_apply, K]
    ring
  have ha : AntitoneOn (fun j => W j * Real.exp (D j)) (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r) (hw.mul hd.rexp)
    · rw [interior_Icc]
      exact fun q hq => (hder q hq).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro q hq
      change deriv (fun j => W j * Real.exp (D j)) q ≤ 0
      rw [(hder q hq).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.pos q (Ioo_subset_Icc_self hq)).le)
        (Real.exp_pos _).le
  have he := ha (left_mem_Icc.mpr h.time) hs hs.1
  have h0 : W 0 = 0 := sub_eq_zero.mpr h.turn
  change W s * Real.exp (D s) ≤ W 0 * Real.exp (D 0) at he
  rw [h0,zero_mul] at he
  exact nonpos_of_mul_nonpos_left he (Real.exp_pos _)

theorem Run.le_peak (h : Run ε a b c x y r) (hs : s ∈ Icc 0 r) :
    x s ≤ x 0 := by
  have ha : AntitoneOn x (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun q hq => (h.sol q hq).dx.continuousAt.continuousWithinAt)
    · exact fun q hq => (h.sol q (interior_subset hq)).dx.differentiableAt.differentiableWithinAt
    · intro q hq
      rw [(h.sol q (interior_subset hq)).dx.deriv]
      exact h.velocity (interior_subset hq)
  exact ha (left_mem_Icc.mpr h.time) hs hs.1

theorem Excursion.le_peak (h : Excursion ε a b c t x y l r) (hs : s ∈ Icc l r) :
    x s ≤ x 0 := by
  have aux {ε l r s : ℝ} {x y : ℝ → ℝ}
      (h : Excursion ε a b c t x y l r) (hs : s ∈ Icc 0 r) : x s ≤ x 0 := by
    rcases hs.2.eq_or_lt with hsr | hsr
    · rw [hsr,h.finish];exact (h.positive _ ⟨h.left,h.right⟩).le
    have hr : Run ε a b c x y s := ⟨hs.1,fun j hj => h.ode _
      ⟨h.left.le.trans hj.1,hj.2.trans hsr.le⟩,fun j hj => h.positive _
      ⟨h.left.trans_le hj.1,hj.2.trans_lt hsr⟩, h.turn⟩
    exact hr.le_peak (right_mem_Icc.mpr hs.1)
  rcases le_total 0 s with ha | ha
  · exact aux h ⟨ha,hs.2⟩
  · simpa using aux h.reverse (show -s ∈ Icc 0 (-l) from ⟨neg_nonneg.mpr ha,neg_le_neg hs.1⟩)

theorem Run.disjoint (h : Run ε a b c x y r)
    (e : Excursion ε a b c t X Y l u) (ht : X 0 < x 0)
    (hs : s ∈ Icc 0 r) (hv : v ∈ Icc l u) :
    (x s, y s) ≠ (X v, Y v) := by
  intro he
  let q := max 0 (l - (v-s))
  let J := Icc q s
  let Z := fun j => (x j,y j)
  let W := fun j => (X (j+(v-s)),Y (j+(v-s)))
  have hq : q ≤ s := max_le hs.1 (by linarith [hv.1])
  have ha : J ⊆ Icc 0 r := Icc_subset_Icc (le_max_left _ _) hs.2
  have hb (j) (hj : j ∈ J) : j + (v-s) ∈ Icc l u := by
    have hl := (le_max_right 0 (l-(v-s))).trans hj.1
    exact ⟨by linarith,by linarith [hv.2,hj.2]⟩
  have hz (j) (hj : j ∈ J) := (h.sol j (ha hj)).vector
  have hw (j) (hj : j ∈ J) := (e.ode _ (hb j hj)).shift.vector
  have zc : ContinuousOn Z J := fun j hj => (hz j hj).continuousAt.continuousWithinAt
  have wc : ContinuousOn W J := fun j hj => (hw j hj).continuousAt.continuousWithinAt
  have hc : IsCompact (Z '' J ∪ W '' J) :=
    (isCompact_Icc.image_of_continuousOn zc).union (isCompact_Icc.image_of_continuousOn wc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (field_C1 ε a b c).locallyLipschitz.locallyLipschitzOn
  have he' : Z s = W s := by simpa [Z,W] using he
  have eq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => field ε a b c)
    (s := fun _ => Z '' J ∪ W '' J) (fun _ _ => hK)
    zc (fun j hj => (hz j (Ioc_subset_Icc_self hj)).hasDerivWithinAt)
    (fun j hj => Or.inl (mem_image_of_mem Z (Ioc_subset_Icc_self hj)))
    wc (fun j hj => (hw j (Ioc_subset_Icc_self hj)).hasDerivWithinAt)
    (fun j hj => Or.inr (mem_image_of_mem W (Ioc_subset_Icc_self hj))) he'
  have eqx : x q = X (q+(v-s)) := (Prod.mk.inj (eq (left_mem_Icc.mpr hq))).1
  rcases le_total (l-(v-s)) 0 with hle | hle
  · have hlt := e.le_peak (hb q (left_mem_Icc.mpr hq))
    rw [← eqx,show q = 0 from max_eq_left hle] at hlt
    exact ht.not_ge hlt
  · have h0 : q+(v-s) = l := by unfold q;rw [max_eq_right hle,sub_add_cancel]
    rw [h0,e.start] at eqx
    exact (h.pos q (ha (left_mem_Icc.mpr hq))).ne' eqx

/-- A strictly positive x-separation near y = 0 for every shot from a
higher peak, and a barrier at all other ordinates. -/
theorem Excursion.barrier (e : Excursion ε a b c t X Y l u)
    (hl : 0 < Y l) (hu : Y u < 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ 0 < g 0 ∧
      ∀ {x y : ℝ → ℝ} {r : ℝ}, Run ε a b c x y r → X 0 < x 0 →
      ∀ s ∈ Icc 0 r, g (y s) < x s := by
  obtain ⟨τ,left,hr,hc,_⟩ := closed_graph (e.left.trans e.right) e.ode e.start e.finish e.positive
  let z := fun q => min (max q (Y u)) (Y l)
  have hz (q) : z q ∈ Icc (Y u) (Y l) :=
    ⟨le_min (le_max_right _ _) (hu.trans hl).le,min_le_right _ _⟩
  let g := fun q => X (τ (z q))
  have hX : ContinuousOn X (Icc l u) :=
    fun j hj => (e.ode j hj).dx.continuousAt.continuousWithinAt
  have gc : Continuous g := by
    have hz' : Continuous z := by unfold z;fun_prop
    exact (hX.comp hc (fun q hq => (hr q hq).1)).comp_continuous hz' hz
  have gz (q) : τ (z q) ∈ Icc l u ∧ Y (τ (z q)) = z q := hr _ (hz q)
  have g₀ : 0 < g 0 := by
    obtain ⟨hj,he'⟩ := gz 0
    have he := he'.trans (show z 0 = 0 by simp [z,max_eq_left hu.le,min_eq_left hl.le])
    exact e.positive _ ⟨hj.1.lt_of_ne (fun eq => hl.ne (he.symm.trans (congrArg Y eq.symm))),
      hj.2.lt_of_ne (fun eq => hu.ne ((congrArg Y eq).symm.trans he))⟩
  refine ⟨g,gc,g₀,?_⟩
  intro x y r h ht s hs
  have h₀ := (e.le_peak (gz (y 0)).1).trans_lt ht
  let d := fun j => x j - g (y j)
  have h₁ : 0 < d 0 := sub_pos.mpr h₀
  have hd : ContinuousOn d (Icc 0 s) := by
    have sol j (hj : j ∈ Icc 0 s) := h.sol _ ⟨hj.1,hj.2.trans hs.2⟩
    exact fun j hj => ((sol _ hj).dx.continuousAt.sub
      (gc.continuousAt.comp (sol _ hj).dy.continuousAt)).continuousWithinAt
  by_contra! hn
  obtain ⟨j,hj,he⟩ := intermediate_value_Icc' hs.1 hd
    (show (0:ℝ) ∈ Icc (d s) (d 0) from ⟨sub_nonpos.mpr hn,h₁.le⟩)
  have hx : x j = X (τ (z (y j))) := sub_eq_zero.mp he
  let j' := τ (z (y j))
  have hj' : j ∈ Icc 0 r := ⟨hj.1,hj.2.trans hs.2⟩
  obtain ⟨hm,hy⟩ := gz (y j)
  have hne := h.disjoint e ht hj' hm
  have he' : z (y j) ≠ y j := fun eq => hne (Prod.ext hx (hy.trans eq).symm)
  have hc' : Y u = z (y j) ∨ Y l = z (y j) := by
    unfold z at he' ⊢
    rcases le_total (y j) (Y u) with ho | ho
    · left;rw [max_eq_right ho,min_eq_left (hu.trans hl).le]
    rw [max_eq_left ho] at he' ⊢
    rcases le_total (y j) (Y l) with hp | hp
    · exact (he' (min_eq_left hp)).elim
    · exact Or.inr (min_eq_right hp).symm
  have hg : X j' = 0 := by
    unfold j'
    rcases hc' with ho | ho
    · rw [← ho,left u (right_mem_Icc.mpr (e.left.trans e.right).le),e.finish]
    · rw [← ho,left l (left_mem_Icc.mpr (e.left.trans e.right).le),e.start]
  exact (h.pos j hj').ne' (hx.trans hg)

end
end Septic.Axis
end
