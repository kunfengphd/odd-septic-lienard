import OddOrbit
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Upward extension for an arbitrary C¹ damping primitive vanishing at zero.
The compact-barrier argument of AxisEscape and AxisExit uses no coefficient
inequalities. The law is allowed both signs, so the two shots can be treated
by the same continuation theorem. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Rotor.OddBarrier

structure Law where
  f : ℝ → ℝ
  smooth : ContDiff ℝ 1 f
  zero : f 0 = 0

instance : CoeFun Law (fun _ => ℝ → ℝ) := ⟨Law.f⟩
instance : Neg Law := ⟨fun b => ⟨-b.f,b.smooth.neg,by simp [b.zero]⟩⟩

@[simp] theorem reverse_apply (β : Law) (w : ℝ) : (-β) w = -β w := rfl

structure SolvesAt (β : Law) (x y : ℝ → ℝ) (s : ℝ) : Prop where
  dx : HasDerivAt x (y s - β (x s)) s
  dy : HasDerivAt y (-x s) s

variable {β : Law} {t l r s u v w z p : ℝ} {x y X Y : ℝ → ℝ}

def field (β : Law) (p : ℝ × ℝ) := (p.2 - β p.1, -p.1)

theorem field_C1 (β : Law) : ContDiff ℝ 1 (field β) :=
  (contDiff_snd.sub (β.smooth.comp contDiff_fst)).prodMk contDiff_fst.neg

theorem SolvesAt.vector (p : SolvesAt β x y s) :
    HasDerivAt (fun r => (x r, y r)) (field β (x s, y s)) s :=
  p.dx.prodMk p.dy

theorem solvesAt_of_vector {z : ℝ → ℝ × ℝ}
    (p : HasDerivAt z (field β (z s)) s) :
    SolvesAt β (fun r => (z r).1) (fun r => (z r).2) s :=
  by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s p
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s p
    exact ⟨h₁, h₂⟩

theorem SolvesAt.shift (h : SolvesAt β x y (s + p)) :
    SolvesAt β (fun t => x (t + p)) (fun t => y (t + p)) s := by
  have d := (hasDerivAt_id' s).add_const p
  have h₁ := h.dx.comp s d
  have h₂ := h.dy.comp s d
  rw [mul_one] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem within_vector {S : Set ℝ} (h : SolvesAt β x y s)
    (hx : EqOn X x S) (hy : EqOn Y y S) (hs : s ∈ S) :
    HasDerivWithinAt (fun t => (X t, Y t)) (field β (X s, Y s)) S s := by
  rw [hx hs, hy hs]
  exact h.vector.hasDerivWithinAt.congr_of_mem (fun t ht => Prod.ext (hx ht) (hy ht)) hs

structure Excursion (β : Law) (t : ℝ) (x y : ℝ → ℝ) (l r : ℝ) : Prop where
  left : l < 0
  right : 0 < r
  ode : ∀ s ∈ Icc l r, SolvesAt β x y s
  peak : x 0 ^ 2 / 2 = t
  turn : y 0 = β (x 0)
  start : x l = 0
  finish : x r = 0
  positive : ∀ s ∈ Ioo l r, 0 < x s

theorem inverse_ordinate (hlr : l < r)
    (H : ∀ s ∈ Icc l r, SolvesAt β x y s)
    (hx : ∀ s ∈ Ioo l r, 0 < x s) :
    ∃ τ : ℝ → ℝ, (∀ p ∈ Icc l r, τ (y p) = p) ∧
      (∀ z ∈ Icc (y r) (y l), τ z ∈ Icc l r ∧ y (τ z) = z) ∧
      ContinuousOn τ (Icc (y r) (y l)) := by
  have hy : ContinuousOn y (Icc l r) :=
    fun p hp => (H p hp).dy.continuousAt.continuousWithinAt
  have ha : StrictAntiOn y (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc l r) hy
    intro p hp
    rw [interior_Icc] at hp
    rw [(H p (Ioo_subset_Icc_self hp)).dy.deriv]
    exact neg_neg_of_pos (hx p hp)
  have hIm := hy.image_Icc_of_antitoneOn hlr.le ha.antitoneOn
  let τ := Function.invFunOn y (Icc l r)
  have hL : ∀ p ∈ Icc l r, τ (y p) = p := fun _ hp => ha.injOn.leftInvOn_invFunOn hp
  have hR : ∀ z ∈ Icc (y r) (y l), τ z ∈ Icc l r ∧ y (τ z) = z := by
    rw [← hIm]
    exact fun _ hz => Function.invFunOn_pos hz
  have hτ : ContinuousOn τ (Icc (y r) (y l)) := by
    rw [← hIm]
    exact OddOrbit.continuous_inverse_on_compact isCompact_Icc hy hL
  exact ⟨τ,hL,hR,hτ⟩

/-- A segment starting at a turning point and remaining strictly positive. -/
structure Run (β : Law) (x y : ℝ → ℝ) (r : ℝ) : Prop where
  time : 0 ≤ r
  sol : ∀ s ∈ Icc 0 r, SolvesAt β x y s
  pos : ∀ s ∈ Icc 0 r, 0 < x s
  turn : y 0 = β (x 0)

theorem reverse_at (h : SolvesAt β x y (-s)) :
    SolvesAt (-β) (fun j => x (-j)) (fun j => -y (-j)) s := by
  constructor
  · convert! h.dx.comp s (hasDerivAt_id' s).neg using 1
    rw [reverse_apply]
    ring
  · convert! (h.dy.comp s (hasDerivAt_id' s).neg).neg using 1
    ring

theorem Excursion.reverse (h : Excursion β t x y l r) :
    Excursion (-β) t (fun j => x (-j)) (fun j => -y (-j)) (-r) (-l) := by
  refine ⟨neg_neg_of_pos h.right, neg_pos.mpr h.left, ?_, by simpa using h.peak,
    by simp [h.turn], by simp [h.finish], by simp [h.start], ?_⟩
  · exact fun j hj => reverse_at (h.ode _ ⟨by linarith [hj.2],by linarith [hj.1]⟩)
  · exact fun j hj => h.positive _ ⟨by linarith [hj.2],by linarith [hj.1]⟩

theorem Run.velocity (h : Run β x y r) (hs : s ∈ Icc 0 r) :
    y s - β (x s) ≤ 0 := by
  let K := fun q => deriv β.f (x q)
  let W := fun q => y q - β (x q)
  let D := fun q => ∫ u in (0 : ℝ)..q, K u
  have hx : ContinuousOn x (Icc 0 r) :=
    fun q hq => (h.sol q hq).dx.continuousAt.continuousWithinAt
  have hy : ContinuousOn y (Icc 0 r) :=
    fun q hq => (h.sol q hq).dy.continuousAt.continuousWithinAt
  have hk : ContinuousOn K (Icc 0 r) := by
    exact (β.smooth.continuous_deriv le_rfl).comp_continuousOn hx
  have hw : ContinuousOn W (Icc 0 r) := hy.sub (β.smooth.continuous.comp_continuousOn hx)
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
    have dW := d.dy.fun_sub (((β.smooth.differentiable one_ne_zero) _).hasDerivAt.comp q d.dx)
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

theorem Run.le_peak (h : Run β x y r) (hs : s ∈ Icc 0 r) :
    x s ≤ x 0 := by
  have ha : AntitoneOn x (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun q hq => (h.sol q hq).dx.continuousAt.continuousWithinAt)
    · exact fun q hq => (h.sol q (interior_subset hq)).dx.differentiableAt.differentiableWithinAt
    · intro q hq
      rw [(h.sol q (interior_subset hq)).dx.deriv]
      exact h.velocity (interior_subset hq)
  exact ha (left_mem_Icc.mpr h.time) hs hs.1

theorem Excursion.le_peak (h : Excursion β t x y l r) (hs : s ∈ Icc l r) :
    x s ≤ x 0 := by
  have aux {β : Law} {l r s : ℝ} {x y : ℝ → ℝ}
      (h : Excursion β t x y l r) (hs : s ∈ Icc 0 r) : x s ≤ x 0 := by
    rcases hs.2.eq_or_lt with hsr | hsr
    · rw [hsr,h.finish];exact (h.positive _ ⟨h.left,h.right⟩).le
    have hr : Run β x y s := ⟨hs.1,fun j hj => h.ode _
      ⟨h.left.le.trans hj.1,hj.2.trans hsr.le⟩,fun j hj => h.positive _
      ⟨h.left.trans_le hj.1,hj.2.trans_lt hsr⟩, h.turn⟩
    exact hr.le_peak (right_mem_Icc.mpr hs.1)
  rcases le_total 0 s with ha | ha
  · exact aux h ⟨ha,hs.2⟩
  · simpa using aux h.reverse (show -s ∈ Icc 0 (-l) from ⟨neg_nonneg.mpr ha,neg_le_neg hs.1⟩)

theorem Run.disjoint (h : Run β x y r)
    (e : Excursion β t X Y l u) (ht : X 0 < x 0)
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
    (field_C1 β).locallyLipschitz.locallyLipschitzOn
  have he' : Z s = W s := by simpa [Z,W] using he
  have eq := ODE_solution_unique_of_mem_Icc_left (v := fun _ => field β)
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
theorem Excursion.barrier (e : Excursion β t X Y l u)
    (hl : 0 < Y l) (hu : Y u < 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ 0 < g 0 ∧
      ∀ {x y : ℝ → ℝ} {r : ℝ}, Run β x y r → X 0 < x 0 →
      ∀ s ∈ Icc 0 r, g (y s) < x s := by
  obtain ⟨τ,left,hr,hc⟩ := inverse_ordinate (e.left.trans e.right) e.ode e.positive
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
theorem Run.falling (h : Run β x y r) : AntitoneOn y (Icc 0 r) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
    (fun j hj => (h.sol j hj).dy.continuousAt.continuousWithinAt)
  · exact fun j hj => (h.sol j (interior_subset hj)).dy.differentiableAt.differentiableWithinAt
  · intro j hj
    rw [(h.sol j (interior_subset hj)).dy.deriv]
    exact neg_nonpos.mpr (h.pos j (interior_subset hj)).le

theorem Run.bounds (h : Run β x y r)
    (hm : ∀ z ∈ Icc 0 (x 0), u + 1 ≤ β z) :
    (x r, y r) ∈ Icc 0 (x 0) ×ˢ Icc (u - x 0 ^ 2) (y 0) := by
  have h₀ := left_mem_Icc.mpr h.time
  have hr := right_mem_Icc.mpr h.time
  refine ⟨⟨(h.pos r hr).le,h.le_peak hr⟩,?_,h.falling h₀ hr h.time⟩
  by_cases hu : u ≤ y r
  · nlinarith [sq_nonneg (x 0)]
  have hy : u ≤ y 0 := by
    rw [h.turn]
    linarith [hm (x 0) (right_mem_Icc.mpr (h.pos 0 h₀).le)]
  obtain ⟨j,hj,he⟩ := intermediate_value_Icc' h.time
    (show ContinuousOn y (Icc 0 r) from fun p hp =>
      (h.sol p hp).dy.continuousAt.continuousWithinAt)
    (show u ∈ Icc (y r) (y 0) from ⟨le_of_not_ge hu,hy⟩)
  have sub : Icc j r ⊆ Icc 0 r := Icc_subset_Icc hj.1 le_rfl
  let g := fun p => y p - x 0 * x p
  have dg (p) (hp : p ∈ Icc j r) :
      HasDerivAt g (-x p - x 0 * (y p - β (x p))) p :=
    (h.sol p (sub hp)).dy.fun_sub ((h.sol p (sub hp)).dx.const_mul _)
  have hg : MonotoneOn g (Icc j r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc j r)
      (fun p hp => (dg p hp).continuousAt.continuousWithinAt)
    · exact fun p hp => (dg p (interior_subset hp)).differentiableAt.differentiableWithinAt
    · intro p hp
      have hjp := interior_subset hp
      have hpr := sub hjp
      have hup := h.falling hj hpr hjp.1
      have hf := hm (x p) ⟨(h.pos p hpr).le,h.le_peak hpr⟩
      have hneg : y p - β (x p) ≤ -1 := by linarith
      rw [(dg p hjp).deriv]
      linarith [h.le_peak hpr,mul_le_mul_of_nonneg_left hneg (h.pos 0 h₀).le]
  have hge := hg (left_mem_Icc.mpr hj.2) (right_mem_Icc.mpr hj.2) hj.2
  unfold g at hge
  rw [he] at hge
  nlinarith [mul_pos (h.pos 0 h₀) (h.pos r hr),
    mul_le_mul_of_nonneg_left (h.le_peak hj) (h.pos 0 h₀).le]

/-- On a compact rectangle the augmented velocity is uniformly negative
unless both x and y vanish, excluded by the barrier. -/
theorem negative_speed {g : ℝ → ℝ} {A B M : ℝ} (gc : Continuous g) (g₀ : 0 < g 0)
    (β : Law) :
    ∃ d > 0, ∀ (p : ℝ × ℝ), p ∈ Icc 0 A ×ˢ Icc M B → g p.2 ≤ p.1 →
      p.2 - β p.1 ≤ 0 → p.2 - β p.1 - p.1 ≤ -d := by
  let V := fun p : ℝ × ℝ => p.2 - β p.1
  let J := Icc 0 A ×ˢ Icc M B
  let K := J ∩ {p : ℝ × ℝ | g p.2 ≤ p.1} ∩ {p | V p ≤ 0}
  have hc : Continuous V := continuous_snd.sub (β.smooth.continuous.comp continuous_fst)
  have hk : IsCompact K :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (gc.comp continuous_snd) continuous_fst)).inter_right
        (isClosed_le hc continuous_const)
  by_cases he : K.Nonempty
  · obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn he (hc.sub continuous_fst).continuousOn
    have hv : V p < p.1 := by
      have hx := hp.1.1.1.1
      have hy : V p ≤ 0 := hp.2
      by_contra! hn
      have hxe : p.1 = 0 := by linarith
      have hye : p.2 = 0 := by
        have hve : V p = 0 := by linarith
        simpa [V,β.zero,hxe] using hve
      have hgp : g p.2 ≤ p.1 := hp.1.2
      rw [hxe,hye] at hgp
      exact g₀.not_ge hgp
    refine ⟨p.1 - V p,sub_pos.mpr hv,?_⟩
    intro q hq hq' hq''
    rw [neg_sub]
    exact hm (show q ∈ K from ⟨⟨hq,hq'⟩,hq''⟩)
  · exact ⟨1,one_pos,fun p hp hp' hp'' => (he ⟨p,⟨hp,hp'⟩,hp''⟩).elim⟩

theorem Run.restrict (h : Run β x y r) (hs : s ∈ Icc 0 r) :
    Run β x y s :=
  ⟨hs.1,fun j hj => h.sol j ⟨hj.1,hj.2.trans hs.2⟩,
    fun j hj => h.pos j ⟨hj.1,hj.2.trans hs.2⟩,h.turn⟩

theorem Run.deadline (h : Run β x y r) (hd : 0 < u)
    (hmin : v ≤ y r)
    (hvel : ∀ p ∈ Icc 0 r, y p - β (x p) - x p ≤ -u) :
    r ≤ (x 0 + y 0 - v) / u := by
  let g := fun p => x p + y p + u * p
  have dg (p) (hp : p ∈ Icc 0 r) :
      HasDerivAt g (y p - β (x p) + -x p + u) p := by
    simpa only [mul_one] using ((h.sol p hp).dx.fun_add (h.sol p hp).dy).fun_add
      ((hasDerivAt_id' p).const_mul u)
  have hg : AntitoneOn g (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      (fun p hp => (dg p hp).continuousAt.continuousWithinAt)
    · exact fun p hp => (dg p (interior_subset hp)).differentiableAt.differentiableWithinAt
    · intro p hp
      rw [(dg p (interior_subset hp)).deriv]
      linarith [hvel p (interior_subset hp)]
  have he := hg (left_mem_Icc.mpr h.time) (right_mem_Icc.mpr h.time) h.time
  unfold g at he
  apply (le_div_iff₀ hd).mpr
  linarith [h.pos r (right_mem_Icc.mpr h.time)]

theorem uniform_step (β : Law) {K : Set (ℝ × ℝ)} (hk : IsCompact K) :
    ∃ d > 0, ∀ p ∈ K, ∃ x y : ℝ → ℝ, x 0 = p.1 ∧ y 0 = p.2 ∧
      ∀ j ∈ Icc 0 d, SolvesAt β x y j := by
  have he : ∀ᶠ d in 𝓝 (0:ℝ), ∀ p ∈ K, ∃ x y : ℝ → ℝ, x 0 = p.1 ∧ y 0 = p.2 ∧
      ∀ j ∈ Icc 0 d, SolvesAt β x y j := by
    apply hk.eventually_forall_of_forall_eventually
    intro p _
    obtain ⟨w,hw,δ,hδ,H⟩ :=
      (field_C1 β).contDiffAt (x := p)
        |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    have h₁ : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0,p), q.1 < δ :=
      continuousAt_fst.eventually (eventually_lt_nhds hδ)
    have h₂ : ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0,p), q.2 ∈ Metric.closedBall p w :=
      continuousAt_snd.eventually (Metric.closedBall_mem_nhds p hw)
    filter_upwards [h₁,h₂] with q hq hp
    obtain ⟨α,hα,hsol⟩ := H _ hp
    refine ⟨fun z => (α z).1,fun z => (α z).2,congrArg Prod.fst hα,congrArg Prod.snd hα,?_⟩
    intro j hj
    exact solvesAt_of_vector (hsol _ ⟨by linarith [hj.1],by linarith [hj.2]⟩)
  have hne : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  exact (hne.and (he.filter_mono nhdsWithin_le_nhds)).exists

def join (x X : ℝ → ℝ) (r s : ℝ) := if s ≤ r then x s else X s

theorem joined (hx : x r = X r) (hy : y r = Y r)
    (h : ∀ p ∈ Icc l r, SolvesAt β x y p)
    (H : ∀ p ∈ Icc r u, SolvesAt β X Y p) (hl : l ≤ r) (hu : r ≤ u) :
    ∀ p ∈ Icc l u, SolvesAt β (join x X r) (join y Y r) p := by
  have left {x X : ℝ → ℝ} : EqOn (join x X r) x (Iic r) :=
    fun _ hp => ite_eq_left hp
  have right {x X : ℝ → ℝ} (he : x r = X r) : EqOn (join x X r) X (Ici r) := by
    intro p hp
    unfold join
    split
    · next h => rw [le_antisymm h hp,he]
    · rfl
  intro p hp
  rcases lt_trichotomy p r with hpr | rfl | hpr
  · exact solvesAt_of_vector ((within_vector (h p ⟨hp.1,hpr.le⟩) left left hpr.le).hasDerivAt
      (Iic_mem_nhds hpr))
  · have L := within_vector (h p ⟨hl,le_rfl⟩) (left (X := X)) (left (X := Y)) (mem_Iic.mpr le_rfl)
    have R := within_vector (H p ⟨le_rfl,hu⟩) (right hx) (right hy) (mem_Ici.mpr le_rfl)
    have D := L.union R
    rw [Iic_union_Ici] at D
    exact solvesAt_of_vector (D.hasDerivAt univ_mem)
  · exact solvesAt_of_vector ((within_vector (H p ⟨hpr.le,hp.2⟩)
      (right hx) (right hy) hpr.le).hasDerivAt (Ici_mem_nhds hpr))

/-- A finite rightwards shot to the axis. -/
def Arrives (β : Law) (A : ℝ) : Prop :=
  ∃ (x y : ℝ → ℝ) (s : ℝ), 0 < s ∧ x 0 = A ∧ y 0 = β A ∧ x s = 0 ∧
    (∀ p ∈ Icc 0 s, SolvesAt β x y p) ∧ ∀ p ∈ Ico 0 s, 0 < x p

theorem run_of_no_arrival (ht : 0 ≤ r) (hp : 0 < x 0) (he : y 0 = β (x 0))
    (h : ∀ p ∈ Icc 0 r, SolvesAt β x y p)
    (hn : ¬ Arrives β (x 0)) : Run β x y r := by
  refine ⟨ht,h,?_,he⟩
  intro p hp'
  by_contra! hq
  have hc : ContinuousOn x (Icc 0 r) :=
    fun j hj => (h j hj).dx.continuousAt.continuousWithinAt
  have hk : IsCompact (Icc 0 r ∩ x ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s,hs,hm⟩ := hk.exists_isLeast ⟨p,hp',hq⟩
  have hmin (j) (hj : j ∈ Ico 0 s) : 0 < x j :=
    lt_of_not_ge fun hle => hj.2.not_ge (hm
      (show j ∈ Icc 0 r ∩ x ⁻¹' Iic 0 from ⟨⟨hj.1,hj.2.le.trans hs.1.2⟩,hle⟩))
  have hs₀ : x s ≤ 0 := hs.2
  have hs' : 0 < s := hs.1.1.lt_of_ne (fun e => hp.not_ge (e.symm ▸ hs₀))
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) hs.1.2
  obtain ⟨q,hq,heq⟩ := intermediate_value_Icc' hs'.le (hc.mono hsub)
    (show (0:ℝ) ∈ Icc (x s) (x 0) from ⟨hs₀,hp.le⟩)
  have eq : q = s := hq.2.eq_or_lt.resolve_right
    (fun hlt => (hmin q ⟨hq.1,hlt⟩).ne' heq)
  exact hn ⟨x,y,s,hs',rfl,he,eq ▸ heq,fun j hj => h _ (hsub hj),hmin⟩

theorem finite_arrival {K : Set (ℝ × ℝ)} (hk : IsCompact K) (h₀ : 0 < u)
    (hm : ∀ {x y : ℝ → ℝ} {s : ℝ}, Run β x y s → x 0 = u →
      (x s, y s) ∈ K ∧ s ≤ v) : Arrives β u := by
  by_contra hn
  obtain ⟨d,hd,H⟩ := uniform_step β hk
  have iter (n : ℕ) : ∃ x y : ℝ → ℝ, Run β x y (n*d) ∧ x 0 = u := by
    induction n with
    | zero =>
      obtain ⟨Z,hZ,δ,hδ,hz⟩ :=
        ((field_C1 β).contDiffAt (x := (u,β u))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
      rw [Nat.cast_zero,zero_mul]
      refine ⟨fun p => (Z p).1,fun p => (Z p).2,⟨le_rfl,?_,?_,by simp [hZ]⟩,by simp [hZ]⟩
      · exact fun p hp => solvesAt_of_vector (hz _ ⟨by linarith [hp.1],by linarith [hp.2]⟩)
      · intro p hp
        have hpe := le_antisymm hp.2 hp.1
        simp [hpe,hZ,h₀]
    | succ n ih =>
      obtain ⟨x,y,h,hx⟩ := ih
      let s := (n:ℝ)*d
      obtain ⟨X,Y,he,hf,H'⟩ := H (x s,y s) (hm h hx).1
      let U := fun p => X (p + -s)
      let V := fun p => Y (p + -s)
      have hu : x s = U s := by simpa [U] using he.symm
      have hv : y s = V s := by simpa [V] using hf.symm
      have sol : ∀ p ∈ Icc s (s+d), SolvesAt β U V p :=
        fun p hp => (H' (p + -s) ⟨by linarith [hp.1],by linarith [hp.2]⟩).shift
      have hj := joined hu hv h.sol sol h.time (le_add_of_nonneg_right hd.le)
      have hj₀ : join x U s 0 = u := by simp [join,show 0 ≤ s from h.time,hx]
      have hj₁ : join y V s 0 = β (join x U s 0) := by
        rw [hj₀,← hx]
        simpa [join,show 0 ≤ s from h.time] using h.turn
      rw [Nat.cast_succ,add_mul,one_mul]
      refine ⟨join x U s,join y V s,?_,hj₀⟩
      apply run_of_no_arrival (add_nonneg h.time hd.le) (hj₀.symm ▸ h₀) hj₁ hj
      rwa [hj₀]
  obtain ⟨n,hn'⟩ := exists_nat_gt (v / d)
  obtain ⟨x,y,h,hx⟩ := iter n
  exact ((div_lt_iff₀ hd).mp hn').not_ge (hm h hx).2

/-- Every higher peak reaches the axis in positive time. -/
theorem Excursion.higher_arrives (e : Excursion β t X Y l r)
    (hl : 0 < Y l) (hr : Y r < 0) (hu : X 0 < u) : Arrives β u := by
  have hp := (e.positive 0 ⟨e.left,e.right⟩).trans hu
  obtain ⟨g,gc,g₀,hg⟩ := e.barrier hl hr
  have hc : ContinuousOn (fun q => β q) (Icc 0 u) := β.smooth.continuous.continuousOn
  obtain ⟨q,_,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp.le) hc
  let M := β q - 1
  let B := β u
  let K := Icc 0 u ×ˢ Icc (M-u^2) B
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨d,hd,H⟩ := negative_speed (A := u) (B := B) (M := M-u^2) gc g₀ β
  apply finite_arrival (v := (u+B-(M-u^2))/d) hk hp
  intro x y s h hx
  have hy : y 0 = B := by rw [h.turn,hx]
  have hm (z) (hz : z ∈ Icc 0 (x 0)) : M + 1 ≤ β z := by
    rw [hx] at hz
    unfold M
    rw [sub_add_cancel]
    exact hmin hz
  have hb (p) (hp : p ∈ Icc 0 s) : (x p,y p) ∈ K := by
    have hb' := (h.restrict hp).bounds hm
    rw [hx,hy] at hb'
    exact hb'
  have he := hb s (right_mem_Icc.mpr h.time)
  refine ⟨he,?_⟩
  have ht := h.deadline hd (show M-u^2 ≤ y s from he.2.1)
    (fun p hp => H _ (hb _ hp) (hg h (hu.trans_eq hx.symm) p hp).le (h.velocity hp))
  rwa [hx,hy] at ht


/-- Both signed shooting problems at a higher peak are realized. -/
theorem Excursion.higher_both (e : Excursion β t X Y l r)
    (hl : 0 < Y l) (hr : Y r < 0) (hv : t < v) :
    Arrives β (Real.sqrt (2*v)) ∧ Arrives (-β) (Real.sqrt (2*v)) := by
  have hx := e.positive 0 ⟨e.left,e.right⟩
  have hp : 0 < 2 * v := by nlinarith [e.peak]
  let u := Real.sqrt (2*v)
  have hu : u^2 = 2*v := Real.sq_sqrt hp.le
  have ht : X 0 < u := by nlinarith [e.peak,show 0 < u from Real.sqrt_pos.mpr hp]
  exact ⟨e.higher_arrives hl hr ht,e.reverse.higher_arrives (by simpa using hr)
    (by simpa using hl) (by simpa only [neg_zero] using ht)⟩

end Rotor.OddBarrier
end
