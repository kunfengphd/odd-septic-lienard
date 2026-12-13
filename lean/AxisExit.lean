module
public import AxisEscape

@[expose] public section
/-!
# Finite escape and continuation in physical time

A compact barrier bounds all positive runs issued from a higher peak
and prevents convergence to the equilibrium. Uniform local continuation
therefore forces an axis crossing in finite time.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace Septic.Axis
open Septic.Physical
noncomputable section

variable {ε a b c t l r s u v w z : ℝ} {x y X Y : ℝ → ℝ}


theorem Run.falling (h : Run ε a b c x y r) : AntitoneOn y (Icc 0 r) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
    (fun j hj => (h.sol j hj).dy.continuousAt.continuousWithinAt)
  · exact fun j hj => (h.sol j (interior_subset hj)).dy.differentiableAt.differentiableWithinAt
  · intro j hj
    rw [(h.sol j (interior_subset hj)).dy.deriv]
    exact neg_nonpos.mpr (h.pos j (interior_subset hj)).le

theorem Run.bounds (h : Run ε a b c x y r)
    (hm : ∀ z ∈ Icc 0 (x 0), u + 1 ≤ ε * F a b c z) :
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
      HasDerivAt g (-x p - x 0 * (y p - ε * F a b c (x p))) p :=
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
      have hneg : y p - ε * F a b c (x p) ≤ -1 := by linarith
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
    (ε a b c : ℝ) :
    ∃ d > 0, ∀ (p : ℝ × ℝ), p ∈ Icc 0 A ×ˢ Icc M B → g p.2 ≤ p.1 →
      p.2 - ε * F a b c p.1 ≤ 0 → p.2 - ε * F a b c p.1 - p.1 ≤ -d := by
  let V := fun p : ℝ × ℝ => p.2 - ε * F a b c p.1
  let J := Icc 0 A ×ˢ Icc M B
  let K := J ∩ {p : ℝ × ℝ | g p.2 ≤ p.1} ∩ {p | V p ≤ 0}
  have hc : Continuous V := by unfold V F;fun_prop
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
        simpa [V,F,hxe] using hve
      have hgp : g p.2 ≤ p.1 := hp.1.2
      rw [hxe,hye] at hgp
      exact g₀.not_ge hgp
    refine ⟨p.1 - V p,sub_pos.mpr hv,?_⟩
    intro q hq hq' hq''
    rw [neg_sub]
    exact hm (show q ∈ K from ⟨⟨hq,hq'⟩,hq''⟩)
  · exact ⟨1,one_pos,fun p hp hp' hp'' => (he ⟨p,⟨hp,hp'⟩,hp''⟩).elim⟩

theorem Run.restrict (h : Run ε a b c x y r) (hs : s ∈ Icc 0 r) :
    Run ε a b c x y s :=
  ⟨hs.1,fun j hj => h.sol j ⟨hj.1,hj.2.trans hs.2⟩,
    fun j hj => h.pos j ⟨hj.1,hj.2.trans hs.2⟩,h.turn⟩

theorem Run.deadline (h : Run ε a b c x y r) (hd : 0 < u)
    (hmin : v ≤ y r)
    (hvel : ∀ p ∈ Icc 0 r, y p - ε * F a b c (x p) - x p ≤ -u) :
    r ≤ (x 0 + y 0 - v) / u := by
  let g := fun p => x p + y p + u * p
  have dg (p) (hp : p ∈ Icc 0 r) :
      HasDerivAt g (y p - ε * F a b c (x p) + -x p + u) p := by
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

theorem uniform_step (ε a b c : ℝ) {K : Set (ℝ × ℝ)} (hk : IsCompact K) :
    ∃ d > 0, ∀ p ∈ K, ∃ x y : ℝ → ℝ, x 0 = p.1 ∧ y 0 = p.2 ∧
      ∀ j ∈ Icc 0 d, SolvesAt ε a b c x y j := by
  have he : ∀ᶠ d in 𝓝 (0:ℝ), ∀ p ∈ K, ∃ x y : ℝ → ℝ, x 0 = p.1 ∧ y 0 = p.2 ∧
      ∀ j ∈ Icc 0 d, SolvesAt ε a b c x y j := by
    apply hk.eventually_forall_of_forall_eventually
    intro p _
    obtain ⟨w,hw,δ,hδ,H⟩ :=
      (field_C1 ε a b c).contDiffAt (x := p)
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
    (h : ∀ p ∈ Icc l r, SolvesAt ε a b c x y p)
    (H : ∀ p ∈ Icc r u, SolvesAt ε a b c X Y p) (hl : l ≤ r) (hu : r ≤ u) :
    ∀ p ∈ Icc l u, SolvesAt ε a b c (join x X r) (join y Y r) p := by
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
def Arrives (ε a b c A : ℝ) : Prop :=
  ∃ (x y : ℝ → ℝ) (s : ℝ), 0 < s ∧ x 0 = A ∧ y 0 = ε * F a b c A ∧ x s = 0 ∧
    (∀ p ∈ Icc 0 s, SolvesAt ε a b c x y p) ∧ ∀ p ∈ Ico 0 s, 0 < x p

theorem run_of_no_arrival (ht : 0 ≤ r) (hp : 0 < x 0) (he : y 0 = ε * F a b c (x 0))
    (h : ∀ p ∈ Icc 0 r, SolvesAt ε a b c x y p)
    (hn : ¬ Arrives ε a b c (x 0)) : Run ε a b c x y r := by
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
    (hm : ∀ {x y : ℝ → ℝ} {s : ℝ}, Run ε a b c x y s → x 0 = u →
      (x s, y s) ∈ K ∧ s ≤ v) : Arrives ε a b c u := by
  by_contra hn
  obtain ⟨d,hd,H⟩ := uniform_step ε a b c hk
  have iter (n : ℕ) : ∃ x y : ℝ → ℝ, Run ε a b c x y (n*d) ∧ x 0 = u := by
    induction n with
    | zero =>
      obtain ⟨Z,hZ,δ,hδ,hz⟩ :=
        ((field_C1 ε a b c).contDiffAt (x := (u,ε * F a b c u))).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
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
      have sol : ∀ p ∈ Icc s (s+d), SolvesAt ε a b c U V p :=
        fun p hp => (H' (p + -s) ⟨by linarith [hp.1],by linarith [hp.2]⟩).shift
      have hj := joined hu hv h.sol sol h.time (le_add_of_nonneg_right hd.le)
      have hj₀ : join x U s 0 = u := by simp [join,show 0 ≤ s from h.time,hx]
      have hj₁ : join y V s 0 = ε * F a b c (join x U s 0) := by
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
theorem Excursion.higher_arrives (e : Excursion ε a b c t X Y l r)
    (hl : 0 < Y l) (hr : Y r < 0) (hu : X 0 < u) : Arrives ε a b c u := by
  have hp := (e.positive 0 ⟨e.left,e.right⟩).trans hu
  obtain ⟨g,gc,g₀,hg⟩ := e.barrier hl hr
  have hc : ContinuousOn (fun q => ε * F a b c q) (Icc 0 u) := by unfold F;fun_prop
  obtain ⟨q,_,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp.le) hc
  let M := ε * F a b c q - 1
  let B := ε * F a b c u
  let K := Icc 0 u ×ˢ Icc (M-u^2) B
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨d,hd,H⟩ := negative_speed (A := u) (B := B) (M := M-u^2) gc g₀ ε a b c
  apply finite_arrival (v := (u+B-(M-u^2))/d) hk hp
  intro x y s h hx
  have hy : y 0 = B := by rw [h.turn,hx]
  have hm (z) (hz : z ∈ Icc 0 (x 0)) : M + 1 ≤ ε * F a b c z := by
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

theorem arrivals_height (h₁ : Arrives ε a b c u) (h₂ : Arrives (-ε) a b c u) :
    u ^ 2 / 2 ∈ heights ε a b c := by
  obtain ⟨X,Y,r,hr,hX,hY,hR,hf,hp⟩ := h₁
  obtain ⟨x,y,l,hl,hx,hy,hL,hs,hq⟩ := h₂
  let U := fun p => x (-p)
  let V := fun p => -y (-p)
  have hu : U 0 = u := by simp [U,hx]
  have hv : V 0 = ε * F a b c u := by simp [V,hy]
  have sol : ∀ p ∈ Icc (-l) 0, SolvesAt ε a b c U V p := by
    intro p hp
    have h' := reverse_at (s := p) (hs _ ⟨by linarith [hp.2],by linarith [hp.1]⟩)
    rw [neg_neg] at h'
    exact h'
  have hj := joined (hu.trans hX.symm) (hv.trans hY.symm) sol hf (neg_nonpos.mpr hl.le) hr.le
  let Z := join U X 0
  let W := join V Y 0
  have h : Excursion ε a b c (u^2/2) Z W (-l) r := by
    refine ⟨neg_neg_of_pos hl,hr,hj,by simp [Z,join,hu],by simp [Z,W,join,hu,hv],
      by simp [Z,join,neg_nonpos.mpr hl.le,U,hL],by simp [Z,join,hr.not_ge,hR],?_⟩
    intro j hj'
    unfold Z join
    split
    · next h => exact hq _ ⟨by linarith,by linarith [hj'.1]⟩
    · next h => exact hp _ ⟨(lt_of_not_ge h).le,hj'.2⟩
  exact ⟨W (-l),-W r,Z,W,-l,r,h,rfl,rfl⟩

theorem Excursion.higher (e : Excursion ε a b c t X Y l r)
    (hl : 0 < Y l) (hr : Y r < 0) (hv : t < v) : v ∈ heights ε a b c := by
  have hx := e.positive 0 ⟨e.left,e.right⟩
  have hp : 0 < 2 * v := by nlinarith [e.peak]
  let u := Real.sqrt (2*v)
  have hu : u^2 = 2*v := Real.sq_sqrt hp.le
  have ht : X 0 < u := by nlinarith [e.peak,show 0 < u from Real.sqrt_pos.mpr hp]
  have h' : Arrives (-ε) a b c u := e.reverse.higher_arrives
    (by simpa using hr) (by simpa using hl) (by simpa using ht)
  have hm := arrivals_height (e.higher_arrives hl hr ht) h'
  rwa [show u^2/2 = v by linarith] at hm

end
end Septic.Axis
end
