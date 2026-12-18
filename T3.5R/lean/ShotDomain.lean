module
public import EndpointChart
public import Closing

@[expose] public section
/-!
# The intrinsic domain of transverse right arcs

We identify a right arc by peak height, without choosing a priori a global
flow or endpoint times. A local joint C³ extension around each realized
arc suffices to obtain an open domain and regular endpoint functions.
-/

open Set Filter
open scoped Topology
namespace Septic.Axis
open Septic.Physical
noncomputable section

/-- A positive excursion of the original vector field, centered in time
at the stationary point of prescribed height t. -/
structure Excursion (ε a b c t : ℝ) (x y : ℝ → ℝ) (l r : ℝ) : Prop where
  left : l < 0
  right : 0 < r
  ode : ∀ s ∈ Icc l r, SolvesAt ε a b c x y s
  peak : x 0 ^ 2 / 2 = t
  turn : y 0 = ε * F a b c (x 0)
  start : x l = 0
  finish : x r = 0
  positive : ∀ s ∈ Ioo l r, 0 < x s

def realized (ε a b c t u v : ℝ) : Prop :=
  ∃ x y l r, Excursion ε a b c t x y l r ∧ y l = u ∧ -y r = v

def heights (ε a b c : ℝ) : Set ℝ := {t | ∃ u v, realized ε a b c t u v}

variable {ε a b c t u v w z l r L R : ℝ} {x y X Y : ℝ → ℝ}

theorem right_iff : Right ε a b c u v ↔ ∃ t, realized ε a b c t u v := by
  constructor
  · rintro ⟨x,y,l,r,hlr,hode,hx,hy,hX,hY,hpos⟩
    have hc : ContinuousOn x (Icc l r) :=
      fun s hs => (hode s hs).dx.continuousAt.continuousWithinAt
    obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr.le) hc
    obtain ⟨q, hq, hq'⟩ := exists_between hlr
    have hp := (hpos q ⟨hq,hq'⟩).trans_le (hm (show q ∈ Icc l r from ⟨hq.le,hq'.le⟩))
    have hl : l < s := hs.1.lt_of_ne (fun e => hp.ne' (e ▸ hx))
    have hr : s < r := hs.2.lt_of_ne (fun e => hp.ne' (e.symm ▸ hX))
    have hmax : IsLocalMax x s := hm.isLocalMax (Icc_mem_nhds hl hr)
    have he := sub_eq_zero.mp (hmax.hasDerivAt_eq_zero (hode s hs).dx)
    refine ⟨x s ^ 2 / 2, fun p => x (p+s), fun p => y (p+s), l-s, r-s,
      ⟨sub_neg.mpr hl, sub_pos.mpr hr, ?_, by rw [zero_add], by rw [zero_add]; exact he,
       by rw [sub_add_cancel]; exact hx, by rw [sub_add_cancel]; exact hX, ?_⟩,
      by simpa only [sub_add_cancel] using hy, by simp only [sub_add_cancel, hY, neg_neg]⟩
    · intro p hp
      exact (hode (p+s) ⟨by linarith [hp.1],by linarith [hp.2]⟩).shift
    · intro p hp
      exact hpos _ ⟨by linarith [hp.1],by linarith [hp.2]⟩
  · rintro ⟨t,x,y,l,r,h,rfl,rfl⟩
    exact ⟨x,y,l,r,h.left.trans h.right,h.ode,h.start,rfl,h.finish,(neg_neg _).symm,h.positive⟩

theorem Excursion.overlap (h : Excursion ε a b c t x y l r)
    (k : Excursion ε a b c t X Y L R) :
    EqOn (fun s => (x s,y s)) (fun s => (X s,Y s)) (Icc (max l L) (min r R)) := by
  let Z := fun s => (x s,y s)
  let W := fun s => (X s,Y s)
  let J := Icc (max l L) (min r R)
  have hp := h.positive 0 ⟨h.left,h.right⟩
  have hq := k.positive 0 ⟨k.left,k.right⟩
  have he : x 0 = X 0 := by nlinarith [h.peak,k.peak]
  have hf : y 0 = Y 0 := by rw [h.turn, k.turn, he]
  have hz (s) (hs : s ∈ J) := h.ode s
    ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
  have hw (s) (hs : s ∈ J) := k.ode s
    ⟨(le_max_right _ _).trans hs.1, hs.2.trans (min_le_right _ _)⟩
  have zc : ContinuousOn Z J := fun s hs => (hz s hs).vector.continuousAt.continuousWithinAt
  have wc : ContinuousOn W J := fun s hs => (hw s hs).vector.continuousAt.continuousWithinAt
  have hc : IsCompact (Z '' J ∪ W '' J) :=
    (isCompact_Icc.image_of_continuousOn zc).union (isCompact_Icc.image_of_continuousOn wc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (field_C1 ε a b c).locallyLipschitz.locallyLipschitzOn
  have hzero : (0:ℝ) ∈ Ioo (max l L) (min r R) :=
    ⟨max_lt h.left k.left,lt_min h.right k.right⟩
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => field ε a b c)
    (s := fun _ => Z '' J ∪ W '' J) (fun _ _ => hK) hzero
    zc (fun s hs => (hz s (Ioo_subset_Icc_self hs)).vector)
    (fun s hs => Or.inl (mem_image_of_mem Z (Ioo_subset_Icc_self hs)))
    wc (fun s hs => (hw s (Ioo_subset_Icc_self hs)).vector)
    (fun s hs => Or.inr (mem_image_of_mem W (Ioo_subset_Icc_self hs))) (Prod.ext he hf)

theorem Excursion.times (h : Excursion ε a b c t x y l r)
    (k : Excursion ε a b c t X Y L R) : l = L ∧ r = R := by
  have hm := max_lt h.left k.left
  have hn := lt_min h.right k.right
  have he := h.overlap k
  have h₁ := (Prod.mk.inj (he (left_mem_Icc.mpr (hm.trans hn).le))).1
  have h₂ := (Prod.mk.inj (he (right_mem_Icc.mpr (hm.trans hn).le))).1
  constructor
  · rcases lt_trichotomy l L with lt | eq | gt
    · rw [max_eq_right lt.le,k.start] at h₁
      exact ((h.positive L ⟨lt,k.left.trans h.right⟩).ne' h₁).elim
    · exact eq
    · rw [max_eq_left gt.le,h.start] at h₁
      exact ((k.positive l ⟨gt,h.left.trans k.right⟩).ne h₁).elim
  · rcases lt_trichotomy r R with lt | eq | gt
    · rw [min_eq_left lt.le,h.finish] at h₂
      exact ((k.positive r ⟨k.left.trans h.right,lt⟩).ne h₂).elim
    · exact eq
    · rw [min_eq_right gt.le,k.finish] at h₂
      exact ((h.positive R ⟨h.left.trans k.right,gt⟩).ne' h₂).elim

theorem endpoint_unique (h : realized ε a b c t u v) (k : realized ε a b c t w z) :
    u = w ∧ v = z := by
  obtain ⟨x,y,l,r,h,rfl,rfl⟩ := h
  obtain ⟨X,Y,L,R,k,rfl,rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := h.times k
  have he := h.overlap k
  rw [max_self,min_self] at he
  have hlr := (h.left.trans h.right).le
  exact ⟨(Prod.mk.inj (he (left_mem_Icc.mpr hlr))).2,
    congrArg Neg.neg (Prod.mk.inj (he (right_mem_Icc.mpr hlr))).2⟩


/-- The sole continuation input used below. Each realized height must
have a physical family on a neighborhood of its closed segment. Joint
regularity is required locally in the two nonsingular physical variables.
No compatibility between extensions at different heights is assumed. -/
def ExtendsAt (ε a b c t : ℝ) : Prop :=
  ∃ (X Y : ℝ → ℝ → ℝ) (l r : ℝ),
    Excursion ε a b c t (fun s => X s t) (fun s => Y s t) l r ∧
    (∀ᶠ v in 𝓝 t, X 0 v ^ 2 / 2 = v ∧ Y 0 v = ε * F a b c (X 0 v)) ∧
    ∀ s ∈ Icc l r, ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t), FamilyAt ε a b c X Y p.1 p.2

theorem Tube.realizes {X Y : ℝ → ℝ → ℝ}
    (h : Tube ε a b c X Y x y t) :
    realized ε a b c t (upper Y x t) (lower Y y t) :=
  ⟨fun s => X s t,fun s => Y s t,x t,y t,⟨h.left,h.right,
    fun s hs => (h.family s hs).ode.self_of_nhds,h.peak,h.turn,h.start,h.finish,h.positive⟩,
    rfl,rfl⟩

theorem keep_positive (hl : l < 0) (hr : 0 < r)
    (h0 : 0 < x 0) (hc : ContinuousOn x (Icc l r))
    (ha : ∀ w ∈ Icc (0:ℝ) 1, x (w*l) = 0 → l = w*l)
    (hb : ∀ w ∈ Icc (0:ℝ) 1, x (w*r) = 0 → r = w*r) :
    ∀ s ∈ Ioo l r, 0 < x s := by
  have hn (z) (hz : z ∈ Ioo l r) : x z ≠ 0 := by
    intro he
    rcases le_total z 0 with hz' | hz'
    · have hmem : z/l ∈ Icc (0:ℝ) 1 := ⟨div_nonneg_of_nonpos hz' hl.le,
        (div_le_iff_of_neg hl).mpr (by simpa using hz.1.le)⟩
      have h₁ := div_mul_cancel₀ z hl.ne
      exact hz.1.ne ((ha _ hmem (by rwa [h₁])).trans h₁)
    · have hmem : z/r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hz' hr.le,
        (div_le_iff₀ hr).mpr (by simpa using hz.2.le)⟩
      have h₁ := div_mul_cancel₀ z hr.ne'
      exact hz.2.ne' ((hb _ hmem (by rwa [h₁])).trans h₁)
  intro s hs
  by_contra! hneg
  rcases le_total s 0 with hs' | hs'
  · obtain ⟨q,hq,he⟩ := intermediate_value_Icc hs' (hc.mono (Icc_subset_Icc hs.1.le hr.le))
      (show (0:ℝ) ∈ Icc (x s) (x 0) from ⟨hneg,h0.le⟩)
    exact hn q ⟨hs.1.trans_le hq.1,hq.2.trans_lt hr⟩ he
  · obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hs' (hc.mono (Icc_subset_Icc hl.le hs.2.le))
      (show (0:ℝ) ∈ Icc (x s) (x 0) from ⟨hneg,h0.le⟩)
    exact hn q ⟨hl.trans_le hq.1,hq.2.trans_lt hs.2⟩ he

theorem moving_interval {P : ℝ → ℝ → Prop} (hlt : x t < y t)
    (hx : ContinuousAt x t) (hy : ContinuousAt y t)
    (h : ∀ s ∈ Icc (x t) (y t), ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t), P p.1 p.2) :
    ∀ᶠ v in 𝓝 t, ∀ s ∈ Icc (x v) (y v), P s v := by
  let g := fun v w => x v + w * (y v - x v)
  have he : ∀ᶠ v in 𝓝 t, ∀ w ∈ Icc (0:ℝ) 1, P (g v w) v := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro w hw
    have hmem : g t w ∈ Icc (x t) (y t) := by
      unfold g
      constructor <;> nlinarith [hw.1,hw.2]
    have hp : ContinuousAt (fun p : ℝ × ℝ => (g p.1 p.2,p.1)) (t,w) := by
      have h₁ : ContinuousAt (fun p : ℝ × ℝ => x p.1) (t,w) := hx.comp continuousAt_fst
      have h₂ : ContinuousAt (fun p : ℝ × ℝ => y p.1) (t,w) := hy.comp continuousAt_fst
      exact (h₁.add (continuousAt_snd.mul (h₂.sub h₁))).prodMk continuousAt_fst
    exact hp.tendsto.eventually (h _ hmem)
  filter_upwards [he,hx.eventually_lt hy hlt] with v hv hlt'
  intro s hs
  have hd := sub_pos.mpr hlt'
  have hm : (s-x v)/(y v-x v) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs.1) hd.le, (div_le_iff₀ hd).mpr (by linarith [hs.2])⟩
  have hg := hv _ hm
  unfold g at hg
  rwa [div_mul_cancel₀ _ hd.ne',add_sub_cancel] at hg

theorem ExtendsAt.tube (e : ExtendsAt ε a b c t) :
    ∃ (X Y : ℝ → ℝ → ℝ) (A B : ℝ → ℝ), ∀ᶠ v in 𝓝 t, Tube ε a b c X Y A B v := by
  obtain ⟨X,Y,l,r,h,hp,hf⟩ := e
  have h₀ : Tube ε a b c X Y (fun _ => l) (fun _ => r) t :=
    ⟨h.left,h.right,fun s hs => (hf s hs).self_of_nhds,h.peak,h.turn,h.start,h.finish,h.positive⟩
  obtain ⟨hL,hR⟩ := h₀.shots (hp.mono fun _ hv => hv.1)
  obtain ⟨A,hA,hAC,hAz,hAu⟩ := (hL.family _ right_mem_uIcc).solve_time h.start hL.transverse
  obtain ⟨B,hB,hBC,hBz,hBu⟩ := (hR.family _ right_mem_uIcc).solve_time h.finish hR.transverse
  have ha : A t = l := hA
  have hb : B t = r := hB
  have lat := ha.trans_lt h.left
  have rbt := h.right.trans_eq hb.symm
  have hm := moving_interval (P := fun s v => FamilyAt ε a b c X Y s v)
    (lat.trans rbt) hAC.continuousAt hBC.continuousAt (by rw [ha,hb];exact hf)
  have hpos : 0 < X 0 t := h.positive _ ⟨h.left,h.right⟩
  have h0 := (h₀.family 0 ⟨h.left.le,h.right.le⟩).slice.1.continuousAt.eventually
    (eventually_gt_nhds hpos)
  refine ⟨X,Y,A,B,?_⟩
  filter_upwards [hAC.continuousAt.eventually (eventually_lt_nhds lat),
    hBC.continuousAt.eventually (eventually_gt_nhds rbt), hm, hp, hAz, hBz, h0,
    hL.no_earlier hA hAC.continuousAt hAu, hR.no_earlier hB hBC.continuousAt hBu]
    with v hl hr hsol hh h1 h2 hv hu hw
  exact ⟨hl,hr,hsol,hh.1,hh.2,h1,h2,keep_positive (x := fun z => X z v) hl hr hv
    (fun z hz => (hsol z hz).ode.self_of_nhds.dx.continuousAt.continuousWithinAt) hu hw⟩

/-- The axis distances are intrinsic even when charts are only given locally. -/
def ends (ε a b c t : ℝ) : ℝ × ℝ :=
  Classical.epsilon (fun p : ℝ × ℝ => realized ε a b c t p.1 p.2)

def topEnd (ε a b c t : ℝ) := (ends ε a b c t).1
def botEnd (ε a b c t : ℝ) := (ends ε a b c t).2

theorem ends_real (ht : t ∈ heights ε a b c) :
    realized ε a b c t (topEnd ε a b c t) (botEnd ε a b c t) := by
  obtain ⟨u,v,h⟩ := ht
  exact Classical.epsilon_spec (p := fun p : ℝ × ℝ => realized ε a b c t p.1 p.2) ⟨(u,v), h⟩

theorem ExtendsAt.regular (e : ExtendsAt ε a b c t) :
    heights ε a b c ∈ 𝓝 t ∧
    ContDiffAt ℝ 3 (topEnd ε a b c) t ∧ 0 < topEnd ε a b c t ∧ 0 < deriv (topEnd ε a b c) t ∧
    ContDiffAt ℝ 3 (botEnd ε a b c) t ∧ 0 < botEnd ε a b c t ∧ 0 < deriv (botEnd ε a b c) t := by
  obtain ⟨X,Y,A,B,h⟩ := e.tube
  have hn : ∀ᶠ v in 𝓝 t, v ∈ heights ε a b c := h.mono fun _ hv => ⟨_,_,hv.realizes⟩
  have he := (h.and hn).mono fun _ hv => endpoint_unique (ends_real hv.2) hv.1.realizes
  have ha : topEnd ε a b c =ᶠ[𝓝 t] upper Y A := he.mono fun _ hv => hv.1
  have hb : botEnd ε a b c =ᶠ[𝓝 t] lower Y B := he.mono fun _ hv => hv.2
  obtain ⟨ac,ap,ad,bc,bp,bd⟩ := distances_at h
  exact ⟨hn, ac.congr_of_eventuallyEq ha, by rw [ha.eq_of_nhds]; exact ap,
    by rw [ha.deriv_eq]; exact ad, bc.congr_of_eventuallyEq hb,
    by rw [hb.eq_of_nhds]; exact bp, by rw [hb.deriv_eq]; exact bd⟩

theorem chart_of_local (hi : (heights ε a b c).OrdConnected)
    (h : ∀ t ∈ heights ε a b c, ExtendsAt ε a b c t) :
    Chart ε a b c (heights ε a b c) (topEnd ε a b c) (botEnd ε a b c) := by
  have he t (ht : t ∈ heights ε a b c) := (h t ht).regular
  refine ⟨hi,isOpen_iff_mem_nhds.mpr (fun t ht => (he t ht).1),
    ⟨fun t ht => regular_of_c3 (he t ht).2.1, fun t ht => (he t ht).2.2.1,
      fun t ht => (he t ht).2.2.2.1⟩,
    ⟨fun t ht => regular_of_c3 (he t ht).2.2.2.2.1, fun t ht => (he t ht).2.2.2.2.2.1,
      fun t ht => (he t ht).2.2.2.2.2.2⟩,?_⟩
  intro u v
  rw [right_iff]
  constructor
  · rintro ⟨t,hv⟩
    have ht : t ∈ heights ε a b c := ⟨u,v,hv⟩
    exact ⟨t,ht,endpoint_unique (ends_real ht) hv⟩
  · rintro ⟨t,ht,rfl,rfl⟩
    exact ⟨t,ends_real ht⟩

end
end Septic.Axis
end
