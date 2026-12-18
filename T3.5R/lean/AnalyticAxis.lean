import AnalyticPicard

/-! Physical first axis hits and the signed sum of their ordinates.
Time zero is the positive turning point. The variable data are
(epsilon, a, b, c) and the height t = x²/2. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.AnalyticFlow

variable {l : Tail} {s r : ℝ} {z : Point} {f : ℝ → Point}

theorem Segment.frozen (h : Segment l s z f) (hr : r ∈ uIcc 0 s) :
    (f r).1 = z.1 := by
  have hd (j) (hj : j ∈ uIcc 0 s) :
      HasDerivWithinAt (fun q => (f q).1) (0 : Knobs) (uIcc 0 s) j :=
    ((ContinuousLinearMap.fst ℝ Knobs (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt j
      (h.2 j hj)).hasDerivWithinAt
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : Knobs)) (C := 0) hd (fun _ _ => by simp)
    (convex_uIcc 0 s) left_mem_uIcc hr
  simpa [h.1,sub_eq_zero] using he

theorem Segment.planar (h : Segment l s z f) (hr : r ∈ uIcc 0 s) :
    HasDerivAt (fun j => (f j).2)
      ((f r).2.2 - friction l z.1 (f r).2.1, -(f r).2.1) r := by
  rw [← h.frozen hr]
  exact (ContinuousLinearMap.snd ℝ Knobs (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r (h.2 r hr)

theorem scaled_mem {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (s : ℝ) : u*s ∈ uIcc 0 s := by
  rcases le_total 0 s with hs | hs
  · rw [uIcc_of_le hs]
    exact ⟨mul_nonneg hu.1 hs, mul_le_of_le_one_left hs hu.2⟩
  · rw [uIcc_of_ge hs]
    exact ⟨by nlinarith [hu.2], mul_nonpos_of_nonneg_of_nonpos hu.1 hs⟩

/-- The normalized time belongs to [0,1) in either direction. -/
structure First (l : Tail) (z : Point) (s : ℝ) : Prop where
  existsPath : available l (s,z)
  hit : (state l (s,z)).2.1 = 0
  transverse : (state l (s,z)).2.2 ≠ 0
  positive : ∀ u ∈ Ico (0:ℝ) 1, 0 < (state l (u*s,z)).2.1

theorem First.persist (h : First l z s) :
    ∃ τ : Point → ℝ, τ z = s ∧ ContDiffAt ℝ ω τ z ∧
      ContDiffAt ℝ ω (fun w => state l (τ w,w)) z ∧
      ∀ᶠ w in 𝓝 z, First l w (τ w) := by
  obtain ⟨f,hf⟩ := h.existsPath
  change Segment l s z f at hf
  obtain ⟨T,ht,hc,hstate,hh,hu⟩ :=
    hf.axis (by rw [← hf.eval]; exact h.hit) (by rw [← hf.eval]; exact h.transverse)
  have hn : ∀ᶠ v in 𝓝 z, ∀ w ∈ Icc (0 : ℝ) 1,
      (state l (w * T v,v)).2.1 = 0 → T v = w * T v := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro w hw
    have hp : Tendsto (fun q : Point × ℝ => (q.2 * T q.1,q.1)) (𝓝 (z,w)) (𝓝 (w*s,z)) := by
      rw [← ht]
      exact ((continuousAt_snd.mul (hc.continuousAt.comp continuousAt_fst)).prodMk
        continuousAt_fst).tendsto
    rcases hw.2.eq_or_lt with he | hl
    · subst w
      rw [one_mul] at hp
      exact (hp.eventually hu).mono fun _ hz => hz.mp
    · have he := (hf.restrict (scaled_mem hw s)).smooth.1.snd.fst.continuousAt.eventually_ne
        (h.positive w ⟨hw.1,hl⟩).ne'
      exact (hp.eventually he).mono fun _ hz hzero => (hz hzero).elim
  have hpos : 0 < z.2.1 := by
    simpa [state_zero] using h.positive 0 ⟨le_rfl,zero_lt_one⟩
  have h₀ : ∀ᶠ v in 𝓝 z, 0 < v.2.1 :=
    continuousAt_snd.fst.eventually (eventually_gt_nhds hpos)
  have hne : ∀ᶠ v in 𝓝 z, (state l (T v,v)).2.2 ≠ 0 :=
    hstate.snd.snd.continuousAt.eventually_ne (by rw [ht]; exact h.transverse)
  refine ⟨T,ht,hc,hstate,?_⟩
  filter_upwards [hn,hh,h₀,hne] with v hv hv' hv₀ hvn
  refine ⟨hv'.1,hv'.2,hvn,?_⟩
  intro u hu'
  obtain ⟨g,hg⟩ := hv'.1
  change Segment l (T v) v g at hg
  have ht' : T v ≠ 0 := by
    intro he
    have hh' := hv'.2
    rw [he,state_zero] at hh'
    exact hv₀.ne' hh'
  let X := fun q => (state l (q * T v,v)).2.1
  have hx : ContinuousOn X (Icc 0 u) := by
    intro q hq
    have hm := scaled_mem (show q ∈ Icc (0:ℝ) 1 from ⟨hq.1,hq.2.trans hu'.2.le⟩) (T v)
    have hp : ContinuousAt (fun a => (a*T v,v)) q := by fun_prop
    exact ((hg.restrict hm).smooth.1.snd.fst.continuousAt.comp
      (f := fun a => (a*T v,v)) hp).continuousWithinAt
  change 0 < X u
  by_contra! hn'
  have hp : 0 < X 0 := by simpa [X,state_zero] using hv₀
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hu'.1 hx
    (show (0:ℝ) ∈ Icc (X u) (X 0) from ⟨hn',hp.le⟩)
  have hq' := hq.2.trans_lt hu'.2
  have he' := hv q ⟨hq.1,hq'.le⟩ he
  exact hq'.ne (mul_right_cancel₀ ht' (he'.symm.trans (one_mul _).symm))

abbrev Data := Knobs × ℝ

def peak (l : Tail) (p : Data) : Point :=
  (p.1, Real.sqrt (2*p.2), friction l p.1 (Real.sqrt (2*p.2)))

theorem peak_smooth {p : Data} (l : Tail) (ht : 0 < p.2) :
    ContDiffAt ℝ ω (peak l) p := by
  let X := fun q : Data => Real.sqrt (2*q.2)
  have hx : ContDiffAt ℝ ω X p :=
    (show ContDiffAt ℝ ω (fun q : Data => 2*q.2) p by fun_prop).sqrt (mul_pos two_pos ht).ne'
  have hh := (smooth_high l ω).contDiffAt.comp p hx
  change ContDiffAt ℝ ω (fun q : Data => (q.1,X q,friction l q.1 (X q))) p
  unfold friction
  exact contDiffAt_fst.prodMk (hx.prodMk (contDiffAt_fst.fst.mul
    (((hh.add (contDiffAt_fst.snd.fst.mul (hx.pow 5))).add
      (contDiffAt_fst.snd.snd.fst.mul (hx.pow 3))).add
      (contDiffAt_fst.snd.snd.snd.mul hx))))

def ordinate (l : Tail) (j : ℝ) (p : Data) := (state l (j,peak l p)).2.2

theorem first_ordinate {p : Data} (ht : 0 < p.2) (h : First l (peak l p) s) :
    ∃ T : Data → ℝ, T p = s ∧ ContDiffAt ℝ ω T p ∧
      ContDiffAt ℝ ω (fun w => ordinate l (T w) w) p ∧
      ∀ᶠ w in 𝓝 p, First l (peak l w) (T w) := by
  obtain ⟨τ,hτ,hc,ho,he⟩ := h.persist
  have hp := peak_smooth l ht
  exact ⟨τ ∘ peak l,hτ,hc.comp p hp,(ho.comp p hp).snd.snd,hp.continuousAt.eventually he⟩

/-- Jointly analytic displacement through two actual transverse first hits.
The second ordinate is signed, so the displacement is their sum. -/
theorem peak_displacement {p : Data} (ht : 0 < p.2) (hs : s < 0) (hr : 0 < r)
    (h : First l (peak l p) s) (k : First l (peak l p) r) :
    ∃ L R : Data → ℝ, L p = s ∧ R p = r ∧
      AnalyticAt ℝ L p ∧ AnalyticAt ℝ R p ∧
      AnalyticAt ℝ (fun w => ordinate l (L w) w + ordinate l (R w) w) p ∧
      ∀ᶠ w in 𝓝 p, L w < 0 ∧ 0 < R w ∧ First l (peak l w) (L w) ∧ First l (peak l w) (R w) := by
  obtain ⟨L,hL,hc,ho,hf⟩ := first_ordinate ht h
  obtain ⟨R,hR,hc',ho',hf'⟩ := first_ordinate ht k
  refine ⟨L,R,hL,hR,hc.analyticAt,hc'.analyticAt,(ho.add ho').analyticAt,?_⟩
  filter_upwards [hf,hf',hc.continuousAt.eventually (eventually_lt_nhds (hL.trans_lt hs)),
    hc'.continuousAt.eventually (eventually_gt_nhds (hr.trans_eq hR.symm))] with w ha hb h₁ h₂
  exact ⟨h₁,h₂,ha,hb⟩


/-- A physical event uses only the planar equation and the prescribed constants.
The time can be negative, and the final ordinate carries its sign. -/
def PhysicalHit (l : Tail) (z : Point) (s d : ℝ) : Prop :=
  ∃ x : ℝ → ℝ × ℝ, x 0 = z.2 ∧
    (∀ j ∈ uIcc 0 s, HasDerivAt x ((x j).2 - friction l z.1 (x j).1, -(x j).1) j) ∧
    (x s).1 = 0 ∧ (x s).2 = d ∧ d ≠ 0 ∧ ∀ u ∈ Ico (0:ℝ) 1, 0 < (x (u*s)).1

theorem physical_iff {d : ℝ} :
    PhysicalHit l z s d ↔ First l z s ∧ (state l (s,z)).2.2 = d := by
  constructor
  · rintro ⟨x,h₀,hd,hx,hy,hn,hp⟩
    have h : Segment l s z (fun j => (z.1,x j)) := by
      refine ⟨Prod.ext rfl h₀,?_⟩
      intro j hj
      exact (hasDerivAt_const j z.1).prodMk (hd j hj)
    refine ⟨⟨⟨_,h⟩,?_,?_,?_⟩,?_⟩
    · rw [h.eval]
      exact hx
    · rw [h.eval]
      exact fun he => hn (hy.symm.trans he)
    · intro u hu
      rw [(h.restrict (scaled_mem (Ico_subset_Icc_self hu) s)).eval]
      exact hp u hu
    · rw [h.eval]
      exact hy
  · rintro ⟨h,he⟩
    obtain ⟨f,hf⟩ := h.existsPath
    change Segment l s z f at hf
    refine ⟨fun j => (f j).2,congrArg Prod.snd hf.1,fun _ hj => hf.planar hj,?_,?_,?_,?_⟩
    · change (f s).2.1 = 0
      rw [← hf.eval]
      exact h.hit
    · change (f s).2.2 = d
      rw [← hf.eval]
      exact he
    · rw [← he]
      exact h.transverse
    · intro u hu
      change 0 < (f (u*s)).2.1
      rw [← (hf.restrict (scaled_mem (Ico_subset_Icc_self hu) s)).eval]
      exact h.positive u hu

/-- In either time direction the first zero is unique, even when later
transverse crossings exist. -/
theorem First.unique (h : First l z s) (k : First l z r) (hp : 0 < s*r) : s = r := by
  have hs := left_ne_zero_of_mul hp.ne'
  have hr := right_ne_zero_of_mul hp.ne'
  have hd : 0 < s/r := by
    rw [← mul_div_mul_right _ _ hr]
    exact div_pos hp (mul_self_pos.mpr hr)
  rcases lt_trichotomy (s/r) 1 with hl | he | hg
  · have e := k.positive (s/r) ⟨hd.le,hl⟩
    rw [div_mul_cancel₀ _ hr,h.hit] at e
    exact (lt_irrefl _ e).elim
  · have e := div_mul_cancel₀ s hr
    rw [he,one_mul] at e
    exact e.symm
  · have hi : r/s ∈ Ico (0:ℝ) 1 := by
      rw [← inv_div]
      exact ⟨(inv_pos.mpr hd).le,inv_lt_one_of_one_lt₀ hg⟩
    have e := h.positive _ hi
    rw [div_mul_cancel₀ _ hs,k.hit] at e
    exact (lt_irrefl _ e).elim

/-- The graph and its domain are defined in terms of two planar solutions. -/
def Graph (l : Tail) (p : Data) (d : ℝ) : Prop :=
  0 < p.2 ∧ ∃ s r u v, s < 0 ∧ 0 < r ∧
    PhysicalHit l (peak l p) s u ∧ PhysicalHit l (peak l p) r v ∧ d = u+v

def domain (l : Tail) : Set Data := {p | ∃ d, Graph l p d}
def displacement (l : Tail) (p : Data) : ℝ := Classical.epsilon (Graph l p)

variable {p : Data} {d e : ℝ}

theorem Graph.unique (h : Graph l p d) (k : Graph l p e) : d = e := by
  obtain ⟨_,s,r,u,v,hs,hr,a,b,rfl⟩ := h
  obtain ⟨_,s',r',u',v',hs',hr',a',b',rfl⟩ := k
  obtain ⟨ha,hu⟩ := physical_iff.mp a
  obtain ⟨hb,hv⟩ := physical_iff.mp b
  obtain ⟨ha',hu'⟩ := physical_iff.mp a'
  obtain ⟨hb',hv'⟩ := physical_iff.mp b'
  have es := ha.unique ha' (mul_pos_of_neg_of_neg hs hs')
  have er := hb.unique hb' (mul_pos hr hr')
  rw [← hu,← hv,es,er,hu',hv']

theorem graph_iff : Graph l p d ↔ p ∈ domain l ∧ displacement l p = d := by
  constructor
  · intro h
    exact ⟨⟨_,h⟩,Graph.unique (Classical.epsilon_spec (p := Graph l p) ⟨_,h⟩) h⟩
  · rintro ⟨hp,rfl⟩
    exact Classical.epsilon_spec (p := Graph l p) hp

/-- The actual displacement agrees locally with the analytic branch. -/
theorem regular (hp : p ∈ domain l) :
    (∀ᶠ w in 𝓝 p, w ∈ domain l) ∧ AnalyticAt ℝ (displacement l) p := by
  obtain ⟨d,ht,s,r,u,v,hs,hr,h,k,_⟩ := hp
  obtain ⟨L,R,_,_,_,_,ha,he⟩ := peak_displacement ht hs hr
    (physical_iff.mp h).1 (physical_iff.mp k).1
  have h₀ : ∀ᶠ w in 𝓝 p, 0 < w.2 := continuousAt_snd.eventually (eventually_gt_nhds ht)
  have hg : ∀ᶠ w in 𝓝 p, Graph l w (ordinate l (L w) w + ordinate l (R w) w) := by
    filter_upwards [he,h₀] with w hw hw₀
    exact ⟨hw₀,L w,R w,_,_,hw.1,hw.2.1,physical_iff.mpr ⟨hw.2.2.1,rfl⟩,
      physical_iff.mpr ⟨hw.2.2.2,rfl⟩,rfl⟩
  exact ⟨hg.mono fun _ hw => ⟨_,hw⟩,ha.congr (hg.mono fun _ hw => (graph_iff.mp hw).2.symm)⟩

theorem domain_open (l : Tail) : IsOpen (domain l) :=
  isOpen_iff_mem_nhds.mpr fun _ hp => (regular hp).1

theorem displacement_analytic (l : Tail) :
    AnalyticOnNhd ℝ (displacement l) (domain l) := fun _ hp => (regular hp).2

end Rotor.AnalyticFlow
