import ReleaseExtraImpact

/-! A strict comparison of the axis and turning thresholds. The comparison
uses the sum of the two inverse branch distances and needs no sign condition
on the energy rate. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t : ℝ}

def branchSum (μ : Model) (t h : ℝ) := (A μ h t + B μ h t)^2 + 8*h

theorem live.branchSum_deriv (H : live μ t) {h : ℝ} (hh : h ∈ Ioo 0 t) :
    HasDerivAt (branchSum μ t)
      (-2 * (A μ h t - B μ h t)^2 / (A μ h t * B μ h t)) h := by
  have D := H.levels hh
  have hi := left_mem_Ico.mpr hh.2
  have ha := D.positiveA h hi
  have hb := D.positiveB h hi
  obtain ⟨da,db⟩ := D.first hi
  refine (((da.height.add db.height).pow 2).add
    ((hasDerivAt_id' h).const_mul 8)).congr_deriv ?_
  simp only [Pi.add_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

private theorem live.sum_decreases (H : live μ t) {d : ℝ} (hd : d ∈ Ioo 0 t) :
    AntitoneOn (branchSum μ t) (Icc 0 d) := by
  obtain ⟨ha,hb⟩ := H.branches hd
  have hA : ContinuousOn (fun h => A μ h t) (Icc 0 d) :=
    fun h hh => ((ha.patch h hh).distances hh).1
  have hB : ContinuousOn (fun h => B μ h t) (Icc 0 d) :=
    fun h hh => ((hb.patch h hh).distances hh).1
  have hcont : ContinuousOn (branchSum μ t) (Icc 0 d) :=
    ((hA.add hB).pow 2).add (continuousOn_const.mul continuousOn_id)
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
  · rw [interior_Icc]
    exact fun _ hh =>
      (H.branchSum_deriv ⟨hh.1,hh.2.trans hd.2⟩).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro h hh
  rw [(H.branchSum_deriv (h := h) ⟨hh.1,hh.2.trans hd.2⟩).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (mul_pos (ha.pos _ (Ioo_subset_Icc_self hh)) (hb.pos _ (Ioo_subset_Icc_self hh))).le

private theorem live.sum_lower (H : live μ t) {h : ℝ} (hh : h ∈ Ico 0 t) :
    8*t ≤ branchSum μ t h := by
  by_contra! hlt
  have hm : max h (branchSum μ t h / 8) < t := max_lt hh.2 (by linarith)
  obtain ⟨d,hd,hd'⟩ := exists_between hm
  obtain ⟨hhd,hs⟩ := max_lt_iff.mp hd
  have hd₀ := hh.1.trans_lt hhd
  have hu := H.sum_decreases ⟨hd₀,hd'⟩ (show h ∈ Icc 0 d from ⟨hh.1,hhd.le⟩)
    (right_mem_Icc.mpr hd₀.le) hhd.le
  have hb : 8*d ≤ branchSum μ t d := le_add_of_nonneg_left (sq_nonneg _)
  linarith only [hu,hb,hs]

private theorem nonflat (h : Admissible μ) (ht : 0 < t)
    (hz : ∀ x ∈ Ioo 0 t, k μ x = 0) : False := by
  have hP (z : ℝ) (h₁ : z ∈ Ioo 0 t) : polynomial μ z = 0 := by
    have he := hz (z/2) ⟨half_pos h₁.1,by linarith [h₁.1,h₁.2]⟩
    rw [k,T35.Shape.k,mul_div_cancel₀ _ two_ne_zero] at he
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right
      (Real.sqrt_pos.mpr h₁.1).ne')).resolve_left μ.positive.ne'
  have J := OddJet.profile_jet μ.tail μ.a μ.b μ.c μ.shape
  have hp (z : ℝ) (h₁ : z ∈ Ioo 0 t) : OddJet.P₁ μ.tail μ.a μ.b z = 0 := by
    have e : polynomial μ =ᶠ[𝓝 z] fun _ => 0 :=
      (eventually_mem_set.mpr (Ioo_mem_nhds h₁.1 h₁.2)).mono hP
    exact (J.dP z h₁.1).unique ((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq e)
  have hq (z : ℝ) (h₁ : z ∈ Ioo 0 t) : OddJet.P₂ μ.tail μ.a z = 0 := by
    have e : OddJet.P₁ μ.tail μ.a μ.b =ᶠ[𝓝 z] fun _ => 0 :=
      (eventually_mem_set.mpr (Ioo_mem_nhds h₁.1 h₁.2)).mono hp
    exact (J.dp z h₁.1).unique ((hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq e)
  obtain ⟨z,hz₁,hz₂⟩ := exists_between ht
  obtain ⟨u,hu₁,hu₂⟩ := exists_between hz₁
  have hs := OddRoots.strictly h.1 h.2 μ.shape μ.a μ.b μ.c
  exact (hs (mem_Ioi.mpr hu₁) (mem_Ioi.mpr hz₁) hu₂).ne
    ((hq u ⟨hu₁,hu₂.trans hz₂⟩).trans (hq z ⟨hz₁,hz₂⟩).symm)

/-- The sum comparison is strict for every regular shot, including those
whose two axis ordinates do not match. -/
theorem live.strict_sum (H : live μ t) (h : Admissible μ) :
    8*t < branchSum μ t 0 := by
  have ht := H.hits.1
  by_contra! hn
  have eq (x : ℝ) (hx : x ∈ Ioo 0 t) : branchSum μ t x = 8*t := by
    have hm := H.sum_decreases hx (left_mem_Icc.mpr hx.1.le)
      (right_mem_Icc.mpr hx.1.le) hx.1.le
    exact (hm.trans hn).antisymm (H.sum_lower ⟨hx.1.le,hx.2⟩)
  have ab (x : ℝ) (hx : x ∈ Ioo 0 t) : A μ x t = B μ x t := by
    have e : branchSum μ t =ᶠ[𝓝 x] fun _ => 8*t :=
      (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono eq
    have he := (H.branchSum_deriv hx).unique
      ((hasDerivAt_const x (8*t)).congr_of_eventuallyEq e)
    have D := H.levels hx
    have hi := left_mem_Ico.mpr hx.2
    have hp := mul_pos (D.positiveA x hi) (D.positiveB x hi)
    have hs := (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hp.ne')).resolve_left
      (by norm_num)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  apply nonflat h ht
  intro x hx
  have he : (fun y => A μ y t) =ᶠ[𝓝 x] (fun y => B μ y t) :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono ab
  obtain ⟨da,db⟩ := (H.levels hx).first (left_mem_Ico.mpr hx.2)
  have hw := da.height.unique (db.height.congr_of_eventuallyEq he)
  rw [ab x hx] at hw
  linarith only [hw]

/-- Every cycle meets the axis at a speed strictly larger than its
positive turning displacement, in dimensionless coordinates. -/
theorem live.axis_gt_turn (H : live μ t) (h : Admissible μ) (hz : E μ t = 0) :
    Real.sqrt (2*t) < α μ t := by
  have hs := H.strict_sum h
  have ha : A μ 0 t = α μ t := H.axis.1
  have hb : B μ 0 t = β μ t := H.axis.2
  rw [branchSum,ha,hb,← H.zero.mp hz] at hs
  exact (Real.sqrt_lt' H.α_pos).mpr (by nlinarith)

end Rotor.OddOrbit

namespace Rotor.Release
open OddOrbit OddRotate DGlobal

/-- The two tests use the same repelling orbit. The critical impact
speed strictly exceeds the linear conversion of the release threshold. -/
theorem impact_gt_release {μ : Model} {C c L ω : ℝ}
    (h : coeff μ) (hf : Fold (vary μ) C) (hc : c ∈ Ioo 0 C)
    (hL : 0 < L) (hω : 0 < ω) :
    ∃ t, ReleaseTest (vary μ c) L t ∧ ImpactTest (vary μ c) t ∧
      ω * peakQ L t < ω * L * α (vary μ c) t := by
  obtain ⟨t,hr,hi⟩ := two_tests h hf hc hL
  refine ⟨t,hr,hi,?_⟩
  rw [peakQ,mul_assoc ω L]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (hr.shot.axis_gt_turn h.adm hr.matched) hL) hω

end Rotor.Release
end

/-! The physical tests in mechanical coordinates. At every time, the shear
between velocity and the Li\'enard ordinate is invertible. It carries
convergence to a compact periodic orbit to convergence to its image. -/
noncomputable section
namespace Rotor.Release
open OddOrbit OddRotate DGlobal

variable {μ : Model} {x v : ℝ → ℝ} {s : ℝ}

/-- Pointwise first-order form of the scalar mechanical equation. -/
def MechanicalAt (μ : Model) (x v : ℝ → ℝ) (s : ℝ) :=
  HasDerivAt x (v s) s ∧
  HasDerivAt v (-x s - μ.ε * polynomial μ (x s ^ 2) * v s) s

def ordinate (μ : Model) (x v : ℝ → ℝ) (s : ℝ) := v s + force μ (x s)

def toMechanical (μ : Model) (z : ℝ × ℝ) := (z.1,z.2 - force μ z.1)

theorem mechanical_iff :
    MechanicalAt μ x v s ↔ SolvesAt μ x (ordinate μ x v) s := by
  have hf : HasDerivAt (force μ) (μ.ε * polynomial μ (x s ^ 2)) (x s) :=
    OddJet.friction_derivative μ.tail μ.ε μ.a μ.b μ.c (x s)
  constructor
  · rintro ⟨hx,hv⟩
    refine ⟨by simpa [ordinate] using hx, ?_⟩
    exact (hv.add (hf.comp s hx)).congr_deriv (by ring)
  intro h
  have hx : HasDerivAt x (v s) s := by simpa [ordinate] using h.dx
  have he : (ordinate μ x v - force μ ∘ x) = v := by
    ext j
    simp [ordinate]
  have hv := h.dy.sub (hf.comp s hx)
  rw [he] at hv
  exact ⟨hx,hv⟩

/-- Existence and uniqueness for the mechanical initial-value problem. -/
theorem mechanical_evolution (h : coeff μ) (a b : ℝ) :
    ∃ x v, x 0 = a ∧ v 0 = b ∧ (∀ s ≥ 0, MechanicalAt μ x v s) ∧
      ∀ X V, X 0 = a → V 0 = b → (∀ s ≥ 0, MechanicalAt μ X V s) →
        ∀ s ≥ 0, (x s,v s) = (X s,V s) := by
  obtain ⟨x,y,hx,hy,ode,unique⟩ := existence_unique h a (b + force μ a)
  let v := fun r => y r - force μ (x r)
  have e : ordinate μ x v = y := by ext r; simp [ordinate,v]
  refine ⟨x,v,hx,by simp [v,hx,hy],fun r hr => mechanical_iff.mpr (e.symm ▸ ode r hr),?_⟩
  intro X V hX hV h s hs
  have he := unique X (ordinate μ X V) hX (by simp [ordinate,hX,hV])
    (fun i hi => mechanical_iff.mp (h i hi)) s hs
  simpa [toMechanical,ordinate,v] using congrArg (toMechanical μ) he

private theorem carry_near {Γ : Set (ℝ × ℝ)} {y : ℝ → ℝ}
    (hc : IsCompact Γ) (hn : NearOrbit Γ x y)
    {f : ℝ × ℝ → ℝ × ℝ} (hf : Continuous f) :
    NearOrbit (f '' Γ) (fun r => (f (x r,y r)).1) (fun r => (f (x r,y r)).2) := by
  intro ε he
  have hu := hc.uniformContinuousAt_of_continuousAt f (fun _ _ => hf.continuousAt)
    (Metric.dist_mem_uniformity he)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_uniformity_dist.mp hu
  filter_upwards [hn δ hδ] with s hs
  obtain ⟨z,hz,hd⟩ := hs
  have hstep : dist (f z) (f (x s,y s)) < ε :=
    h (a := z) (b := (x s,y s)) ((dist_comm _ _).trans_lt hd) hz
  exact ⟨f z,mem_image_of_mem f hz,(dist_comm _ _).trans_lt hstep⟩

private theorem near_iff {Γ : Set (ℝ × ℝ)} (hc : IsCompact Γ) :
    NearOrbit (toMechanical μ '' Γ) x v ↔ NearOrbit Γ x (ordinate μ x v) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,z.2 + force μ z.1)
  have h : Continuous (toMechanical μ) :=
    continuous_fst.prodMk (continuous_snd.sub ((force_smooth μ).continuous.comp continuous_fst))
  have hg : Continuous g :=
    continuous_fst.prodMk (continuous_snd.add ((force_smooth μ).continuous.comp continuous_fst))
  constructor
  · intro e
    have hn := carry_near (hc.image h) e hg
    rw [image_image, show (fun z => g (toMechanical μ z)) = id by ext z <;>
      simp [g,toMechanical], image_id] at hn
    exact hn
  intro e
  simpa [toMechanical,ordinate] using carry_near hc e h

private theorem rest_iff :
    ToOrigin x v ↔ ToOrigin x (ordinate μ x v) := by
  have hf (hx : Tendsto x atTop (𝓝 0)) : Tendsto (fun i => force μ (x i)) atTop (𝓝 0) := by
    simpa [Function.comp_def,force_zero] using
      ((force_smooth μ).continuous.continuousAt.tendsto.comp hx)
  constructor
  · rintro ⟨hx,hv⟩
    exact ⟨hx,by simpa [ordinate] using! hv.add (hf hx)⟩
  rintro ⟨hx,hy⟩
  exact ⟨hx,by simpa [ordinate] using hy.sub (hf hx)⟩


/-- Outcomes are measured in the (x,v) plane. All three equivalences
refer to the two fixed periodic images, independent of the initial data. -/
def ThreeOutcomes (μ : Model) (Γ Λ : Set (ℝ × ℝ)) (x v : ℝ → ℝ) (m d : ℝ) :=
  (ToOrigin x v ↔ m < d) ∧
  ((∀ s ≥ 0, (x s,v s) ∈ toMechanical μ '' Γ) ↔ m = d) ∧
  (NearOrbit (toMechanical μ '' Λ) x v ↔ d < m)

private theorem classify {p q m d : ℝ} {Γ Λ : Set (ℝ × ℝ)}
    (hp : 0 < p) (hpq : p < q)
    (hΓ : Orbit μ Γ) (hΛ : Orbit μ Λ) (hi : (0,p) ∈ Γ) (ho : (0,q) ∈ Λ)
    (low : m < d → ToOrigin x (ordinate μ x v))
    (eq : m = d → ∀ s ≥ 0, (x s,ordinate μ x v s) ∈ Γ)
    (high : d < m → ToCycle μ q x (ordinate μ x v)) :
    ThreeOutcomes μ Γ Λ x v m d := by
  have hq := hp.trans hpq
  have onCycle : (∀ s ≥ 0, (x s,v s) ∈ toMechanical μ '' Γ) ↔
      ∀ s ≥ 0, (x s,ordinate μ x v s) ∈ Γ := by
    constructor
    · intro h s hs
      obtain ⟨⟨a,b⟩,hz,he⟩ := h s hs
      obtain ⟨rfl,e⟩ := Prod.mk.inj he
      simpa [ordinate,← e] using hz
    intro h s hs
    exact ⟨_,h s hs,by simp [toMechanical,ordinate]⟩
  have inex (h : ∀ s ≥ 0, (x s,ordinate μ x v s) ∈ Γ) :
      ToCycle μ p x (ordinate μ x v) := by
    refine ⟨Γ,hΓ,hi,?_⟩
    intro ε he
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact ⟨_,h s hs,by simpa using he⟩
  have outex : NearOrbit Λ x (ordinate μ x v) ↔ ToCycle μ q x (ordinate μ x v) := by
    refine ⟨fun a => ⟨Λ,hΛ,ho,a⟩,?_⟩
    rintro ⟨Δ,hd,hq',hn⟩
    exact (hd.common hΛ hq' ho) ▸ hn
  rw [ThreeOutcomes,rest_iff (μ := μ),onCycle,near_iff hΛ.compact,outex]
  refine ⟨⟨?_,low⟩,⟨?_,eq⟩,⟨?_,high⟩⟩
  · intro rest
    exact lt_of_not_ge fun he => he.eq_or_lt.elim
      (fun e => (inex (eq e.symm)).ne_origin hp rest) (fun e => (high e).ne_origin hq rest)
  · intro a
    exact le_antisymm (le_of_not_gt fun e => hpq.ne ((inex a).unique (high e) hp hq))
      (le_of_not_gt fun e => (inex a).ne_origin hp (low e))
  · intro a
    exact lt_of_not_ge fun he => he.eq_or_lt.elim
      (fun e => hpq.ne ((inex (eq e)).unique a hp hq)) (fun e => a.ne_origin hq (low e))

/-- A single pair of periodic images separates both mechanical experiments. -/
structure MechanicalTests (μ : Model) (L ω t : ℝ) : Prop where
  release : ReleaseTest μ L t
  impact : ImpactTest μ t
  strict : ω * peakQ L t < ω * L * α μ t
  tests : ∃ r Γ Λ, t < r ∧ live μ r ∧ E μ r = 0 ∧ Attracting μ (α μ r) ∧
    Orbit μ Γ ∧ (0,α μ t) ∈ Γ ∧ Orbit μ Λ ∧ (0,α μ r) ∈ Λ ∧
    ∀ x v, (∀ s ≥ 0, MechanicalAt μ x v s) →
      (∀ Q > 0, x 0 = Q/L → v 0 = 0 → ThreeOutcomes μ Γ Λ x v Q (peakQ L t)) ∧
      (x 0 = 0 → ThreeOutcomes μ Γ Λ x v (ω * L * |v 0|) (ω * L * α μ t))

private theorem in_mechanical_coordinates {L ω t : ℝ}
    (h : coeff μ) (hc : 0 < μ.c) (hL : 0 < L) (hω : 0 < ω)
    (hr : ReleaseTest μ L t) (hi : ImpactTest μ t)
    (hs : ω * peakQ L t < ω * L * α μ t) : MechanicalTests μ L ω t := by
  obtain ⟨r,htr,hl,hz,_,ha,test⟩ := hr.outer
  obtain ⟨u,Γ,htu,hu,he,_,hΓ,hpΓ,rule⟩ := hi.outcomes
  have hp := hr.shot.return_zero_of_energy hr.matched
  have hq := hl.return_zero_of_energy hz
  have hpq := α_strict μ hr.shot hl htr
  have hu' := (fixed_pair_unique h hc hpq hp hq (α_strict μ hr.shot hu htu)
    hp (hu.return_zero_of_energy he)).2
  obtain ⟨Λ,hΛ,hqΛ,_⟩ := (zero_iff_matched.mp hq).close
  refine ⟨hr,hi,hs,r,Γ,Λ,htr,hl,hz,ha,hΓ,hpΓ,hΛ,hqΛ,?_⟩
  intro x v ode
  have H : Forward μ x (ordinate μ x v) := fun s hs => mechanical_iff.mp (ode s hs)
  constructor
  · intro Q hQ hx hv
    have init : Released μ (Q/L) x (ordinate μ x v) := ⟨H,hx,by simp [ordinate,hx,hv]⟩
    obtain ⟨_,eq,out⟩ := test Q hQ
    obtain ⟨high,low⟩ := out _ _ init
    apply classify hi.positive hpq hΓ hΛ hpΓ hqΛ low _ high.mpr
    intro e
    obtain ⟨a,b,Δ,hab,ha',hb',_,_,hΔ,hsΔ,stay⟩ := eq e
    have h₁ := (fixed_pair_unique h hc hab ha' hb' hpq hp hq).1
    rw [h₁] at hsΔ
    exact (hΔ.common hΓ hsΔ hpΓ) ▸ stay _ _ init
  intro hx
  obtain ⟨low,_,eq,high⟩ := rule _ (mul_pos hω hL) x _ H hx
  have hv : ordinate μ x v 0 = v 0 := by simp [ordinate,hx,force_zero]
  rw [hv] at low eq high
  rw [← hu'] at high
  exact classify hi.positive hpq hΓ hΛ hpΓ hqΛ low.mpr eq high.mpr

/-- Proposition 8.2 in mechanical coordinates. The impact measurement is
the absolute post-impact velocity multiplied by the frequency and length scales. -/
theorem mechanical_tests {C c L ω : ℝ}
    (h : coeff μ) (hf : Fold (vary μ) C) (hc : c ∈ Ioo 0 C)
    (hL : 0 < L) (hω : 0 < ω) :
    ∃ t, MechanicalTests (vary μ c) L ω t := by
  obtain ⟨t,hr,hi,hs⟩ := impact_gt_release h hf hc hL hω
  exact ⟨t,in_mechanical_coordinates (μ := vary μ c) h hc.1 hL hω hr hi hs⟩

end Rotor.Release
end
