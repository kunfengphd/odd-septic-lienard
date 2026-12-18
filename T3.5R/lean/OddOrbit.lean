import OddJet
import AnalyticEnergy
import LevelBranch
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Time inversion and both branches for an arbitrary admissible odd tail.
The construction generalizes the physical and level arguments of the septic
case. Only positivity of the interior coordinate and the smoothness of the
force are used for the geometric part. -/
open Set Filter Septic
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddOrbit

structure Model where
  tail : AnalyticFlow.Tail
  ε : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  positive : 0 < ε
  shape : ∀ z > 0, 0 ≤ OddJet.P₃ tail z

def knobs (μ : Model) : AnalyticFlow.Knobs := (μ.ε,μ.a,μ.b,μ.c)
def force (μ : Model) := AnalyticFlow.friction μ.tail (knobs μ)
def phi (μ : Model) (h : ℝ) := force μ (Real.sqrt (2*h))
def polynomial (μ : Model) := OddJet.P μ.tail μ.a μ.b μ.c
def k (μ : Model) := T35.Shape.k μ.ε (polynomial μ)
def k₁ (μ : Model) := T35.Shape.k₁ μ.ε (polynomial μ) (OddJet.P₁ μ.tail μ.a μ.b)
def k₂ (μ : Model) := T35.Shape.k₂ μ.ε (polynomial μ) (OddJet.P₁ μ.tail μ.a μ.b) (OddJet.P₂ μ.tail μ.a)
variable {μ : Model} {h s z : ℝ} {x y : ℝ → ℝ} {I : Set ℝ}

theorem force_smooth (μ : Model) : ContDiff ℝ 4 (force μ) := by
  have hh := AnalyticFlow.smooth_high μ.tail 4
  exact contDiff_const.mul (((hh.add (contDiff_const.mul (contDiff_id.pow 5))).add
    (contDiff_const.mul (contDiff_id.pow 3))).add (contDiff_const.mul contDiff_id))

theorem force_zero (μ : Model) : force μ 0 = 0 := by
  simp [force, AnalyticFlow.friction, AnalyticFlow.high_zero]

theorem phi_smooth (μ : Model) (hh : 0 < h) : ContDiffAt ℝ 4 (phi μ) h := by
  have hs : ContDiffAt ℝ 4 (fun j : ℝ => Real.sqrt (2*j)) h :=
    (contDiffAt_const.mul contDiffAt_id).sqrt (mul_pos two_pos hh).ne'
  exact (force_smooth μ).contDiffAt.comp h hs

theorem phi_derivative (hh : 0 < h) : HasDerivAt (phi μ) (k μ h) h :=
  OddJet.height_derivative μ.tail μ.ε μ.a μ.b μ.c hh
theorem k_derivative (hh : 0 < h) : HasDerivAt (k μ) (k₁ μ h) h :=
  (OddJet.profile_jet μ.tail μ.a μ.b μ.c μ.shape).dk hh
theorem k₁_derivative (hh : 0 < h) : HasDerivAt (k₁ μ) (k₂ μ h) h :=
  (OddJet.profile_jet μ.tail μ.a μ.b μ.c μ.shape).dk₁ hh

structure SolvesAt (μ : Model) (x y : ℝ → ℝ) (s : ℝ) : Prop where
  dx : HasDerivAt x (y s - force μ (x s)) s
  dy : HasDerivAt y (-x s) s

theorem phi_at_right {r : ℝ} (hr : 0 ≤ r) :
    phi μ (r^2 / 2) = force μ r := by
  unfold phi
  rw [show 2 * (r^2 / 2) = r^2 by ring, Real.sqrt_sq hr]

/-- The original equations imply strict differentiability of y locally.
The only continuity input is the continuity of x obtained from dx. -/
theorem y_strict_derivative (H : ∀ᶠ r in 𝓝 s, SolvesAt μ x y r) :
    HasStrictDerivAt y (-x s) s := by
  exact hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun r => -x r)
    (H.mono fun _ hr => hr.dy) H.self_of_nhds.dx.continuousAt.neg

def arc (x τ : ℝ → ℝ) (z : ℝ) : ℝ := x (τ z)^2 / 2

/-- Differentiate the graph of the physical solution in the inverse time τ. -/
theorem arc_derivative {τ : ℝ → ℝ} (H : SolvesAt μ x y (τ z))
    (hx : 0 < x (τ z)) (hy : y (τ z) = z) (hτ : HasDerivAt τ (-x (τ z))⁻¹ z) :
    HasDerivAt (arc x τ) (phi μ (arc x τ z) - z) z := by
  have hd := ((H.dx.comp z hτ).pow 2).div_const 2
  have h₀ := hx.ne'
  unfold arc
  rw [phi_at_right hx.le]
  convert! hd using 1
  rw [hy]
  norm_num [Function.comp_def]
  field_simp
  ring

variable {u : ℝ → ℝ}

theorem arc_second (hu : ∀ᶠ p in 𝓝 z, 0 < u p ∧
    HasDerivAt u (phi μ (u p) - p) p) :
    HasDerivAt (deriv u) (k μ (u z) * deriv u z - 1) z := by
  have h₀ := hu.self_of_nhds
  have he : deriv u =ᶠ[𝓝 z] fun p => phi μ (u p) - p :=
    hu.mono fun _ hp => hp.2.deriv
  have hd := h₀.2.differentiableAt.hasDerivAt
  have hφ := phi_derivative (μ := μ) h₀.1
  exact ((hφ.comp z hd).sub (hasDerivAt_id' z)).congr_of_eventuallyEq he

/-- Every critical point of a positive graph is a nondegenerate peak. -/
theorem peak_second (hu : ∀ᶠ p in 𝓝 z, 0 < u p ∧
    HasDerivAt u (phi μ (u p) - p) p) (hz : deriv u z = 0) :
    HasDerivAt (deriv u) (-1) z := by
  simpa only [hz, mul_zero, zero_sub] using arc_second hu

theorem peak_shape (hu : ∀ᶠ p in 𝓝 z, 0 < u p ∧
    HasDerivAt u (phi μ (u p) - p) p) (hz : deriv u z = 0) :
    z = phi μ (u z) ∧ IsLocalMax u z ∧
    (∀ᶠ p in 𝓝[<] z, 0 < deriv u p) ∧ (∀ᶠ p in 𝓝[>] z, deriv u p < 0) := by
  have hd : deriv (deriv u) z < 0 := by
    rw [(peak_second hu hz).deriv]
    exact neg_lt_zero.mpr one_pos
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hd hz
  have he := hu.self_of_nhds.2.deriv
  rw [hz] at he
  exact ⟨(sub_eq_zero.mp he.symm).symm,
    isLocalMax_of_deriv_deriv_neg hd hz hu.self_of_nhds.2.continuousAt,
    deriv_pos_left_of_sign_deriv (nhdsWithin_le_nhds hsign),
    deriv_neg_right_of_sign_deriv (nhdsWithin_le_nhds hsign)⟩

/-- On an interval, the derivative cannot go from a nonpositive to
a nonnegative value. At the first return to the closed upper half-line,
continuity or the strict downward crossing gives an earlier such value. -/
theorem no_upward_return {p q : ℝ} (ho : IsOpen I) (hi : I.OrdConnected)
    (hu : ∀ r ∈ I, 0 < u r ∧ HasDerivAt u (phi μ (u r) - r) r)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (hdp : deriv u p ≤ 0) (hdq : 0 ≤ deriv u q) : False := by
  have hn (r : ℝ) (hr : r ∈ I) : ∀ᶠ t in 𝓝 r, 0 < u t ∧
      HasDerivAt u (phi μ (u t) - t) t :=
    (ho.eventually_mem hr).mono hu
  have hc (r : ℝ) (hr : r ∈ I) : ContinuousAt (deriv u) r :=
    (arc_second (hn r hr)).continuousAt
  have hcont : ContinuousOn (deriv u) I := fun r hr => (hc r hr).continuousWithinAt
  have hright : ∀ᶠ t in 𝓝[>] p, deriv u t < 0 := by
    rcases hdp.lt_or_eq with hneg | heq
    · exact nhdsWithin_le_nhds ((hc p hp).eventually (eventually_lt_nhds hneg))
    · exact (peak_shape (hn p hp) heq).2.2.2
  obtain ⟨r, hr, hdr⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hpq)).and hright).exists
  have hri := hi.out hp hq (Ioo_subset_Icc_self hr)
  have sub := hi.out hri hq
  have compact : IsCompact (Icc r q ∩ deriv u ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset
      ((hcont.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨w, hw, hmin⟩ := compact.exists_isLeast ⟨q, ⟨hr.2.le, le_rfl⟩, hdq⟩
  have hw₀ : 0 ≤ deriv u w := hw.2
  have hwi := sub hw.1
  have hrw : r < w := hw.1.1.lt_of_ne (fun e => hdr.not_ge (e ▸ hw₀))
  have hleft : ∀ᶠ t in 𝓝[<] w, 0 < deriv u t := by
    rcases hw₀.lt_or_eq with hpos | heq
    · exact nhdsWithin_le_nhds ((hc w hwi).eventually (eventually_gt_nhds hpos))
    · exact (peak_shape (hn w hwi) heq.symm).2.2.1
  obtain ⟨v, hv, hdv⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hrw)).and hleft).exists
  exact hv.2.not_ge (hmin (show v ∈ Icc r q ∩ deriv u ⁻¹' Ici 0 from
    ⟨⟨hv.1.le, hv.2.le.trans hw.1.2⟩, hdv.le⟩))

/-- The peak is unique and the derivative has a strict sign on both sides
throughout the interval of the positive solution. -/
theorem peak_signs (ho : IsOpen I) (hi : I.OrdConnected)
    (hu : ∀ r ∈ I, 0 < u r ∧ HasDerivAt u (phi μ (u r) - r) r)
    (hz : z ∈ I) (h₀ : deriv u z = 0) :
    (∀ p ∈ I, p < z → 0 < deriv u p) ∧
    (∀ p ∈ I, z < p → deriv u p < 0) ∧ (∀ p ∈ I, deriv u p = 0 → p = z) := by
  have hl : ∀ p ∈ I, p < z → 0 < deriv u p := fun _ hp hlt =>
    lt_of_not_ge fun hd => no_upward_return ho hi hu hp hz hlt hd h₀.ge
  have hr : ∀ p ∈ I, z < p → deriv u p < 0 := fun _ hp hlt =>
    lt_of_not_ge fun hd => no_upward_return ho hi hu hz hp hlt h₀.le hd
  refine ⟨hl, hr, ?_⟩
  intro p hp hd
  exact le_antisymm (le_of_not_gt fun h => (hr p hp h).ne hd)
    (le_of_not_gt fun h => (hl p hp h).ne' hd)

/-- On a compact time interval a continuous injection has a continuous
inverse on its image, even at the two ends where its derivative may vanish. -/
theorem continuous_inverse_on_compact {τ : ℝ → ℝ} (hc : IsCompact I)
    (hy : ContinuousOn y I) (hL : ∀ p ∈ I, τ (y p) = p) :
    ContinuousOn τ (y '' I) := by
  rw [continuousOn_iff_isClosed]
  intro S hs
  refine ⟨y '' (I ∩ S),
    ((hc.inter_right hs).image_of_continuousOn (hy.mono inter_subset_left)).isClosed, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, p, hp, rfl⟩
    have hs' : τ (y p) ∈ S := hw
    rw [hL p hp] at hs'
    exact ⟨⟨p, ⟨hp, hs'⟩, rfl⟩, p, hp, rfl⟩
  · rintro ⟨⟨p, ⟨hp, hs'⟩, rfl⟩, hw⟩
    exact ⟨show τ (y p) ∈ S by rw [hL p hp]; exact hs', hw⟩

/-- The graph of a right half-orbit over a closed ordinate interval.
The differential equation is asserted only on the open interval. -/
structure ClosedGraph (μ : Model) (u : ℝ → ℝ) (l r : ℝ) : Prop where
  ordered : l < r
  cont : ContinuousOn u (Icc l r)
  lower : u l = 0
  upper : u r = 0
  interior : ∀ z ∈ Ioo l r, 0 < u z ∧ HasDerivAt u (phi μ (u z) - z) z

variable {l r : ℝ}

/-- A physical time segment with x = 0 at its ends and x > 0 in between
has a continuous graph with a single inverse valid up to both endpoints.
The ordinate order is reversed. -/
theorem closed_graph (hlr : l < r)
    (H : ∀ s ∈ Icc l r, SolvesAt μ x y s)
    (hl : x l = 0) (hr : x r = 0) (hx : ∀ s ∈ Ioo l r, 0 < x s) :
    ∃ τ : ℝ → ℝ, (∀ p ∈ Icc l r, τ (y p) = p) ∧
      (∀ z ∈ Icc (y r) (y l), τ z ∈ Icc l r ∧ y (τ z) = z) ∧
      ContinuousOn τ (Icc (y r) (y l)) ∧
      ClosedGraph μ (arc x τ) (y r) (y l) := by
  have hy : ContinuousOn y (Icc l r) :=
    fun p hp => (H p hp).dy.continuousAt.continuousWithinAt
  have ha : StrictAntiOn y (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc l r) hy
    intro p hp
    rw [interior_Icc] at hp
    rw [(H p (Ioo_subset_Icc_self hp)).dy.deriv]
    exact neg_neg_of_pos (hx p hp)
  have hylr := ha (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hlr
  have hIm := hy.image_Icc_of_antitoneOn hlr.le ha.antitoneOn
  have hOpen := hy.image_Ioo_of_strictAntiOn hlr.le ha
  let τ := Function.invFunOn y (Icc l r)
  have hL : ∀ p ∈ Icc l r, τ (y p) = p := fun _ hp => ha.injOn.leftInvOn_invFunOn hp
  have hR : ∀ z ∈ Icc (y r) (y l), τ z ∈ Icc l r ∧ y (τ z) = z := by
    rw [← hIm]
    exact fun _ hz => Function.invFunOn_pos hz
  have hτ : ContinuousOn τ (Icc (y r) (y l)) := by
    rw [← hIm]
    exact continuous_inverse_on_compact isCompact_Icc hy hL
  refine ⟨τ, hL, hR, hτ, hylr, ?_, ?_, ?_, ?_⟩
  · have hxc : ContinuousOn x (Icc l r) :=
      fun p hp => (H p hp).dx.continuousAt.continuousWithinAt
    have hxcτ := hxc.comp hτ (show MapsTo τ (Icc (y r) (y l)) (Icc l r) from
      fun _ hp => (hR _ hp).1)
    exact (hxcτ.pow 2).div_const 2
  · unfold arc
    rw [hL r (right_mem_Icc.mpr hlr.le), hr]
    norm_num
  · unfold arc
    rw [hL l (left_mem_Icc.mpr hlr.le), hl]
    norm_num
  · rw [← hOpen]
    rintro _ ⟨p, hp, rfl⟩
    have hp' := Ioo_subset_Icc_self hp
    have hN : Icc l r ∈ 𝓝 p := Icc_mem_nhds hp.1 hp.2
    have hS := y_strict_derivative
      ((eventually_mem_set.mpr hN).mono (fun v hv => H v hv))
    have hInv : HasDerivAt τ (-x (τ (y p)))⁻¹ (y p) := by
      rw [hL p hp']
      exact (hS.to_local_left_inverse (neg_ne_zero.mpr (hx p hp).ne')
        ((eventually_mem_set.mpr hN).mono hL)).hasDerivAt
    have ht : 0 < x (τ (y p)) := by rw [hL p hp']; exact hx p hp
    have he : y (τ (y p)) = y p := congrArg y (hL p hp')
    have hm : τ (y p) ∈ Icc l r := by rw [hL p hp']; exact hp'
    exact ⟨div_pos (pow_pos ht 2) two_pos, arc_derivative (H _ hm) ht he hInv⟩

/-- Geometric data of the unique peak and its two transverse sections.
The lower ordinate has positive u derivative and the upper one negative. -/
structure Peak (μ : Model) (u : ℝ → ℝ) (l r z : ℝ) : Prop where
  inside : z ∈ Ioo l r
  positive : 0 < u z
  ordinate : z = phi μ (u z)
  critical : deriv u z = 0
  second : HasDerivAt (deriv u) (-1) z
  onlyCritical : ∀ p ∈ Ioo l r, deriv u p = 0 → p = z
  maximum : ∀ p ∈ Icc l r, p ≠ z → u p < u z
  increasing : StrictMonoOn u (Icc l z)
  decreasing : StrictAntiOn u (Icc z r)
  lowerSign : ∀ p ∈ Ioo l z, 0 < deriv u p ∧ p < phi μ (u p)
  upperSign : ∀ p ∈ Ioo z r, deriv u p < 0 ∧ phi μ (u p) < p
  lowerHit : ∀ h ∈ Ioo 0 (u z), ∃! p, p ∈ Ioo l z ∧ u p = h
  upperHit : ∀ h ∈ Ioo 0 (u z), ∃! p, p ∈ Ioo z r ∧ u p = h

theorem ClosedGraph.unique_peak (G : ClosedGraph μ u l r) :
    ∃! z, Peak μ u l r z := by
  obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero G.ordered G.cont (G.lower.trans G.upper.symm)
  have hn : ∀ᶠ p in 𝓝 z, 0 < u p ∧ HasDerivAt u (phi μ (u p) - p) p :=
    (isOpen_Ioo.eventually_mem hz).mono G.interior
  obtain ⟨hl, hr, hu⟩ := peak_signs isOpen_Ioo ordConnected_Ioo G.interior hz hd
  have hc₁ := G.cont.mono (Icc_subset_Icc le_rfl hz.2.le)
  have hc₂ := G.cont.mono (Icc_subset_Icc hz.1.le le_rfl)
  have hs₁ (p : ℝ) (hp : p ∈ Ioo l z) : 0 < deriv u p ∧ p < phi μ (u p) := by
    have hpi : p ∈ Ioo l r := ⟨hp.1, hp.2.trans hz.2⟩
    have h := hl p hpi hp.2
    exact ⟨h, sub_pos.mp ((G.interior p hpi).2.deriv ▸ h)⟩
  have hs₂ (p : ℝ) (hp : p ∈ Ioo z r) : deriv u p < 0 ∧ phi μ (u p) < p := by
    have hpi : p ∈ Ioo l r := ⟨hz.1.trans hp.1, hp.2⟩
    have h := hr p hpi hp.1
    exact ⟨h, sub_neg.mp ((G.interior p hpi).2.deriv ▸ h)⟩
  have hmono : StrictMonoOn u (Icc l z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l z) hc₁
    rw [interior_Icc]
    exact fun p hp => (hs₁ p hp).1
  have hanti : StrictAntiOn u (Icc z r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc z r) hc₂
    rw [interior_Icc]
    exact fun p hp => (hs₂ p hp).1
  refine ⟨z, ⟨hz, hn.self_of_nhds.1, (peak_shape hn hd).1, hd, peak_second hn hd,
    hu, ?_, hmono, hanti, hs₁, hs₂, ?_, ?_⟩, fun p h => hu p h.inside h.critical⟩
  · intro p hp hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hp.1, hlt.le⟩ (right_mem_Icc.mpr hz.1.le) hlt
    · exact hanti (left_mem_Icc.mpr hz.2.le) ⟨hgt.le, hp.2⟩ hgt
  · intro h hh
    have hmem : h ∈ Ioo (u l) (u z) := by rw [G.lower]; exact hh
    obtain ⟨p, hp, he⟩ := intermediate_value_Ioo hz.1.le hc₁ hmem
    exact ⟨p, ⟨hp, he⟩, fun q hq => hmono.injOn (Ioo_subset_Icc_self hq.1)
      (Ioo_subset_Icc_self hp) (hq.2.trans he.symm)⟩
  · intro h hh
    have hmem : h ∈ Ioo (u r) (u z) := by rw [G.upper]; exact hh
    obtain ⟨p, hp, he⟩ := intermediate_value_Ioo' hz.2.le hc₂ hmem
    exact ⟨p, ⟨hp, he⟩, fun q hq => hanti.injOn (Ioo_subset_Icc_self hq.1)
      (Ioo_subset_Icc_self hp) (hq.2.trans he.symm)⟩
/-- A positive excursion of the original vector field, centered in time
at the stationary point of prescribed height t. -/
structure Excursion (μ : Model) (t : ℝ) (x y : ℝ → ℝ) (l r : ℝ) : Prop where
  left : l < 0
  right : 0 < r
  ode : ∀ s ∈ Icc l r, SolvesAt μ x y s
  peak : x 0 ^ 2 / 2 = t
  turn : y 0 = force μ (x 0)
  start : x l = 0
  finish : x r = 0
  positive : ∀ s ∈ Ioo l r, 0 < x s
  transverse : y l ≠ 0 ∧ y r ≠ 0

end Rotor.OddOrbit
end
