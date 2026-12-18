module
public import Physical
public import Mathlib.Algebra.Field.Periodic

@[expose] public section
/-!
# A section representative for a periodic orbit

Maximizing the absolute ordinate avoids any use of the Jordan curve theorem.
We take the two crossings adjacent to a point where this maximum is attained.
An order comparison then forces the two half-trips to match.
-/
open Filter Set SignType
open scoped Topology
namespace Septic.Physical
noncomputable section

/-- Both endpoints lie on the axis. The strict inequality on the open
time interval makes the end the first subsequent hit. -/
def Right (ε a b c u v : ℝ) : Prop :=
  ∃ (x y : ℝ → ℝ) (l r : ℝ), l < r ∧ (∀ s ∈ Icc l r, SolvesAt ε a b c x y s) ∧
    x l = 0 ∧ y l = u ∧ x r = 0 ∧ y r = -v ∧ ∀ s ∈ Ioo l r, 0 < x s

def Orbit (ε a b c : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (x y : ℝ → ℝ) (p : ℝ), 0 < p ∧ Function.Periodic x p ∧ Function.Periodic y p ∧
    (∀ s, SolvesAt ε a b c x y s) ∧ (∃ r s, (x r, y r) ≠ (x s, y s)) ∧
    Γ = range (fun s => (x s, y s))

variable {ε a b c p s : ℝ} {x y : ℝ → ℝ} {Γ : Set (ℝ × ℝ)}

/-- A positive excursion must end at an actual zero. -/
theorem next_zero {b : ℝ} (hc : Continuous x) (h : s < b) (hz : x b = 0)
    (hpos : ∀ᶠ t in 𝓝[>] s, 0 < x t) :
    ∃ r, s < r ∧ x r = 0 ∧ ∀ t ∈ Ioo s r, 0 < x t := by
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  change s < v at hv
  obtain ⟨u, hu, huv⟩ := exists_between (lt_min hv h)
  have hu' : 0 < x u := hsub ⟨hu, (lt_min_iff.mp huv).1⟩
  have hub := (lt_min_iff.mp huv).2
  have compact : IsCompact (Icc u b ∩ x ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨r, hr, hrmin⟩ := compact.exists_isLeast ⟨b, ⟨hub.le, le_rfl⟩, hz⟩
  refine ⟨r, hu.trans_le hr.1.1, hr.2, ?_⟩
  intro t ht
  rcases le_total t u with htu | hut
  · exact hsub ⟨ht.1, htu.trans_lt (lt_min_iff.mp huv).1⟩
  by_contra! hn
  obtain ⟨z, hzt, hzx⟩ := intermediate_value_Icc' hut hc.continuousOn
    (show (0 : ℝ) ∈ Icc (x t) (x u) from ⟨hn, hu'.le⟩)
  exact (hzt.2.trans_lt ht.2).not_ge (hrmin
    (show z ∈ Icc u b ∩ x ⁻¹' {0} from ⟨⟨hzt.1, hzt.2.trans (ht.2.le.trans hr.1.2)⟩, hzx⟩))

theorem adjacent (hp : 0 < p) (per : Function.Periodic x p)
    (ode : ∀ t, SolvesAt ε a b c x y t) (hx : x s = 0) (hy : 0 < y s) :
    ∃ l r, x l = 0 ∧ x r = 0 ∧ Right ε a b c (-y l) (y s) ∧ Right ε a b c (y s) (-y r) := by
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (ode t).dx.continuousAt
  have pos : 0 < deriv x s := by rw [(ode s).dx.deriv, hx]; simpa [F] using hy
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos pos hx
  have right : ∀ᶠ t in 𝓝[>] s, 0 < x t := by
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with z hz (hs : s < z)
    rwa [← sub_pos, ← sign_eq_one_iff, ← hz, sign_eq_one_iff] at hs
  obtain ⟨r, hr, hxr, hpr⟩ :=
    next_zero hc (lt_add_of_pos_right s hp) ((per s).trans hx) right
  have left : ∀ᶠ t in 𝓝[>] (-s), 0 < -x (-t) := by
    have hc' : Tendsto (fun z : ℝ => -z) (𝓝 (-s)) (𝓝 s) := by
      have hneg : Tendsto (fun z : ℝ => -z) (𝓝 (-s)) (𝓝 (-(-s))) :=
        (continuousAt_id (x := -s)).neg.tendsto
      rwa [neg_neg] at hneg
    filter_upwards [nhdsWithin_le_nhds (hc'.eventually he), self_mem_nhdsWithin]
      with z hz (hs : -s < z)
    have hn : -z - s < 0 := by linarith
    rw [neg_pos, ← sign_eq_neg_one_iff, hz, sign_eq_neg_one_iff]
    exact hn
  have endpt : -x (-(-s+p)) = 0 := by
    have h := per (s-p)
    rw [sub_add_cancel] at h
    rw [show -(-s+p) = s-p by ring, ← h, hx, neg_zero]
  obtain ⟨v, hv, hxv, hpv⟩ :=
    next_zero (x := fun z => -x (-z)) (hc.comp continuous_neg).neg
      (lt_add_of_pos_right (-s) hp) endpt left
  have hl : -v < s := by linarith
  have hxl : x (-v) = 0 := neg_eq_zero.mp hxv
  refine ⟨-v, r, hxl, hxr, ?_, ?_⟩
  · refine ⟨fun t => -x t, fun t => -y t, -v, s, hl, fun z _ => (ode z).central,
      by simp [hxl], rfl, by simp [hx], rfl, ?_⟩
    intro t ht
    simpa using hpv (-t) ⟨neg_lt_neg ht.2, by linarith [ht.1]⟩
  · exact ⟨x, y, s, r, hr, fun z _ => ode z, hx, rfl, hxr, (neg_neg _).symm, hpr⟩

theorem force_match {S : Set ℝ} {R : ℝ → ℝ}
    (graph : ∀ u v, Right ε a b c u v → u ∈ S ∧ R u = v)
    (mono : StrictMonoOn R S)
    (hp : 0 < p) (per : Function.Periodic x p)
    (ode : ∀ t, SolvesAt ε a b c x y t) (hy : 0 < y s)
    (hm : ∀ t, |y t| ≤ y s) :
    y s ∈ S ∧ R (y s) = y s ∧
      (∃ r, x r = 0 ∧ y r = y s) ∧ (∃ r, x r = 0 ∧ y r = -y s) := by
  have maxy : IsLocalMax y s := Eventually.of_forall fun t => (le_abs_self _).trans (hm t)
  have hx : x s = 0 := neg_eq_zero.mp (maxy.hasDerivAt_eq_zero (ode s).dy)
  obtain ⟨l, r, _, hxr, L, H⟩ := adjacent hp per ode hx hy
  obtain ⟨hl, he⟩ := graph _ _ L
  obtain ⟨hs, hf⟩ := graph _ _ H
  have h₁ := (neg_le_abs _).trans (hm l)
  have h₂ := (neg_le_abs _).trans (hm r)
  have hfix : R (y s) = y s :=
    (hf.le.trans h₂).antisymm (he.ge.trans (mono.monotoneOn hl hs h₁))
  exact ⟨hs, hfix, ⟨s, hx, rfl⟩, r, hxr, by linarith⟩

/-- Every nonconstant periodic solution yields a positive section fixed
point, provided that the graph includes the endpoint pairs of right arcs.
The two extremal ordinates are attained by the original solution. -/
theorem Orbit.crossing {S : Set ℝ} {R : ℝ → ℝ}
    (h : Orbit ε a b c Γ)
    (graph : ∀ u v, Right ε a b c u v → u ∈ S ∧ R u = v)
    (mono : StrictMonoOn R S) :
    ∃ u ∈ S, 0 < u ∧ R u = u ∧ (0,u) ∈ Γ ∧ (0,-u) ∈ Γ := by
  obtain ⟨x,y,p,hp,px,py,ode,⟨w,z,hne⟩,rfl⟩ := h
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun t => (ode t).dy.continuousAt
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp.le) hc.abs.continuousOn
  have hm (t : ℝ) : |y t| ≤ |y s| := by
    obtain ⟨q,hq,he⟩ := py.exists_mem_Ico₀ hp t
    rw [he]
    exact hs (Ico_subset_Icc_self hq)
  have hn : y s ≠ 0 := by
    intro hzero
    have hy (t : ℝ) : y t = 0 := abs_nonpos_iff.mp (by simpa [hzero] using hm t)
    have hy' : y = fun _ => 0 := funext hy
    have hx (t : ℝ) : x t = 0 := by
      have hd := (ode t).dy
      rw [hy'] at hd
      exact neg_eq_zero.mp (hd.unique (hasDerivAt_const t (0:ℝ)))
    exact hne (by rw [hx w, hx z, hy w, hy z])
  rcases hn.lt_or_gt with hneg | hpos
  · have hper : Function.Periodic (fun t => -x t) p := fun t => congrArg Neg.neg (px t)
    have hmax : ∀ t, |-y t| ≤ -y s := fun t => by simpa [abs_of_neg hneg] using hm t
    obtain ⟨hS, he, ⟨u,hux,huy⟩, ⟨v,hvx,hvy⟩⟩ :=
      force_match (x := fun t => -x t) (y := fun t => -y t)
        graph mono hp hper (fun t => (ode t).central) (neg_pos.mpr hneg) hmax
    refine ⟨-y s, hS, neg_pos.mpr hneg, he, ⟨v, ?_⟩, ⟨u, ?_⟩⟩
    · exact Prod.ext (neg_eq_zero.mp hvx) (by linarith)
    · exact Prod.ext (neg_eq_zero.mp hux) (by linarith)
  · obtain ⟨hS, he, ⟨u,hux,huy⟩, ⟨v,hvx,hvy⟩⟩ :=
      force_match graph mono hp px ode hpos (fun t => (hm t).trans_eq (abs_of_pos hpos))
    exact ⟨y s, hS, hpos, he, ⟨u, Prod.ext hux huy⟩, ⟨v, Prod.ext hvx hvy⟩⟩

end
end Septic.Physical
end
