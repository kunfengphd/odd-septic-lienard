import D3Threshold
import DoubleChart
import EndExtraResult
import BasinTheorem

/-! Consequences of the global diagram. We keep the tail and the positive
damping strength fixed throughout. The sign of the first nonzero low
coefficient settles the remaining cases on the plane c = 0. -/
open Set Filter T35.SchwarzGlobal
open scoped Topology ContDiff ENat
noncomputable section
namespace Rotor.DGlobal
open OddOrbit OddRotate OddSharp

variable {μ : Model} {a b t : ℝ}

/-- Two simple cycles occur at positive c for each fixed a and each
negative b, including a = 0 and b = -1. -/
theorem sharp_two (h : coeff μ) (hb : b < 0) :
    ∃ c > 0, twins (vary (row μ b) c) ∧ nested (vary (row μ b) c) ∧
      (cycleMarks (vary (row μ b) c)).encard = 2 := by
  obtain ⟨B,hB,_⟩ := h.exists_frontier
  have hlt : b < B := by
    rcases le_or_gt 0 μ.a with ha|ha
    · rwa [hB.nonnegative ha]
    exact hb.trans (hB.negative ha).1
  obtain ⟨C,⟨D,_⟩,_⟩ := hB.active b hlt
  obtain ⟨c,hc,hc'⟩ := exists_between D.fold.1
  obtain ⟨ht,hn⟩ := D.below c ⟨hc,hc'⟩
  refine ⟨c,hc,ht,hn,le_antisymm (bound_two ((h.row b).cSweep.admissible c) hc.le) ?_⟩
  exact ht.1.symm.le.trans (distinct_cycles _)

/-- A negative leading term in the primitive excludes every positive
initial monotonicity interval. -/
private theorem zero_prefix (h : Admissible μ) (hc : μ.c = 0)
    (hs : μ.b < 0 ∨ (μ.b = 0 ∧ μ.a < 0)) :
    OddRoots.NegativePrefix (phi μ) := by
  obtain ⟨g,hg,hg'⟩ := factored h.1
  have hf : ∃ (n : ℕ) (G : ℝ → ℝ), Continuous G ∧
      (∀ z, shape μ z = z^n * G z) ∧ G 0 < 0 := by
    rcases hs with hb|⟨hb,ha⟩
    · refine ⟨1,fun z => z^2*g z + μ.a*z + μ.b,by fun_prop,?_,by simpa using hb⟩
      intro z
      rw [shape,hg',hc]
      ring
    refine ⟨2,fun z => z*g z + μ.a,by fun_prop,?_,by simpa using ha⟩
    intro z
    rw [shape,hg',hc,hb]
    ring
  obtain ⟨n,G,hG,he,hn⟩ := hf
  have excl (q : ℝ) (hq : 0 < q) (hr : StrictMonoOn (phi μ) (Icc 0 q)) : False := by
    have hx : ∀ᶠ x in 𝓝[>] (0:ℝ), G (2*x) < 0 := by
      have hcont : Continuous (fun x : ℝ => G (2*x)) := by fun_prop
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hn)))
    obtain ⟨x,hx',hx''⟩ := (hx.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hq))).exists
    have hpos := hr (left_mem_Icc.mpr hq.le) ⟨hx''.1.le,hx''.2.le⟩ hx''.1
    rw [OddGain.phi_zero,profile μ hx''.1,he] at hpos
    have hz := mul_pos two_pos hx''.1
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos μ.positive.le
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (pow_pos hz n).le hx'.le)))
  rcases OddRoots.positive_intervals μ.positive
      (OddRoots.classify_nonneg h.1 h.2 μ.shape μ.a μ.b μ.c hc.ge) with
    H|H|⟨u,v,H,hm,_⟩
  · exact (excl 1 zero_lt_one (H.mono Icc_subset_Ici_self)).elim
  · exact H.prefix_negative (OddGain.phi_zero μ)
  exact (excl _ (half_pos H.pos) hm).elim

/-- The lower endpoint of a parameter sweep already has positive gap
at every sufficiently large peak. -/
theorem Sweep.positive_tail {m : ℝ → Model} (g : Sweep m) :
    ∃ d > 0, ∀ t > d, live (m 0) t ∧ 0 < E (m 0) t := by
  obtain ⟨B,hB,hb⟩ := g.floor
  obtain ⟨D,hD,hD'⟩ := g.far B
  refine ⟨D^2 / 2,by positivity,?_⟩
  intro t ht
  have hp := g.initial t (lt_trans (by positivity) ht)
  have hu : D < Real.sqrt (2*t) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlt := (lower_bound hp hB hb).trans_lt ((hD' _ hu.le).trans_le (peak_upper hp))
  have hz : E (m 0) t = (α (m 0) t ^ 2 - β (m 0) t ^ 2) / 2 := by
    unfold E OddAxis.D AnalyticFlow.energy α β
    rw [neg_sq]
  refine ⟨hp,?_⟩
  rw [hz]
  nlinarith [hp.β_pos]

/-- On the plane c = 0 a negative cubic term, or a negative quintic
term with zero cubic, gives exactly one simple attracting cycle. -/
theorem zero_attractor (h : coeff μ) (hs : b < 0 ∨ (b = 0 ∧ μ.a < 0)) :
    let M := base μ b
    ∃ Γ, {Λ | Orbit M Λ} = {Γ} ∧ IsLimitCycle M Γ ∧ multiplicity M Γ = 1 ∧
      Attracting M (sectionPoint Γ) ∧
      ∃ t, live M t ∧ E M t = 0 ∧ α M t = sectionPoint Γ ∧
        0 < deriv (E M) t ∧ multiplier M t ∈ Ioo 0 1 := by
  let M := base μ b
  have H : Admissible M := (h.row b).cSweep.admissible 0
  have hp : OddRoots.NegativePrefix (phi M) := zero_prefix H rfl hs
  have negtest : ∃ r, neg (base μ) (b,r) := by
    rcases hs with hb|⟨rfl,ha⟩
    · exact negative_b h.adm hb
    exact negative_a h.adm ha
  obtain ⟨r,hr,he⟩ := negtest
  obtain ⟨d,_,hd⟩ := (h.row b).cSweep.positive_tail
  obtain ⟨s,hs⟩ := exists_gt (max d r)
  obtain ⟨hs₁,hs₂⟩ := hd s ((le_max_left _ _).trans_lt hs)
  have h₁ : test M r (-1) := ⟨hr,by simpa using (show E M r < 0 from he)⟩
  have h₂ : test M s (-(-1)) := ⟨hs₁,by simpa using (show 0 < E M s from hs₂)⟩
  obtain ⟨t,_,ht,hz⟩ := crossing h₁ h₂ ((le_max_right _ _).trans_lt hs)
  have hu : 0 < deriv (E M) t := (ht.candidate_of_prefix hp hz.ge).prefix_deriv hp
  obtain ⟨Γ,hΓ,heq,hm⟩ := energy_cycle H ht hz
  have hbound : (cycleMarks M).encard ≤ 1 := by
    rw [cycle_count,order_count (H.energy_bound.trans (cap_le _))]
    exact prefix_total (live_interval M) hp
  have hone : {Λ | Orbit M Λ} = {Γ} := by
    symm
    apply (finite_singleton Γ).eq_of_subset_of_encard_le (singleton_subset_iff.mpr hΓ)
    rw [encard_singleton]
    exact (distinct_cycles M).trans hbound
  refine ⟨Γ,hone,H.limit_cycle.mpr hΓ,?_,?_,t,ht,hz,heq.symm,hu,(ht.multiplier hz).1.mp hu⟩
  · rw [hm]
    simp [weight,hz,hu.ne']
  rw [heq]
  exact ht.attracting hz hu

/-- The derivative refers to the globally defined frontier. The two
partial derivatives keep the critical peak fixed. -/
theorem Bstar_slope (h : coeff μ) (ha : a < 0) :
    let b := WLead.Bstar μ a
    ∃ t, critical (adjust μ a b 0) t ∧
      0 < deriv (fun w => E (adjust μ w b 0) t) a ∧
      0 < deriv (fun v => E (adjust μ a v 0) t) b ∧
      AnalyticAt ℝ (WLead.Bstar μ) a ∧
      deriv (WLead.Bstar μ) a =
        -deriv (fun w => E (adjust μ w b 0) t) a / deriv (fun v => E (adjust μ a v 0) t) b ∧
      deriv (WLead.Bstar μ) a < 0 := by
  let b := WLead.Bstar μ a
  let M := adjust μ a b 0
  obtain ⟨hb,_,D⟩ := (WLead.Bstar_spec h a).negative ha
  obtain ⟨t,ht⟩ := D.fold.2
  have hs : critical M t := ht
  have ht₀ := hs.1.hits.1
  have live₀ (u v s : ℝ) (hs' : 0 < s) : live (adjust μ u v 0) s :=
    live_of_zero (μ := adjust μ u v 0) h.adm rfl hs'
  have eq (u v : ℝ) :
      EndTrace.extended μ.tail ((μ.ε,u,v,0),t) = E (adjust μ u v 0) t :=
    ((EndTrace.shooting (μ := adjust μ u v 0) h.adm.1 ht₀).2.1 (live₀ u v t ht₀)).2
  have hp : 0 < deriv (fun w => E (adjust μ w b 0) t) a := by
    rw [← show EndTrace.inA M t = (fun w => E (adjust μ w b 0) t) from funext (fun w => eq w b)]
    exact (EndTrace.section_a (μ := M) h.adm.1 ht₀).2 hs.1
  have hq : 0 < deriv (fun v => E (adjust μ a v 0) t) b := by
    rw [← show EndTrace.inB M t = (fun v => E (adjust μ a v 0) t) from funext (eq a)]
    exact (EndTrace.section_b (μ := M) h.adm.1 ht₀).2 hs.1
  let F := fun p : DoubleChart.Args => E (adjust μ p.1.1 p.1.2 0) p.2
  let k := fun p : DoubleChart.Args => ((μ.ε,p.1.1,p.1.2,(0:ℝ)),p.2)
  have hf : ContDiffAt ℝ ω F ((a,b),t) := by
    have hk : ContDiffAt ℝ ω k ((a,b),t) := by unfold k; fun_prop
    exact (AnalyticFlow.energy_analytic μ.tail (k ((a,b),t)) hs.1).contDiffAt.comp _ hk
  have hv := direction (μ := M) h.adm le_rfl hs.1 hs.2.1 hs.2.2
  obtain ⟨B,Z,hB,hZ,ab,az,hd,hz⟩ :=
    DoubleChart.branch (F := F) hf hs.2.1 hs.2.2 hv.ne' hq.ne'
  have eqB : WLead.Bstar μ =ᶠ[𝓝 a] B := by
    have hB₀ : 0 < B a := hB.symm ▸ hb
    have hZ₀ : 0 < Z a := hZ.symm ▸ ht₀
    filter_upwards [gt_mem_nhds ha,ab.continuousAt.eventually (lt_mem_nhds hB₀),
      az.continuousAt.eventually (lt_mem_nhds hZ₀),hz] with w hw hwB hwZ hwE
    exact WLead.identify h hw hwB ⟨live₀ w (B w) (Z w) hwZ,hwE⟩
  refine ⟨t,hs,hp,hq,ab.congr eqB.symm,eqB.deriv_eq.trans hd,?_⟩
  rw [eqB.deriv_eq,hd]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) hq

/-- The basin of the attracting outer cycle omits an open neighborhood
of the equilibrium whenever the two intercepts are distinct. -/
theorem Partition.hidden {p q : ℝ} (H : Partition μ p q) (hp : p < q) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0,0) ∈ U ∧
      ∀ x y, Forward μ x y → (x 0,y 0) ∈ U → ToOrigin x y ∧ ¬ ToCycle μ q x y := by
  obtain ⟨_,_,F,hf,hr,_⟩ := H
  refine ⟨{z | F z < 0},isOpen_lt hf.cont continuous_const,hf.origin,?_⟩
  intro x y he hu
  have hn : F (x 0,y 0) < 0 := hu
  obtain ⟨h₁,_,_,h₂,_⟩ := hr x y he
  exact ⟨h₁.mpr hn,fun h => hn.asymm ((h₂ hp).1.mp h)⟩

/-- Lyapunov stability in the original phase coordinates. -/
def StableRest (μ : Model) :=
  ∀ r > (0:ℝ), ∃ d > (0:ℝ), ∀ x y, Forward μ x y → x 0 ^ 2 + y 0 ^ 2 < d^2 →
    ∀ t ≥ 0, x t ^ 2 + y t ^ 2 < r^2

theorem coeff.stable_rest (h : coeff μ) (hc : 0 < μ.c) : StableRest μ := by
  obtain ⟨b,hb,hf⟩ := h.cSweep.start μ.c hc
  have hsign (u : ℝ) (hu : u^2 < b^2) : 0 ≤ u * force μ u := by
    exact local_dissipation (μ := μ) hf (abs_lt.mpr (by constructor <;> nlinarith))
  intro r hr
  let d := min b r
  have hd : 0 < d := lt_min hb hr
  have hdb : d^2 ≤ b^2 := pow_le_pow_left₀ hd.le (min_le_left _ _) 2
  have hdr : d^2 ≤ r^2 := pow_le_pow_left₀ hd.le (min_le_right _ _) 2
  refine ⟨d,hd,?_⟩
  intro x y H hi t ht
  let W := fun j => x j ^ 2 + y j ^ 2
  have hW (j) (hj : 0 ≤ j) : HasDerivAt W (-2 * (x j * force μ (x j))) j := by
    refine (((H j hj).dx.pow 2).add ((H j hj).dy.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have cont : ContinuousOn W (Icc 0 t) :=
    fun j hj => (hW j hj.1).continuousAt.continuousWithinAt
  by_contra! bad
  let S := {j ∈ Icc 0 t | d^2 ≤ W j}
  have hs : IsCompact S := cont.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc (d^2)
  have hm : t ∈ S := ⟨right_mem_Icc.mpr ht,hdr.trans bad⟩
  obtain ⟨u,hu,hmin⟩ := hs.exists_isLeast ⟨t,hm⟩
  have sub : Icc 0 u ⊆ Icc 0 t := Icc_subset_Icc le_rfl hu.1.2
  have ha : AntitoneOn W (Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cont.mono sub)
    · rw [interior_Icc]
      exact fun j hj => (hW j hj.1.le).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro j hj
    have hw : W j < d^2 := lt_of_not_ge fun hh =>
      hj.2.not_ge (hmin (show j ∈ S from ⟨sub (Ioo_subset_Icc_self hj),hh⟩))
    have hx : x j ^ 2 < b^2 :=
      (le_add_of_nonneg_right (sq_nonneg (y j))).trans_lt (hw.trans_le hdb)
    rw [(hW j hj.1.le).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hsign _ hx)
  exact hi.not_ge (hu.2.trans (ha (left_mem_Icc.mpr hu.1.1)
    (right_mem_Icc.mpr hu.1.1) hu.1.1))

/-- With positive linear damping and no cycle the origin is globally
asymptotically stable. -/
theorem coeff.global_rest (h : coeff μ) (hc : 0 < μ.c) (he : noneAt μ) :
    Evolution μ ∧ StableRest μ ∧ Rest μ :=
  ⟨existence_unique h,h.stable_rest hc,rest_of_empty h hc he⟩

theorem coeff.destination (h : coeff μ) (hc : 0 < μ.c)
    {x y : ℝ → ℝ} (H : Forward μ x y) :
    ToOrigin x y ∨ ∃ p, ToCycle μ p x y := by
  have part {p q : ℝ} (hp : Partition μ p q) : ToOrigin x y ∨ ∃ s, ToCycle μ s x y := by
    rcases (hp.1.destinations h hc x y H).1 with h₀|h₁|h₂
    · exact .inl h₀
    · exact .inr ⟨p,h₁⟩
    exact .inr ⟨q,h₂⟩
  obtain ⟨B,hB,_⟩ := h.phase
  rcases lt_or_ge μ.b B with hb|hb
  · obtain ⟨C,hC,_⟩ := hB.active μ.b hb
    rcases lt_trichotomy μ.c C with hl|he|hr
    · obtain ⟨p,q,_,hp⟩ := hC.under μ.c ⟨hc,hl⟩
      exact part (p := p) (q := q) hp
    · subst C
      obtain ⟨p,hp⟩ := hC.atFold
      exact part (p := p) (q := p) hp
    exact .inl ((hC.over μ.c hr).2 x y H)
  exact .inl ((hB.inactive μ.b hb μ.c hc).2 x y H)

/-- The bound is uniform in forward time for each individual orbit.
Its size may depend on the parameters and the initial condition. -/
theorem coeff.forward_bounded (h : coeff μ) (hc : 0 < μ.c)
    {x y : ℝ → ℝ} (H : Forward μ x y) :
    ∃ R > (0:ℝ), ∀ s ≥ 0, ‖(x s,y s)‖ ≤ R := by
  let z := fun s => (x s,y s)
  have tail : ∃ D : ℝ, ∀ᶠ s in atTop, ‖z s‖ ≤ D := by
    rcases h.destination hc H with h₀|⟨_,Γ,hΓ,_,hn⟩
    · have ht : Tendsto z atTop (𝓝 0) := h₀.1.prodMk_nhds h₀.2
      exact ⟨1,(ht.norm.eventually (gt_mem_nhds (by simp))).mono (fun _ hs => le_of_lt hs)⟩
    obtain ⟨M,hM⟩ := hΓ.compact.exists_bound_of_continuousOn
      (continuousOn_id : ContinuousOn id Γ)
    refine ⟨M+1,?_⟩
    filter_upwards [hn 1 zero_lt_one] with s hs
    obtain ⟨w,hw,hd⟩ := hs
    have hd' : ‖z s - w‖ < 1 := (dist_eq_norm _ _).symm.trans_lt hd
    have hw' : ‖w‖ ≤ M := hM w hw
    exact (norm_le_norm_sub_add (z s) w).trans (by linarith)
  obtain ⟨D,hD⟩ := tail
  obtain ⟨T,hT⟩ := eventually_atTop.1 hD
  have hz : ContinuousOn z (Icc 0 T) := fun s hs =>
    (((H s hs.1).dx.continuousAt).prodMk (H s hs.1).dy.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  refine ⟨max 1 (max M D),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro s hs
  apply le_trans _ (le_max_right _ _)
  rcases le_total s T with hl|hr
  · exact (hM s ⟨hs,hl⟩).trans (le_max_left _ _)
  exact (hT s hr).trans (le_max_right _ _)

end Rotor.DGlobal
end
