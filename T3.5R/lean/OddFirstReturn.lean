import OddPeriodic
import OddSection

/-! The physical first-return map for an odd damping primitive. Its value
is the second iterate of the half-return and its time is intrinsic to the
initial section point. -/
open Set Filter Septic
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {u v w l r : ℝ} {x y X Y : ℝ → ℝ}

theorem starts_open (μ : Model) : IsOpen (starts μ) := by
  rw [starts_eq_range]
  exact ReturnMap.section_open (live_open μ) (fun _ h => to_regular (live.α_analytic h))
    (fun _ h => live.α_deriv h)

theorem returnDomain_open (μ : Model) : IsOpen (returnDomain μ) := by
  have h := starts_open μ
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have hc := (next_analytic hs.1).continuousAt
  exact inter_mem (h.mem_nhds hs.1) (hc.preimage_mem_nhds (h.mem_nhds hs.2))

/-- Shift the origin of time to zero. -/
theorem Right.at_zero (h : Right μ u v) :
    ∃ (x y : ℝ → ℝ) (T : ℝ), 0 < T ∧ (∀ t ∈ Icc 0 T, SolvesAt μ x y t) ∧
      x 0 = 0 ∧ y 0 = u ∧ x T = 0 ∧ y T = -v ∧ ∀ t ∈ Ioo 0 T, 0 < x t := by
  obtain ⟨x,y,l,r,hlr,ho,xl,yl,xr,yr,hp⟩ := h
  refine ⟨fun t => x (t+l),fun t => y (t+l),r-l,sub_pos.mpr hlr,?_,
    by simpa using xl,by simpa using yl,by simpa using xr,by simpa using yr,?_⟩
  · intro t ht
    exact (ho (t+l) ⟨by linarith [ht.1],by linarith [ht.2]⟩).shift
  · intro t ht
    exact hp _ ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem solution_C1 (hlr : l < r) (ho : ∀ t ∈ Icc l r, SolvesAt μ x y t) :
    ContDiffOn ℝ 1 x (Icc l r) ∧ ContDiffOn ℝ 1 y (Icc l r) := by
  have hd := uniqueDiffOn_Icc hlr
  have hx : DifferentiableOn ℝ x (Icc l r) :=
    fun t ht => (ho t ht).dx.differentiableAt.differentiableWithinAt
  have hy : DifferentiableOn ℝ y (Icc l r) :=
    fun t ht => (ho t ht).dy.differentiableAt.differentiableWithinAt
  have xc := hx.continuousOn
  have yc := hy.continuousOn
  rw [contDiffOn_one_iff_derivWithin hd,contDiffOn_one_iff_derivWithin hd]
  refine ⟨⟨hx,?_⟩,⟨hy,?_⟩⟩
  · have h : ContinuousOn (fun t => y t - force μ (x t)) (Icc l r) :=
      yc.sub ((force_smooth μ).continuous.comp_continuousOn xc)
    exact h.congr fun t ht => (ho t ht).dx.hasDerivWithinAt.derivWithin (hd t ht)
  · exact xc.neg.congr fun t ht => (ho t ht).dy.hasDerivWithinAt.derivWithin (hd t ht)

/-- Join two solutions having the same phase point, preserving the
two-sided derivative at the join as well as at both endpoints. -/
theorem join_solutions {s : ℝ} (_hs : s ∈ Ioo l r)
    (ha : ∀ t ∈ Icc l s, SolvesAt μ x y t)
    (hb : ∀ t ∈ Icc s r, SolvesAt μ X Y t)
    (hx : x s = X s) (hy : y s = Y s) :
    ∃ U V : ℝ → ℝ, (∀ t ∈ Icc l r, SolvesAt μ U V t) ∧
      EqOn U x (Iic s) ∧ EqOn V y (Iic s) ∧ EqOn U X (Ici s) ∧ EqOn V Y (Ici s) := by
  let G := fun (f g : ℝ → ℝ) (t : ℝ) => if t ≤ s then f t else g t
  have left (f g) : EqOn (G f g) f (Iic s) := fun _ ht => ite_eq_left ht
  have right {f g} (e : f s = g s) : EqOn (G f g) g (Ici s) := by
    intro t ht
    rcases (show s ≤ t from ht).eq_or_lt with he|he
    · rw [← he,left f g (mem_Iic.mpr le_rfl),e]
    exact ite_eq_right he.not_ge
  refine ⟨G x X,G y Y,?_,left x X,left y Y,right hx,right hy⟩
  intro t ht
  have l' (h : t ≤ s) := within_vector (ha t ⟨ht.1,h⟩) (left x X) (left y Y) h
  have r' (h : s ≤ t) := within_vector (hb t ⟨h,ht.2⟩) (right hx) (right hy) h
  rcases lt_trichotomy t s with h|h|h
  · exact solvesAt_of_vector ((l' h.le).hasDerivAt (Iic_mem_nhds h))
  · have d := (l' h.le).union (r' h.ge)
    rw [Iic_union_Ici] at d
    exact solvesAt_of_vector (d.hasDerivAt univ_mem)
  · exact solvesAt_of_vector ((r' h.le).hasDerivAt (Ici_mem_nhds h))

/-- An actual forward solution with no positive-axis hit between
departure and its stated return. -/
structure FirstReturn (μ : Model) (u v : ℝ) (x y : ℝ → ℝ) (T : ℝ) : Prop where
  time : 0 < T
  initial : x 0 = 0 ∧ y 0 = u
  final : x T = 0 ∧ y T = v
  start_pos : 0 < u
  finish_pos : 0 < v
  ode : ∀ t ∈ Icc 0 T, SolvesAt μ x y t
  first : ∀ t ∈ Ioo 0 T, x t = 0 → ¬ 0 < y t

/-- An explicit two-leg trajectory for every point of the full
section domain, with exactly one intermediate axis crossing. -/
theorem return_path (h : u ∈ returnDomain μ) :
    ∃ (x y : ℝ → ℝ) (S T : ℝ),
      FirstReturn μ u (nextHit μ (nextHit μ u)) x y T ∧
      ContDiffOn ℝ 1 x (Icc 0 T) ∧ ContDiffOn ℝ 1 y (Icc 0 T) ∧
      S ∈ Ioo 0 T ∧ y S = -nextHit μ u ∧ y S < 0 ∧
      (∀ t ∈ Ioo 0 S, 0 < x t) ∧ (∀ t ∈ Ioo S T, x t < 0) ∧
      ∀ t ∈ Ioo 0 T, x t = 0 ↔ t = S := by
  have ha : Right μ u (nextHit μ u) := right_next.mpr ⟨h.1,rfl⟩
  have hb : Right μ (nextHit μ u) (nextHit μ (nextHit μ u)) := right_next.mpr ⟨h.2,rfl⟩
  obtain ⟨x,y,S,hS,hx,x0,y0,xS,yS,xp⟩ := ha.at_zero
  obtain ⟨X,Y,P,hP,hX,X0,Y0,XP,YP,Xp⟩ := hb.at_zero
  let W := fun t => -X (t + -S)
  let Z := fun t => -Y (t + -S)
  have hw (t : ℝ) (ht : t ∈ Icc S (S+P)) : SolvesAt μ W Z t :=
    (hX (t + -S) ⟨by linarith [ht.1],by linarith [ht.2]⟩).shift.central
  have hsp : S < S + P := lt_add_of_pos_right _ hP
  obtain ⟨U,V,ho,ul,vl,ur,vr⟩ := join_solutions
    (show S ∈ Ioo 0 (S+P) from ⟨hS,hsp⟩) hx hw
    (by simp [W,xS,X0]) (by simp [Z,yS,Y0])
  have hu : U S = 0 := (ul (mem_Iic.mpr le_rfl)).trans xS
  have hv : V S = -nextHit μ u := (vl (mem_Iic.mpr le_rfl)).trans yS
  have hn : V S < 0 := hv.trans_lt (neg_neg_of_pos ha.bottom)
  have hl (t : ℝ) (ht : t ∈ Ioo 0 S) : 0 < U t := by
    rw [ul (mem_Iic.mpr ht.2.le)]
    exact xp t ht
  have hr (t : ℝ) (ht : t ∈ Ioo S (S+P)) : U t < 0 := by
    rw [ur (mem_Ici.mpr ht.1.le)]
    exact neg_neg_of_pos (Xp _ ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hz (t : ℝ) (ht : t ∈ Ioo 0 (S+P)) : U t = 0 ↔ t = S := by
    constructor
    · intro e
      exact le_antisymm (le_of_not_gt (fun g => (hr t ⟨g,ht.2⟩).ne e))
        (le_of_not_gt (fun g => (hl t ⟨ht.1,g⟩).ne' e))
    · rintro rfl
      exact hu
  obtain ⟨cu,cv⟩ := solution_C1 (hS.trans hsp) ho
  refine ⟨U,V,S,S+P,?_,cu,cv,⟨hS,hsp⟩,hv,hn,hl,hr,hz⟩
  refine ⟨hS.trans hsp,⟨(ul (mem_Iic.mpr hS.le)).trans x0,
    (vl (mem_Iic.mpr hS.le)).trans y0⟩,?_,ha.top,hb.bottom,ho,?_⟩
  · rw [ur (mem_Ici.mpr hsp.le),vr (mem_Ici.mpr hsp.le)]
    simp [W,Z,show S + P + -S = P by ring,XP,YP]
  · intro t ht h0
    rw [(hz t ht).mp h0]
    exact hn.not_gt

/-- A return to the axis from a positive starting ordinate has an
earliest hit, even when the solution is supplied only on a closed
time interval. -/
theorem right_until (hlr : l < r)
    (ho : ∀ t ∈ Icc l r, SolvesAt μ x y t)
    (xl : x l = 0) (yl : 0 < y l) (xr : x r = 0) :
    ∃ s ∈ Ioc l r, x s = 0 ∧ Right μ (y l) (-y s) := by
  have hc : ContinuousOn x (Icc l r) := fun _ h => (ho _ h).dx.continuousAt.continuousWithinAt
  have hd : 0 < deriv x l := by
    rw [(ho l (left_mem_Icc.mpr hlr.le)).dx.deriv,xl]
    simpa [force_zero] using yl
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd xl
  have hp : ∀ᶠ t in 𝓝[>] l, 0 < x t := by
    filter_upwards [nhdsWithin_le_nhds he,self_mem_nhdsWithin] with t ht (hlt : l < t)
    rw [← sign_eq_one_iff,ht,sign_eq_one_iff]
    exact sub_pos.mpr hlt
  obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min hv hlr)
  have hqr := (lt_min_iff.mp hq').2
  have hpq : 0 < x q := hsub ⟨hq,(lt_min_iff.mp hq').1⟩
  have hcq := hc.mono (Icc_subset_Icc hq.le le_rfl)
  have compact : IsCompact (Icc q r ∩ x ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hcq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s,hs,hmin⟩ := compact.exists_isLeast
    ⟨r,⟨hqr.le,le_rfl⟩,xr⟩
  have hls := hq.trans_le hs.1.1
  refine ⟨s,⟨hls,hs.1.2⟩,hs.2,x,y,l,s,hls,
    fun t ht => ho t ⟨ht.1,ht.2.trans hs.1.2⟩,xl,rfl,hs.2,(neg_neg _).symm,?_⟩
  intro t ht
  rcases le_total t q with h|h
  · exact hsub ⟨ht.1,h.trans_lt (lt_min_iff.mp hq').1⟩
  by_contra! hn
  have htr := ht.2.le.trans hs.1.2
  obtain ⟨z,hz,hzx⟩ := intermediate_value_Icc' h (hcq.mono (Icc_subset_Icc le_rfl htr))
    (show (0 : ℝ) ∈ Icc (x t) (x q) from ⟨hn,hpq.le⟩)
  exact (hz.2.trans_lt ht.2).not_ge (hmin
    (show z ∈ Icc q r ∩ x ⁻¹' {0} from ⟨⟨hz.1,hz.2.trans htr⟩,hzx⟩))

theorem FirstReturn.actual {T : ℝ} (H : FirstReturn μ u v x y T) :
    u ∈ returnDomain μ ∧ nextHit μ (nextHit μ u) = v := by
  have h0 : 0 < y 0 := H.initial.2.symm ▸ H.start_pos
  obtain ⟨s,hs,hxs,h₁⟩ := right_until H.time H.ode H.initial.1 h0 H.final.1
  have hneg := h₁.bottom
  have hst : s < T := hs.2.lt_of_ne (by
    intro e
    rw [e,H.final.2] at hneg
    exact (neg_neg_of_pos H.finish_pos).not_gt hneg)
  have hsol : ∀ t ∈ Icc s T, SolvesAt μ (fun j => -x j) (fun j => -y j) t :=
    fun t ht => (H.ode t ⟨hs.1.le.trans ht.1,ht.2⟩).central
  obtain ⟨p,hp,hxp,h₂⟩ := right_until hst hsol (by simp [hxs]) hneg (by simp [H.final.1])
  change Right μ (-y s) (- -y p) at h₂
  rw [neg_neg] at h₂
  have he : p = T := hp.2.eq_or_lt.resolve_right fun hlt =>
    H.first p ⟨hs.1.trans hp.1,hlt⟩ (neg_eq_zero.mp hxp) h₂.bottom
  rw [he,H.final.2] at h₂
  rw [H.initial.2] at h₁
  obtain ⟨ha,ea⟩ := right_next.mp h₁
  obtain ⟨hb,eb⟩ := right_next.mp h₂
  exact ⟨⟨ha,ea.symm ▸ hb⟩,by rw [ea,eb]⟩

theorem first_return_iff :
    (∃ x y T, FirstReturn μ u v x y T) ↔
    u ∈ returnDomain μ ∧ nextHit μ (nextHit μ u) = v := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact h.actual
  · rintro ⟨h,rfl⟩
    obtain ⟨x,y,_,T,hxy,_⟩ := return_path h
    exact ⟨x,y,T,hxy⟩

/-- Uniqueness on the overlap implies uniqueness of the physical
first-return time, independently of the chosen solution extensions. -/
theorem FirstReturn.not_later {S T : ℝ}
    (H : FirstReturn μ u v x y S)
    (K : FirstReturn μ u w X Y T) : S ≤ T := by
  by_contra! h

  have he {a : ℝ} {X Y : ℝ → ℝ} {v : ℝ} (P : FirstReturn μ u v X Y a)
      (ht : T ≤ a) :
      AnalyticFlow.state μ.tail (T,knobs μ,0,u) = (knobs μ,X T,Y T) := by
    have hs : AnalyticFlow.Segment μ.tail T (knobs μ,0,u) (fun j => (knobs μ,X j,Y j)) := by
      refine ⟨Prod.ext rfl (Prod.ext P.initial.1 P.initial.2),?_⟩
      rw [uIcc_of_le K.time.le]
      intro j hj
      have d := P.ode j ⟨hj.1,hj.2.trans ht⟩
      exact (hasDerivAt_const j (knobs μ)).prodMk d.vector
    exact hs.eval
  have hxy := Prod.mk.inj (Prod.mk.inj ((he H h.le).symm.trans (he K le_rfl))).2
  exact H.first T ⟨K.time,h⟩ (hxy.1.trans K.final.1)
    ((hxy.2.trans K.final.2).symm ▸ K.finish_pos)

theorem FirstReturn.unique {S T : ℝ}
    (H : FirstReturn μ u v x y S)
    (K : FirstReturn μ u w X Y T) : S = T ∧ v = w :=
  ⟨(H.not_later K).antisymm (K.not_later H),H.actual.2.symm.trans K.actual.2⟩

theorem FirstReturn.displacement {T : ℝ} (H : FirstReturn μ u v x y T) :
    ReturnMap.displacement (nextHit μ) u = v - u := by
  rw [ReturnMap.displacement,H.actual.2]

/-- A return function specified by physical trajectories gives the same
germ, hence exactly the same vanishing tests, as the second iterate.
Its extension off the return domain is arbitrary. -/
theorem first_return_germ {R : ℝ → ℝ} (h : u ∈ returnDomain μ)
    (hr : ∀ s ∈ returnDomain μ, ∃ x y T, FirstReturn μ s (R s) x y T) :
    (fun s => R s - s) =ᶠ[𝓝 u] ReturnMap.displacement (nextHit μ) ∧
    ReturnMap.SameOrder (fun s => R s - s) u (ReturnMap.displacement (nextHit μ)) u ∧
    analyticOrderAt (fun s => R s - s) u = analyticOrderAt (ReturnMap.displacement (nextHit μ)) u := by
  have he : (fun s => R s - s) =ᶠ[𝓝 u] ReturnMap.displacement (nextHit μ) := by
    filter_upwards [(returnDomain_open μ).mem_nhds h] with s hs
    obtain ⟨_,_,_,hp⟩ := hr s hs
    exact hp.displacement.symm
  have ho : ReturnMap.SameOrder (fun s => R s - s) u
      (ReturnMap.displacement (nextHit μ)) u :=
    ⟨by rw [he.eq_of_nhds],fun _ => by rw [he.deriv_eq],
     fun _ _ => by rw [he.deriv.deriv_eq],fun _ _ _ => by rw [he.deriv.deriv.deriv_eq]⟩
  exact ⟨he,ho,analyticOrderAt_congr he⟩

/-- The statement remains valid when the physical return map is given
only locally near the initial point, as for a usual Poincaré section. -/
theorem physical_order {R : ℝ → ℝ}
    (hr : ∀ᶠ s in 𝓝 u, ∃ x y T, FirstReturn μ s (R s) x y T) :
    AnalyticAt ℝ (fun s => R s - s) u ∧
    analyticOrderAt (fun s => R s - s) u = analyticOrderAt (Δ μ) u := by
  have he : (fun s => R s - s) =ᶠ[𝓝 u] Δ μ := by
    filter_upwards [hr] with s hs
    obtain ⟨_,_,_,hp⟩ := hs
    exact hp.displacement.symm
  obtain ⟨_,_,_,h⟩ := hr.self_of_nhds
  exact ⟨(return_analytic (μ := μ) (s := u) h.actual.1).congr he.symm,
    analyticOrderAt_congr he⟩

end Rotor.OddOrbit
end
