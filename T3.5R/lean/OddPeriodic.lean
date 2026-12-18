import OddRightOrder
import Return
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.ToIntervalMod

/-! From matched right arcs to periodic orbit images for a finite odd tail.
The antiperiodic extension is checked at the two joins. Local uniqueness
and the order of consecutive axis hits identify the orbit by a single
positive ordinate. -/

open Set Filter SignType
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {l r s t p u v : ℝ} {x y X Y : ℝ → ℝ}
variable {Γ Δ : Set (ℝ × ℝ)}

def field (μ : Model) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 - force μ z.1, -z.1)

theorem field_C1 (μ : Model) : ContDiff ℝ 1 (field μ) := by
  have u : ContDiff ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have v : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have hf : ContDiff ℝ 1 (force μ) := (force_smooth μ).of_le (by norm_num)
  exact (v.sub (hf.comp u)).prodMk u.neg

theorem high_odd (l : AnalyticFlow.Tail) (x : ℝ) :
    AnalyticFlow.high l (-x) = -AnalyticFlow.high l x := by
  induction l with
  | nil => simp [AnalyticFlow.high]
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    simp only [AnalyticFlow.high,ih,pow_succ,pow_mul]
    ring

theorem force_odd (μ : Model) (x : ℝ) : force μ (-x) = -force μ x := by
  unfold force AnalyticFlow.friction
  rw [high_odd]
  ring

theorem SolvesAt.central (h : SolvesAt μ x y s) :
    SolvesAt μ (fun t => -x t) (fun t => -y t) s := by
  constructor
  · rw [force_odd]
    convert! h.dx.neg using 1
    ring
  · exact h.dy.neg

theorem SolvesAt.vector (p : SolvesAt μ x y s) :
    HasDerivAt (fun r => (x r, y r)) (field μ (x s, y s)) s :=
  p.dx.prodMk p.dy

theorem solvesAt_of_vector {z : ℝ → ℝ × ℝ}
    (p : HasDerivAt z (field μ (z s)) s) :
    SolvesAt μ (fun r => (z r).1) (fun r => (z r).2) s :=
  by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s p
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s p
    exact ⟨h₁, h₂⟩

theorem local_unique (p : ∀ᶠ r in 𝓝 s, SolvesAt μ x y r)
    (q : ∀ᶠ r in 𝓝 s, SolvesAt μ X Y r) (hx : x s = X s) (hy : y s = Y s) :
    (fun r => (x r, y r)) =ᶠ[𝓝 s] fun r => (X r, Y r) := by
  have hf : ContDiffAt ℝ 1 (field μ) (x s, y s) := (field_C1 μ).contDiffAt
  obtain ⟨K, U, hU, hl⟩ := hf.exists_lipschitzOnWith
  have hg : U ∈ 𝓝 (X s, Y s) := by rwa [← hx, ← hy]
  refine ODE_solution_unique_of_eventually (v := fun _ => field μ)
    (s := fun _ => U) (K := K) (Eventually.of_forall fun _ => hl) ?_ ?_ (Prod.ext hx hy)
  · exact p.and (p.self_of_nhds.vector.continuousAt.preimage_mem_nhds hU) |>.mono
      (fun _ hr => ⟨hr.1.vector, hr.2⟩)
  · exact q.and (q.self_of_nhds.vector.continuousAt.preimage_mem_nhds hg) |>.mono
      (fun _ hr => ⟨hr.1.vector, hr.2⟩)

/-- For two globally defined solutions the set of coincidence times is
closed by continuity and open by local uniqueness. -/
theorem global_unique (p : ∀ r, SolvesAt μ x y r)
    (q : ∀ r, SolvesAt μ X Y r) (hx : x s = X s) (hy : y s = Y s) :
    ∀ r, (x r, y r) = (X r, Y r) := by
  let S := {r | (x r, y r) = (X r, Y r)}
  have hp : Continuous (fun r => (x r, y r)) := continuous_iff_continuousAt.mpr
    fun r => (p r).vector.continuousAt
  have hq : Continuous (fun r => (X r, Y r)) := continuous_iff_continuousAt.mpr
    fun r => (q r).vector.continuousAt
  have hc : IsClosed S := isClosed_eq hp hq
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    have e : (x r, y r) = (X r, Y r) := hr
    exact local_unique (s := r) (Eventually.of_forall p) (Eventually.of_forall q)
      (congrArg Prod.fst e) (congrArg Prod.snd e)
  have h : S = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨s, Prod.ext hx hy⟩
  intro r
  show r ∈ S
  rw [h]
  exact mem_univ _

theorem time_shift (p : ∀ r, SolvesAt μ x y r) (u r : ℝ) :
    SolvesAt μ (fun t => x (t + u)) (fun t => y (t + u)) r :=
  (p (r + u)).shift

theorem aligned (p : ∀ r, SolvesAt μ x y r)
    (q : ∀ r, SolvesAt μ X Y r) (hx : x s = X t) (hy : y s = Y t) :
    ∀ r, (x r, y r) = (X (r + (t - s)), Y (r + (t - s))) := by
  apply global_unique (s := s) p (time_shift q (t - s))
  · rwa [show s + (t - s) = t by ring]
  · rwa [show s + (t - s) = t by ring]

/-- A single common point identifies the two solution images, even if
the parametrizations arrive there at different times. -/
theorem same_image (p : ∀ r, SolvesAt μ x y r)
    (q : ∀ r, SolvesAt μ X Y r) (hx : x s = X t) (hy : y s = Y t) :
    Set.range (fun r => (x r, y r)) = Set.range (fun r => (X r, Y r)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨r, rfl⟩
    exact ⟨r + (t - s), (aligned p q hx hy r).symm⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨r + (s - t), (aligned q p hx.symm hy.symm r).symm⟩

def Orbit (μ : Model) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (x y : ℝ → ℝ) (p : ℝ), 0 < p ∧ Function.Periodic x p ∧ Function.Periodic y p ∧
    (∀ s, SolvesAt μ x y s) ∧ (∃ r s, (x r, y r) ≠ (x s, y s)) ∧
    Γ = range (fun s => (x s, y s))

theorem Orbit.common (p : Orbit μ Γ) (q : Orbit μ Δ)
    {v : ℝ × ℝ} (h : v ∈ Γ) (k : v ∈ Δ) : Γ = Δ := by
  obtain ⟨x,y,_,_,_,_,f,_,rfl⟩ := p
  obtain ⟨X,Y,_,_,_,_,g,_,rfl⟩ := q
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  obtain ⟨hx,hy⟩ := Prod.mk.inj (hs.trans ht.symm)
  exact same_image f g hx hy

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
    (ode : ∀ t, SolvesAt μ x y t) (hx : x s = 0) (hy : 0 < y s) :
    ∃ l r, x l = 0 ∧ x r = 0 ∧ Right μ (-y l) (y s) ∧ Right μ (y s) (-y r) := by
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (ode t).dx.continuousAt
  have pos : 0 < deriv x s := by rw [(ode s).dx.deriv, hx]; simpa [force_zero] using hy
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
    (graph : ∀ u v, Right μ u v → u ∈ S ∧ R u = v)
    (mono : StrictMonoOn R S)
    (hp : 0 < p) (per : Function.Periodic x p)
    (ode : ∀ t, SolvesAt μ x y t) (hy : 0 < y s)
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
    (h : Orbit μ Γ)
    (graph : ∀ u v, Right μ u v → u ∈ S ∧ R u = v)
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

/-- Antiperiodic continuation of scalar data on one half-period. -/
def alternate (hp : 0 < p) (l : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (toIcoDiv hp l t) * x (toIcoMod hp l t)

theorem alternate_anti (hp : 0 < p) (l : ℝ) (x : ℝ → ℝ) :
    Function.Antiperiodic (alternate hp l x) p := by
  intro t
  unfold alternate
  rw [toIcoDiv_add_right, toIcoMod_add_right, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

theorem alternate_on (hp : 0 < p) (h : x (l + p) = -x l) :
    EqOn (alternate hp l x) x (Icc l (l + p)) := by
  have H : EqOn (alternate hp l x) x (Ico l (l + p)) := by
    intro t ht
    have d : toIcoDiv hp l t = 0 := (toIcoDiv_eq_iff hp).mpr (by simpa using ht)
    unfold alternate
    rw [d, zpow_zero, one_mul, (toIcoMod_eq_self hp).mpr ht]
  intro t ht
  rcases ht.2.eq_or_lt with e | k
  · rw [e, alternate_anti hp l x l, H (left_mem_Ico.mpr (lt_add_of_pos_right l hp)), h]
  · exact H ⟨ht.1, k⟩

theorem SolvesAt.anti_shift (h : SolvesAt μ X Y (s + p))
    (hx : Function.Antiperiodic X p) (hy : Function.Antiperiodic Y p) :
    SolvesAt μ X Y s := by
  have d := h.shift.central
  have ex : (fun t => -X (t + p)) = X := funext fun t => by rw [hx t, neg_neg]
  have ey : (fun t => -Y (t + p)) = Y := funext fun t => by rw [hy t, neg_neg]
  rwa [ex, ey] at d

/-- The statement that the extended curve solves the equation is itself
periodic with the shorter period p. -/
theorem solves_periodic (hx : Function.Antiperiodic X p) (hy : Function.Antiperiodic Y p) :
    Function.Periodic (fun t => SolvesAt μ X Y t) p := by
  intro t
  apply propext
  constructor
  · exact fun h => h.anti_shift hx hy
  · intro h
    apply SolvesAt.anti_shift (s := t + p) (p := -p) _ hx.neg hy.neg
    rwa [add_neg_cancel_right]

theorem within_vector {S : Set ℝ} (h : SolvesAt μ x y s)
    (hx : EqOn X x S) (hy : EqOn Y y S) (hs : s ∈ S) :
    HasDerivWithinAt (fun t => (X t, Y t)) (field μ (X s, Y s)) S s := by
  rw [hx hs, hy hs]
  exact h.vector.hasDerivWithinAt.congr_of_mem (fun t ht => Prod.ext (hx ht) (hy ht)) hs

theorem solve_at_join (hp : 0 < p) (hx : Function.Antiperiodic X p)
    (hy : Function.Antiperiodic Y p) (ex : EqOn X x (Icc l (l + p)))
    (ey : EqOn Y y (Icc l (l + p))) (h₀ : SolvesAt μ x y l)
    (h₁ : SolvesAt μ x y (l + p)) : SolvesAt μ X Y l := by
  have left : ∀ {f g : ℝ → ℝ}, Function.Antiperiodic f p →
      EqOn f g (Icc l (l + p)) → EqOn f (fun t => -g (t + p)) (Icc (l - p) l) := by
    intro f g h e t ht
    have m : t + p ∈ Icc l (l + p) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change f t = -g (t + p)
    rw [← e m, h t, neg_neg]
  have L := within_vector h₁.shift.central (left hx ex) (left hy ey)
    (show l ∈ Icc (l - p) l from ⟨by linarith, le_rfl⟩)
  have R := within_vector h₀ ex ey (show l ∈ Icc l (l + p) from ⟨le_rfl, by linarith⟩)
  have d := L.union R
  rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at d
  exact solvesAt_of_vector (d.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith)))

theorem extended_solution (hp : 0 < p) (hx : Function.Antiperiodic X p)
    (hy : Function.Antiperiodic Y p) (ex : EqOn X x (Icc l (l + p)))
    (ey : EqOn Y y (Icc l (l + p))) (h : ∀ t ∈ Icc l (l + p), SolvesAt μ x y t) :
    ∀ t, SolvesAt μ X Y t := by
  intro t
  obtain ⟨s, hs, he⟩ := (solves_periodic (μ := μ) hx hy).exists_mem_Ico hp t l
  rw [he]
  rcases hs.1.eq_or_lt with e | lt
  · rw [← e]
    exact solve_at_join hp hx hy ex ey (h l ⟨le_rfl, by linarith⟩)
      (h (l + p) ⟨by linarith, le_rfl⟩)
  · have m := Ico_subset_Icc_self hs
    exact solvesAt_of_vector ((within_vector (h s m) ex ey m).hasDerivAt (Icc_mem_nhds lt hs.2))

/-- The zeros in the continued first coordinate occur precisely at
integer translates of the initial time by a half-period. -/
theorem alternate_zero_iff (hp : 0 < p) (xl : x l = 0)
    (pos : ∀ t ∈ Ioo l (l + p), 0 < x t) (t : ℝ) :
    alternate hp l x t = 0 ↔ ∃ n : ℤ, t = l + n • p := by
  have h0 : (-1 : ℝ) ^ (toIcoDiv hp l t) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have m := toIcoMod_mem_Ico hp l t
  unfold alternate
  rw [mul_eq_zero, or_iff_right h0]
  constructor
  · intro hz
    have e : toIcoMod hp l t = l := by
      rcases m.1.eq_or_lt with e | k
      · exact e.symm
      · exact ((pos _ ⟨k, m.2⟩).ne' hz).elim
    exact ((toIcoMod_eq_iff hp).mp e).2
  · intro h
    have e : toIcoMod hp l t = l := (toIcoMod_eq_iff hp).mpr
      ⟨left_mem_Ico.mpr (lt_add_of_pos_right l hp), h⟩
    rw [e, xl]

/-- A finite matched right excursion closes to a nonconstant periodic
solution, containing both original axis points. -/
theorem Right.close_details (h : Right μ u u) :
    ∃ Γ, Orbit μ Γ ∧ (0, u) ∈ Γ ∧ (0, -u) ∈ Γ ∧
      (∀ v, (0, v) ∈ Γ → v = u ∨ v = -u) ∧
      ∃ (X Y : ℝ → ℝ) (l p : ℝ), 0 < p ∧ Function.Antiperiodic X p ∧
        Function.Antiperiodic Y p ∧ (∀ t, SolvesAt μ X Y t) ∧
        Γ = range (fun t => (X t, Y t)) ∧ Y l = u ∧
        (∀ t ∈ Ioo l (l + p), 0 < X t) ∧
        (∀ t ∈ Ioo (l + p) (l + 2 * p), X t < 0) ∧
        ∀ t, X t = 0 ↔ ∃ n : ℤ, t = l + n • p := by
  obtain ⟨x, y, l, r, hlr, ode, xl, yl, xr, yr, pos⟩ := h
  let p := r - l
  have hp : 0 < p := sub_pos.mpr hlr
  have he : l + p = r := by unfold p; ring
  let X := alternate hp l x
  let Y := alternate hp l y
  have hx : Function.Antiperiodic X p := alternate_anti hp l x
  have hy : Function.Antiperiodic Y p := alternate_anti hp l y
  have ex : EqOn X x (Icc l (l + p)) := alternate_on hp (by rw [he, xr, xl, neg_zero])
  have ey : EqOn Y y (Icc l (l + p)) := alternate_on hp (by rw [he, yr, yl])
  have d := extended_solution hp hx hy ex ey
    (show ∀ t ∈ Icc l (l + p), SolvesAt μ x y t by rwa [he])
  rw [he] at ex ey
  have L : l ∈ Icc l r := ⟨le_rfl, hlr.le⟩
  have R : r ∈ Icc l r := ⟨hlr.le, le_rfl⟩
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hlr
  have ne : (X l, Y l) ≠ (X s, Y s) := by
    intro eq
    have k : X l = X s := congrArg Prod.fst eq
    rw [ex L, xl, ex (Ioo_subset_Icc_self hs)] at k
    exact (pos s hs).ne k
  have hits : Function.Periodic (fun t => X t = 0 → Y t = u ∨ Y t = -u) p := by
    intro t
    change (X (t + p) = 0 → Y (t + p) = u ∨ Y (t + p) = -u) =
      (X t = 0 → Y t = u ∨ Y t = -u)
    rw [hx t, hy t, neg_eq_zero, neg_inj, neg_eq_iff_eq_neg, or_comm]
  have hpos : ∀ t ∈ Ioo l (l + p), 0 < X t := by
    rw [he]
    intro t ht
    rw [ex (Ioo_subset_Icc_self ht)]
    exact pos t ht
  have hneg : ∀ t ∈ Ioo (l + p) (l + 2 * p), X t < 0 := by
    intro t ht
    have m : t - p ∈ Ioo l (l + p) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h₀ := hx (t - p)
    rw [sub_add_cancel] at h₀
    rw [h₀]
    exact neg_lt_zero.mpr (hpos _ m)
  have hzeros : ∀ t, X t = 0 ↔ ∃ n : ℤ, t = l + n • p :=
    alternate_zero_iff hp xl (by rwa [he])
  refine ⟨range (fun t => (X t, Y t)),
    ⟨X, Y, 2 * p, mul_pos two_pos hp, hx.periodic_two_mul, hy.periodic_two_mul,
      d, ⟨l, s, ne⟩, rfl⟩,
    ⟨l, Prod.ext ((ex L).trans xl) ((ey L).trans yl)⟩,
    ⟨r, Prod.ext ((ex R).trans xr) ((ey R).trans yr)⟩, ?_,
    ⟨X, Y, l, p, hp, hx, hy, d, rfl, (ey L).trans yl, hpos, hneg, hzeros⟩⟩
  rintro v ⟨t, ht⟩
  have hv : Y t = v := congrArg Prod.snd ht
  have hz : X t = 0 := congrArg Prod.fst ht
  obtain ⟨w, hw, eq⟩ := hits.exists_mem_Ico hp t l
  rw [he] at hw
  have hw' : X w = 0 → Y w = u ∨ Y w = -u := by
    intro z
    rcases hw.1.eq_or_lt with e | hlt
    · exact Or.inl (by rw [← e, ey L, yl])
    · rw [ex (Ico_subset_Icc_self hw)] at z
      exact ((pos w ⟨hlt, hw.2⟩).ne' z).elim
  rw [← hv]
  exact (eq.mpr hw') hz

theorem Right.close_section (h : Right μ u u) :
    ∃ Γ, Orbit μ Γ ∧ (0, u) ∈ Γ ∧ (0, -u) ∈ Γ ∧
      ∀ v, (0, v) ∈ Γ → v = u ∨ v = -u := by
  obtain ⟨Γ, hΓ, hu, hv, hits, _⟩ := h.close_details
  exact ⟨Γ, hΓ, hu, hv, hits⟩

theorem Right.close (h : Right μ u u) :
    ∃ Γ, Orbit μ Γ ∧ (0, u) ∈ Γ ∧ (0, -u) ∈ Γ := by
  obtain ⟨Γ, hΓ, hu, hv, _⟩ := h.close_section
  exact ⟨Γ, hΓ, hu, hv⟩

theorem Right.top (h : Right μ u v) : 0 < u := by
  obtain ⟨t,ht,hu,_⟩ := Right.iff_live.mp h
  exact ht.α_pos.trans_eq hu

theorem Right.bottom (h : Right μ u v) : 0 < v := by
  obtain ⟨t,ht,_,hv⟩ := Right.iff_live.mp h
  exact ht.β_pos.trans_eq hv

def returnDomain (μ : Model) :=
  {u ∈ starts μ | nextHit μ u ∈ starts μ}

def returnZeros (μ : Model) :=
  {u ∈ returnDomain μ | Septic.ReturnMap.displacement (nextHit μ) u = 0}

theorem zero_iff_matched : u ∈ returnZeros μ ↔ Right μ u u := by
  rw [right_next]
  constructor
  · rintro ⟨⟨h,k⟩,e⟩
    have hx := Septic.ReturnMap.matched_on (A := id) (B := nextHit μ) (t := u)
      (next_strict μ) h k rfl e
    exact ⟨h,hx.symm⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨h,by rw [k];exact h⟩,by simp [Septic.ReturnMap.displacement,k]⟩

theorem Orbit.hits (p : Orbit μ Γ) :
    ∃ u ∈ returnZeros μ, 0 < u ∧ (0,u) ∈ Γ ∧ (0,-u) ∈ Γ ∧
      ∀ v, (0,v) ∈ Γ → v = u ∨ v = -u := by
  obtain ⟨u,hu,hp,hfix,h₁,h₂⟩ := p.crossing (fun _ _ => right_next.mp) (next_strict μ)
  have h : Right μ u u := right_next.mpr ⟨hu,hfix⟩
  obtain ⟨Δ,q,hΔ,_,only⟩ := h.close_section
  rw [← p.common q h₁ hΔ] at only
  exact ⟨u,zero_iff_matched.mpr h,hp,h₁,h₂,only⟩

/-- The equivalence selects the unique positive hit of each orbit. -/
theorem orbit_bijection (μ : Model) :
    ∃ f : {Γ // Orbit μ Γ} ≃ ↥(returnZeros μ),
      ∀ g, (0,(f g).val) ∈ g.val ∧ ∀ v, 0 < v → (0,v) ∈ g.val → v = (f g).val := by
  have spec (g : {Γ // Orbit μ Γ}) := Classical.choose_spec g.property.hits
  let F : {Γ // Orbit μ Γ} → ↥(returnZeros μ) :=
    fun g => ⟨Classical.choose g.property.hits,(spec g).1⟩
  have mem (g) : (0,(F g).val) ∈ g.val := (spec g).2.2.1
  have unique (g) (v : ℝ) (hv : 0 < v) (hg : (0,v) ∈ g.val) : v = (F g).val :=
    ((spec g).2.2.2.2 v hg).resolve_right
      (ne_of_gt ((neg_neg_of_pos (spec g).2.1).trans hv))
  have inj : Function.Injective F := by
    intro g k e
    exact Subtype.ext (g.property.common k.property (mem g) (by rw [e];exact mem k))
  have sur : Function.Surjective F := by
    intro s
    have h := zero_iff_matched.mp s.property
    obtain ⟨Δ,q,hq,_⟩ := h.close
    exact ⟨⟨Δ,q⟩,Subtype.ext (unique ⟨Δ,q⟩ s.val h.top hq).symm⟩
  exact ⟨Equiv.ofBijective F ⟨inj,sur⟩,fun g => ⟨mem g, unique g⟩⟩

theorem orbit_card (μ : Model) :
    {Γ | Orbit μ Γ}.encard = (returnZeros μ).encard := by
  obtain ⟨f,_⟩ := orbit_bijection μ
  exact Set.encard_congr f
end Rotor.OddOrbit
end
