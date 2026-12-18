module
public import FlowChain
public import Heights

@[expose] public section
/-!
# Physical peak families

Apply the finite-time smooth flow to the positive stationary point
(x,y) = (sqrt(2t), εF(sqrt(2t))). Both crossing times and the axis chart
are obtained from the unmodified physical equations.
-/
open Set Filter MeasureTheory
open scoped Topology
namespace Septic.Axis
open Septic.Physical
noncomputable section

variable {ε a b c t l r s u v w z : ℝ} {x y X Y : ℝ → ℝ}

open Septic.Time

structure Bundle (ε a b c t : ℝ) (X Y : ℝ → ℝ → ℝ) (L R : ℝ → ℝ) : Prop where
  exc : ∀ᶠ s in 𝓝 t, Excursion ε a b c s (fun j => X j s) (fun j => Y j s) (L s) (R s)
  lc : ContinuousAt L t
  rc : ContinuousAt R t
  xc : ∀ j ∈ Icc (L t) (R t), ContDiffAt ℝ 4 (Function.uncurry X) (j,t)
  yc : ∀ j ∈ Icc (L t) (R t), ContDiffAt ℝ 4 (Function.uncurry Y) (j,t)
  ode : ∀ j ∈ Icc (L t) (R t), ∀ᶠ p : ℝ × ℝ in 𝓝 (j,t),
    SolvesAt ε a b c (fun s => X s p.2) (fun s => Y s p.2) p.1

def peakPoint (ε a b c t : ℝ) : Point :=
  (Real.sqrt (2*t),ε * F a b c (Real.sqrt (2*t)))

def phase (ε a b c s t : ℝ) := state ε a b c (s, peakPoint ε a b c t)

theorem peak_smooth (ε a b c : ℝ) (ht : 0 < t) : ContDiffAt ℝ 4 (peakPoint ε a b c) t := by
  have h₁ : ContDiffAt ℝ 4 (fun v : ℝ => Real.sqrt (2*v)) t :=
    (show ContDiffAt ℝ 4 (fun v : ℝ => 2*v) t by fun_prop).sqrt (mul_pos two_pos ht).ne'
  unfold peakPoint F
  exact h₁.prodMk (by fun_prop)

theorem family_near {X Y : ℝ → ℝ → ℝ} (j : ℝ)
    (hx : ContDiffAt ℝ 4 (Function.uncurry X) (j,t))
    (hy : ContDiffAt ℝ 4 (Function.uncurry Y) (j,t))
    (hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (j,t), SolvesAt ε a b c (fun s => X s p.2) (fun s => Y s p.2) p.1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (j,t), FamilyAt ε a b c X Y p.1 p.2 := by
  filter_upwards [hx.eventually (by simp),hy.eventually (by simp),eventually_eventually_nhds.mpr hs]
    with p ha hb hc
  exact ⟨ha.of_le (by norm_num),hb.of_le (by norm_num),
    (show ContinuousAt (fun v : ℝ => (p.1,v)) p.2 by fun_prop).tendsto.eventually hc⟩

theorem Bundle.extension {X Y : ℝ → ℝ → ℝ} {L R : ℝ → ℝ}
    (h : Bundle ε a b c t X Y L R) : ExtendsAt ε a b c t :=
  ⟨X,Y,L t,R t,h.exc.self_of_nhds,h.exc.mono fun _ hv => ⟨hv.peak,hv.turn⟩,
    fun j hj => family_near j (h.xc j hj) (h.yc j hj) (h.ode j hj)⟩

theorem Excursion.segment (h : Excursion ε a b c t x y l r) (hs : s ∈ Icc l r) :
    Segment ε a b c s (peakPoint ε a b c t) (fun j => (x j,y j)) := by
  have hp := h.positive _ ⟨h.left,h.right⟩
  have he : Real.sqrt (2*t) = x 0 := by
    rw [show 2*t = x 0 ^ 2 by linarith [h.peak],Real.sqrt_sq hp.le]
  refine ⟨by simp [peakPoint,he,h.turn],?_⟩
  intro j hj
  have sub : uIcc (0:ℝ) s ⊆ Icc l r := by
    rcases le_total 0 s with ho | ho
    · rw [uIcc_of_le ho]
      exact Icc_subset_Icc h.left.le hs.2
    · rw [uIcc_of_ge ho]
      exact Icc_subset_Icc hs.1 h.right.le
  exact (h.ode j (sub hj)).vector

theorem Excursion.phase_smooth (h : Excursion ε a b c t x y l r) (hs : s ∈ Icc l r) :
    ContDiffAt ℝ 4 (Function.uncurry (phase ε a b c)) (s,t) ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t), Along ε a b c (fun j => phase ε a b c j p.2) p.1 := by
  have ht : 0 < t := by
    rw [← h.peak]
    exact div_pos (pow_pos (h.positive _ ⟨h.left,h.right⟩) 2) two_pos
  let P := fun p : ℝ × ℝ => (p.1,peakPoint ε a b c p.2)
  have hc : ContDiffAt ℝ 4 P (s,t) := contDiffAt_fst.prodMk
    (ContDiffAt.comp (g := peakPoint ε a b c) (f := Prod.snd) _ (peak_smooth ε a b c ht) contDiffAt_snd)
  obtain ⟨he,ho⟩ := (h.segment hs).smooth
  exact ⟨ContDiffAt.comp (g := state ε a b c) (f := P) (s,t) he hc,
    hc.continuousAt.tendsto.eventually (ho.mono fun _ hp => hp.2)⟩

theorem bundle (ht : t ∈ heights ε a b c) : ∃ X Y L R, Bundle ε a b c t X Y L R := by
  have htp := heights_positive ht
  obtain ⟨u,v,x,y,l,r,h,_,_⟩ := ht
  let X := fun j v => (phase ε a b c j v).1
  let Y := fun j v => (phase ε a b c j v).2
  have xc (j) (hj : j ∈ Icc l r) : ContDiffAt ℝ 4 (Function.uncurry X) (j,t) :=
    (h.phase_smooth hj).1.fst
  have yc (j) (hj : j ∈ Icc l r) : ContDiffAt ℝ 4 (Function.uncurry Y) (j,t) :=
    (h.phase_smooth hj).1.snd
  have ode (j) (hj : j ∈ Icc l r) : ∀ᶠ p : ℝ × ℝ in 𝓝 (j,t),
      SolvesAt ε a b c (fun s => X s p.2) (fun s => Y s p.2) p.1 :=
    (h.phase_smooth hj).2.mono fun p hp => solvesAt_of_vector
      (z := fun s => phase ε a b c s p.2) hp
  have hf (j) (hj : j ∈ Icc l r) := family_near j (xc j hj) (yc j hj) (ode j hj)
  have hp : ∀ᶠ v in 𝓝 t, X 0 v ^ 2 / 2 = v ∧ Y 0 v = ε * F a b c (X 0 v) := by
    filter_upwards [eventually_gt_nhds htp] with v hv
    simp only [X,Y,phase,state_zero,peakPoint,Real.sq_sqrt (mul_pos two_pos hv).le]
    constructor
    · ring
    · trivial
  have hx (j) (hj : j ∈ Icc l r) : X j t = x j := congrArg Prod.fst (h.segment hj).eval
  have hlr := (h.left.trans h.right).le
  have left := (hx _ (left_mem_Icc.mpr hlr)).trans h.start
  have right := (hx _ (right_mem_Icc.mpr hlr)).trans h.finish
  have h₀ : Tube ε a b c X Y (fun _ => l) (fun _ => r) t :=
    ⟨h.left,h.right,fun j hj => (hf j hj).self_of_nhds,hp.self_of_nhds.1,hp.self_of_nhds.2,
      left,right,fun j hj => (h.positive j hj).trans_eq (hx _ (Ioo_subset_Icc_self hj)).symm⟩
  obtain ⟨hL,hR⟩ := h₀.shots (hp.mono fun _ hv => hv.1)
  obtain ⟨A,hA,hAC,hAz,hAu⟩ := (hL.family _ right_mem_uIcc).solve_time left hL.transverse
  obtain ⟨B,hB,hBC,hBz,hBu⟩ := (hR.family _ right_mem_uIcc).solve_time right hR.transverse
  have ha : A t = l := hA
  have hb : B t = r := hB
  have lat := ha.trans_lt h.left
  have rbt := h.right.trans_eq hb.symm
  have hm := moving_interval (P := fun s v => FamilyAt ε a b c X Y s v)
    (lat.trans rbt) hAC.continuousAt hBC.continuousAt (by rw [ha,hb];exact hf)
  have hpos : 0 < X 0 t := h₀.positive _ ⟨h.left,h.right⟩
  have h0 := (h₀.family 0 ⟨h.left.le,h.right.le⟩).slice.1.continuousAt.eventually
    (eventually_gt_nhds hpos)
  refine ⟨X,Y,A,B,?_,hAC.continuousAt,hBC.continuousAt,
    by rw [ha,hb];exact xc,by rw [ha,hb];exact yc,by rw [ha,hb];exact ode⟩
  filter_upwards [hAC.continuousAt.eventually (eventually_lt_nhds lat),
    hBC.continuousAt.eventually (eventually_gt_nhds rbt), hm, hp, hAz, hBz, h0,
    hL.no_earlier hA hAC.continuousAt hAu, hR.no_earlier hB hBC.continuousAt hBu]
    with v hl hr hsol hh h1 h2 hv hu hw
  exact ⟨hl,hr,fun j hj => (hsol j hj).ode.self_of_nhds,hh.1,hh.2,h1,h2,keep_positive (x := fun z => X z v) hl hr hv
    (fun z hz => (hsol z hz).ode.self_of_nhds.dx.continuousAt.continuousWithinAt) hu hw⟩

theorem canonical_extension (ht : t ∈ heights ε a b c) : ExtendsAt ε a b c t := by
  obtain ⟨X,Y,L,R,h⟩ := bundle ht
  exact h.extension

theorem canonical_chart (ε a b c : ℝ) :
    Chart ε a b c (heights ε a b c) (topEnd ε a b c) (botEnd ε a b c) :=
  chart_of_extension fun _ ht => canonical_extension ht

end
end Septic.Axis
end
