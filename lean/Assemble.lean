module

public import T2
public import HalfMap

@[expose] public section
/-!
# From endpoint estimates to the full displacement

All derivatives here are with respect to the peak or the section coordinate.
The domain for the full displacement requires both successive half-trips to
be defined. No monotonicity of an arbitrary extension is used.
-/
open Set Filter
open scoped Topology
namespace Septic.Section
noncomputable section

def gap (A B : ℝ → ℝ) (t : ℝ) : ℝ := (A t ^ 2 - B t ^ 2) / 2

def velocity (A : ℝ → ℝ) (t : ℝ) : ℝ := A t * deriv A t

def domain (A R : ℝ → ℝ) (I : Set ℝ) := {s | s ∈ A '' I ∧ R s ∈ A '' I}

variable {I : Set ℝ} {A B R : ℝ → ℝ} {t : ℝ}

structure Ends (I : Set ℝ) (A : ℝ → ℝ) : Prop where
  reg : ∀ t ∈ I, ReturnMap.Regular A t
  pos : ∀ t ∈ I, 0 < A t
  inc : ∀ t ∈ I, 0 < deriv A t

theorem Ends.strict (ha : Ends I A) (hi : I.OrdConnected) : StrictMonoOn A I := by
  refine strictMonoOn_of_deriv_pos hi.convex ?_ ?_
  · exact fun t ht => (ha.reg t ht).first.self_of_nhds.continuousAt.continuousWithinAt
  · exact fun t ht => ha.inc t (interior_subset ht)

theorem Ends.vel (ha : Ends I A) (ht : t ∈ I) : Flow.Regular (velocity A) t := by
  have a := ha.reg t ht
  have hd := a.first.self_of_nhds
  have hdd := a.second.self_of_nhds
  refine ⟨mul_pos (ha.pos t ht) (ha.inc t ht), ?_, ?_⟩
  · filter_upwards [a.first, a.second] with x hx hxx
    exact hx.mul hxx
  · have he : deriv (velocity A) =ᶠ[𝓝 t]
        fun x => deriv A x * deriv A x + A x * deriv (deriv A) x := by
      filter_upwards [a.first, a.second] with x hx hxx
      exact (hx.hasDerivAt.fun_mul hxx.hasDerivAt).deriv
    exact ((hdd.mul hdd).add (hd.mul a.third)).congr_of_eventuallyEq he

theorem gap_deriv (ha : Ends I A) (hb : Ends I B) (ht : t ∈ I) :
    HasDerivAt (gap A B) (velocity A t - velocity B t) t := by
  have f := (ha.reg t ht).first.self_of_nhds.hasDerivAt
  have g := (hb.reg t ht).first.self_of_nhds.hasDerivAt
  unfold gap velocity
  simp only [sq]
  convert! ((f.fun_mul f).fun_sub (g.fun_mul g)).div_const 2 using 1
  ring

theorem strict_return (hi : I.OrdConnected) (ha : Ends I A) (hb : Ends I B)
    (hr : ∀ t ∈ I, R (A t) = B t) : StrictMonoOn R (A '' I) :=
  ReturnMap.half_strictMonoOn hi ha.inc hb.inc hr

theorem pull_back {a b c f : ℝ}
    (hi : I.OrdConnected) (ho : IsOpen I) (ha : Ends I A) (hb : Ends I B)
    (hr : ∀ t ∈ I, R (A t) = B t)
    (h : Count.Four (ReturnMap.displacement R) (domain A R I) a b c f) :
    ∃ x y z w, Count.Four (gap A B) I x y z w := by
  have mono := ha.strict hi
  have order (x : ℝ) (hx : x ∈ I) (hx' : R (A x) ∈ A '' I)
      (hz : ReturnMap.displacement R (A x) = 0) :
      ReturnMap.SameOrder (ReturnMap.displacement R) (A x) (gap A B) x := by
    rw [hr x hx] at hx'
    exact ReturnMap.return_order_on ho hi ha.reg hb.reg ha.inc hb.inc hr
      hx (ha.pos x hx) hx' hz EventuallyEq.rfl
  obtain ⟨x, hx, rfl⟩ := h.abc.ab.lo.1
  obtain ⟨y, hy, rfl⟩ := h.abc.bc.lo.1
  obtain ⟨z, hz, rfl⟩ := h.bcd.bc.lo.1
  obtain ⟨w, hw, rfl⟩ := h.bcd.bc.hi.1
  have ox := order x hx h.abc.ab.lo.2 h.abc.ab.za
  have oy := order y hy h.abc.bc.lo.2 h.abc.bc.za
  have oz := order z hz h.bcd.bc.lo.2 h.bcd.bc.za
  have ow := order w hw h.bcd.bc.hi.2 h.bcd.bc.zb
  have xy : Count.Two (gap A B) I x y :=
    ⟨hx, hy, (mono.le_iff_le hx hy).mp h.abc.ab.le, ox.zero.mp h.abc.ab.za,
      oy.zero.mp h.abc.bc.za, fun e => (ox.one h.abc.ab.za).mp (h.abc.ab.twice (congrArg A e))⟩
  have yz : Count.Two (gap A B) I y z :=
    ⟨hy, hz, (mono.le_iff_le hy hz).mp h.abc.bc.le, oy.zero.mp h.abc.bc.za,
      oz.zero.mp h.bcd.bc.za, fun e => (oy.one h.abc.bc.za).mp (h.abc.bc.twice (congrArg A e))⟩
  have zw : Count.Two (gap A B) I z w :=
    ⟨hz, hw, (mono.le_iff_le hz hw).mp h.bcd.bc.le, oz.zero.mp h.bcd.bc.za,
      ow.zero.mp h.bcd.bc.zb, fun e => (oz.one h.bcd.bc.za).mp (h.bcd.bc.twice (congrArg A e))⟩
  refine ⟨x, y, z, w, ⟨xy, yz, ?_⟩, ⟨yz, zw, ?_⟩, ?_⟩
  · intro e
    have e' := xy.le.antisymm (yz.le.trans e.ge)
    exact (ox.two h.abc.ab.za (h.abc.ab.twice (congrArg A e'))).mp
      (h.abc.thrice (congrArg A e))
  · intro e
    have e' := yz.le.antisymm (zw.le.trans e.ge)
    exact (oy.two h.abc.bc.za (h.abc.bc.twice (congrArg A e'))).mp
      (h.bcd.thrice (congrArg A e))
  · intro e
    have exz := (xy.le.trans yz.le).antisymm (zw.le.trans e.ge)
    have exy := xy.le.antisymm (yz.le.trans exz.ge)
    exact (ox.three h.abc.ab.za (h.abc.ab.twice (congrArg A exy))
      (h.abc.thrice (congrArg A exz))).mp (h.four (congrArg A e))

/-- The analytic hypotheses imply the bound on the *full* displacement,
including all partitions of four into multiplicities. -/
theorem full_bound {d m a b c f : ℝ}
    (hi : I.OrdConnected) (ho : IsOpen I) (ha : Ends I A) (hb : Ends I B)
    (hr : ∀ t ∈ I, R (A t) = B t)
    (cutoff : ∀ t ∈ I, Flow.ratioLog (velocity A) (velocity B) t = 0 → d < t)
    (early : ∀ t ∈ I, d < t → t ≤ m → deriv (Flow.ratioLog (velocity A) (velocity B)) t < 0)
    (arc : ∀ t ∈ I, m < t → ArcData d m t (Flow.Z (velocity A) (velocity B) t)
      (deriv (Flow.ratioLog (velocity A) (velocity B)) t))
    (roots : Count.Four (ReturnMap.displacement R) (domain A R I) a b c f) : False := by
  obtain ⟨x, y, z, w, h⟩ := pull_back hi ho ha hb hr roots
  exact bound_from_arc_data hi ho (fun _ ht => (gap_deriv ha hb ht).continuousAt.continuousWithinAt)
    (fun _ ht => ha.vel ht) (fun _ ht => hb.vel ht) (fun _ ht => (gap_deriv ha hb ht).deriv)
    cutoff early arc h

end
end Septic.Section
end
