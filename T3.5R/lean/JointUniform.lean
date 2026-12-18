import JointDet
import WLeadDecreasing
import WLeadTest

/-! Compactness in the entire averaged shape interval, including
the quintic and zero-intercept endpoints. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Joint

def leadDet (p : ℝ) := (2050*p-3000)/1310720

structure Window (y : Arg) (B : Arg → ℝ) : Prop where
  analytic : AnalyticAt ℝ B y
  star : ∀ᶠ q in 𝓝 y, ∃ z, WLead.Stationary q.2.1 q.1 q.2.2.1 q.2.2.2 (B q) z
  test : 0 < B y ∨ ∃ b ∈ Ioc 0 y.2.2.2, ∃ z, WLead.Stationary y.2.1 y.1 y.2.2.1 b 0 z
  entries : 0 < second B y 1 0 ∧ 0 < cross B y ∧ 0 < second B y 0 1
  saddle : det B y < 0
  decrease : strength B y < 0

def sample (w : (ℝ × ℝ) × ℝ) := curve (w.1.2,w.2)
def Valid (v : ℝ × ℝ) (p : ℝ) :=
  0 < v.2 → ∃ (B : Arg → ℝ) (r : ℝ), Window (curve (v.2,p)) B ∧
    |v.1*r| < 1 ∧ det B (curve (v.2,p)) = v.2^2*(leadDet p + v.2^2*r)

theorem near_valid {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ∀ᶠ w in 𝓝 ((((0,0),p)) : (ℝ × ℝ) × ℝ), Valid w.1 w.2 := by
  obtain ⟨B,Z,A,R,g⟩ := exists_germ (x := origin p) (b := Drift.Compact.c p)
    one_pos (Drift.Compact.centerC p).double
  let x : (ℝ × ℝ) × ℝ := ((0,0),p)
  have ht : Tendsto (fun w : (ℝ × ℝ) × ℝ => (w.1.2,w.2)) (𝓝 x) (𝓝 (0,p)) :=
    (continuousAt_fst.snd.prodMk continuousAt_snd).tendsto
  have hy : Tendsto sample (𝓝 x) (𝓝 (0,origin p)) :=
    (curve_cont.continuousAt (x := (0,p))).tendsto.comp ht
  have hr : ContinuousAt (fun w => |w.1.1 * rest A R (sample w)|) x :=
    (continuousAt_fst.fst.mul (g.rest_cont.comp (f := sample) (x := x) hy)).abs
  have hl : |x.1.1 * rest A R (sample x)| < 1 := by simp [x]
  filter_upwards [hr.eventually (eventually_lt_nhds hl),ht.eventually g.determinant,
    hy.eventually g.smooth.eventually_analyticAt,hy.eventually (g.stationary one_pos).eventually_nhds,
    hy.eventually (g.test hp),hy.eventually g.entries,ht.eventually (g.det_neg hp.2),
    hy.eventually (g.decreasing hp)] with w hw hdet ha hs he hc hd hn
  intro hpos
  refine ⟨B,rest A R (sample w),⟨ha,?_,he _ _ _ _ rfl,hc,hd hpos,hn hpos⟩,hw,hdet⟩
  exact hs.mono fun q hq => ⟨Z q,hq⟩

theorem uniform_window :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ p ∈ Icc (0:ℝ) 1, ∀ η ∈ Ioo (0:ℝ) δ,
      ∃ B : Arg → ℝ, Window (curve (η,p)) B ∧
        |det B (curve (η,p)) - η^2*leadDet p| ≤ K*η^4 := by
  have hc : ∀ᶠ v in 𝓝 ((0,0) : ℝ × ℝ), ∀ p ∈ Icc (0:ℝ) 1, Valid v p :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun _ hp => near_valid hp)
  obtain ⟨δ,hδ,hq⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨δ,(δ/2)⁻¹,hδ,by positivity,?_⟩
  intro p hp η hη
  have he : dist ((δ/2,η) : ℝ × ℝ) (0,0) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
      abs_of_pos (half_pos hδ),abs_of_pos hη.1]
    exact max_lt (half_lt_self hδ) hη.2
  obtain ⟨B,r,hB,hr,hd⟩ := hq he p hp hη.1
  have h₀ : δ/2 * |r| < 1 := by
    simpa only [abs_mul,abs_of_pos (half_pos hδ)] using hr
  have hk : |r| ≤ (δ/2)⁻¹ := by
    rw [← one_div,le_div_iff₀ (half_pos hδ),mul_comm]
    exact h₀.le
  refine ⟨B,hB,?_⟩
  change det B (curve (η,p)) = η^2*(leadDet p + η^2*r) at hd
  rw [hd,show η^2*(leadDet p + η^2*r) - η^2*leadDet p = r*η^4 by ring,
    abs_mul,abs_pow,abs_of_pos hη.1]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

end Rotor.Joint
end
