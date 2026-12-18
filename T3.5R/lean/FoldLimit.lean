import Maxwell
import StrongC2
import GaussSwitch
import ZeroCount

/-! From two local families of endpoint variations, to the three Hessian
entries and the sign of their limiting determinant. The ODE estimates
needed as inputs are expressed by Direction. The Hessian entries are
defined using genuine derivatives, not unknown functions in a sign test. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Septic.FoldLimit
open StrongC2 Maxwell Fold.Gauss
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Reading the height coordinate from a genuine curve and its velocity. -/
theorem projected_second (D : FoldCurve W) (φ : W →L[ℝ] ℝ)
    (hc : φ D.cDir = 1) (ht : φ D.tDir = 0)
    (g : ℝ → ℝ) (he : (φ ∘ D.path) =ᶠ[𝓝 (0:ℝ)] g) :
    deriv (deriv g) 0 = D.accC := by
  have hv : HasDerivAt (φ ∘ D.speed) D.accC 0 := by
    have h := φ.hasFDerivAt.comp_hasDerivAt 0 D.hv
    simpa [hc, ht] using h
  have hv' : (φ ∘ D.speed) =ᶠ[𝓝 (0:ℝ)] deriv g := by
    apply EventuallyEq.trans _ he.deriv
    filter_upwards [D.hp] with t h
    exact (φ.hasFDerivAt.comp_hasDerivAt t h).deriv.symm
  exact hv'.deriv_eq.symm.trans hv.deriv

def tangent (u v x y : ℝ) := x*rowA u v+y*rowB u v

/-- Local analysis needed at the two turns for one direction.
Only the value of the projected path, not its second derivative, is
identified with the normalized critical-height graph. -/
structure Direction (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : ℝ → ℝ → ℝ → ℝ) (u v l r x y : ℝ) where
  left : Endpoint V (atTop : Filter ℝ) (l/u^2) (tangent u v x y / u)
  right : Endpoint V (atTop : Filter ℝ) (-r/v^2) (-tangent v u x y / v)
  d : ℝ → FoldCurve W
  proj : W →L[ℝ] ℝ
  along : ∀ᶠ i in atTop, proj (d i).cDir = 1 ∧ proj (d i).tDir = 0 ∧
    (proj ∘ (d i).path) =ᶠ[𝓝 (0:ℝ)] (fun t => G i (1+t*x) (-1+t*y))
  s : SchurData atTop (fun i => (d i).B (d i).w (d i).tDir)
    (fun i => (d i).B (d i).tDir (d i).tDir)
  offset : Tendsto (fun i => (d i).G ((d i).path 0) (d i).cDir) atTop (𝓝 (u+v))
  carry : AxisError atTop s.growth (fun i =>
    (d i).B (d i).w (d i).w -
     ((left.jet i).B (left.perturb i) (left.perturb i) -
      (right.jet i).B (right.perturb i) (right.perturb i)))

variable {G : ℝ → ℝ → ℝ → ℝ} {u v l r x y p c : ℝ}

theorem dir_limit (hu : 0 < u) (hv : 0 < v) (D : Direction V W G u v l r x y) :
    Tendsto (fun i => second (G i) x y) atTop
      (𝓝 ((tangent u v x y ^ 2/l + tangent v u x y ^ 2/r)/(u+v))) := by
  have h := fold_direction_limit D.left D.right D.d D.s (add_pos hu hv) D.offset D.carry
  have hl : l ≠ 0 := by
    intro he
    have ha := D.left.curvature
    rw [he,zero_div] at ha
    exact (lt_irrefl _ ha)
  have hr : r ≠ 0 := by
    intro he
    have ha := D.right.curvature
    rw [he,neg_zero,zero_div] at ha
    exact (lt_irrefl _ ha)
  have eq : ((tangent u v x y / u)^2 / (l/u^2) -
      (-tangent v u x y / v)^2 / (-r/v^2))/(u+v) =
      (tangent u v x y ^ 2/l + tangent v u x y ^ 2/r)/(u+v) := by
    field_simp
    ring
  rw [eq] at h
  apply h.congr'
  filter_upwards [D.along] with i hi
  exact (projected_second (D.d i) D.proj hi.1 hi.2.1 _ hi.2.2).symm

theorem det_limit (hu : 0 < u) (hv : 0 < v)
    (a : Direction V W G u v l r 1 0) (b : Direction V W G u v l r 0 1)
    (d : Direction V W G u v l r 1 1) :
    Tendsto (fun i => detH (G i)) atTop (𝓝 (determinant u v l r)) := by
  have ha := dir_limit hu hv a
  have hb := dir_limit hu hv b
  have hd := dir_limit hu hv d
  have hm := ((hd.sub ha).sub hb).div_const 2
  have mixed_eq :
      ((tangent u v 1 1 ^ 2/l + tangent v u 1 1 ^ 2/r)/(u+v) -
       (tangent u v 1 0 ^ 2/l + tangent v u 1 0 ^ 2/r)/(u+v) -
       (tangent u v 0 1 ^ 2/l + tangent v u 0 1 ^ 2/r)/(u+v))/2 =
      hessEntry u v l r (rowA u v) (rowB u v) (rowA v u) (rowB v u) := by
    unfold tangent hessEntry
    ring
  rw [mixed_eq] at hm
  have h := (ha.mul hb).sub (hm.pow 2)
  simpa only [determinant, detH, mixed, tangent, one_mul, zero_mul,
    add_zero, zero_add, hessEntry, sq] using h

theorem determinant_tail (hp : 0 < p) (h : Balance p 1 (-1) c u v)
    (a : Direction V W G u v (L p 1 (-1) u) (L p 1 (-1) v) 1 0)
    (b : Direction V W G u v (L p 1 (-1) u) (L p 1 (-1) v) 0 1)
    (d : Direction V W G u v (L p 1 (-1) u) (L p 1 (-1) v) 1 1) :
    Tendsto (fun i => detH (G i)) atTop (𝓝 (closedForm p 1 u v)) ∧
    closedForm p 1 u v < 0 := by
  rw [← det_formula h one_pos hp.le]
  exact ⟨det_limit h.hu (h.hu.trans h.huv) a b d, negative h one_pos hp⟩

end Septic.FoldLimit
end
