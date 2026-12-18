import WLeadCompact

/-! The null direction in coefficient space. For u<1 the translated
polynomial is (1-u) times the compact polynomial at p/(1-u). The
identity is regular even when p vanishes. -/
open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Drift
open WLead

def dilate (k : ℝ) (f : ℝ → ℝ) := fun x => k * f x

theorem Law.dilate {F P Q S p q s : ℝ → ℝ} {D : ℝ} (h : Law F D P Q S p q s) (k : ℝ) :
    Law (dilate k F) (k^3 * D) (dilate k P) (dilate (k^2) Q) (dilate (k^3) S)
      (dilate k p) (dilate (k^2) q) (dilate (k^3) s) := by
  refine ⟨continuous_const.mul h.contF,continuous_const.mul h.contP,
    continuous_const.mul h.contQ,continuous_const.mul h.contS,
    fun x => (h.dp x).const_mul _,fun x => (h.dq x).const_mul _,
    fun x => (h.ds x).const_mul _,?_,?_,?_,?_,?_,?_⟩
  · intro x
    unfold Drift.dilate
    linear_combination k * h.first x
  · intro x
    unfold Drift.dilate
    rw [h.second]
    ring
  · intro x
    unfold Drift.dilate
    linear_combination k^3 * h.third x
  · unfold Drift.dilate
    linear_combination k^2 * h.peak
  · simp [Drift.dilate,h.axisP]
  · simp [Drift.dilate,h.axisS]

namespace Tilt

def a (p u : ℝ) := Compact.a p - 7/8*u
def b (p u : ℝ) := Compact.b p + 35/24*u
def c (p u : ℝ) := Compact.c p - 35/64*u
def F (p u x : ℝ) := p*x^7 + a p u*x^5 + b p u*x^3 + c p u*x
def C (p u : ℝ) := (343/301989888) *
  (500*(p-1+u)^3 - 475*p*(p-1+u)^2 + 205*p^2*(p-1+u)-41*p^3)

theorem law (p u : ℝ) (h : u < 1) :
    ∃ P Q S p' q s, Law (F p u) (C p u) P Q S p' q s := by
  have hk := (sub_pos.mpr h).ne'
  have hf : F p u = dilate (1-u) (Compact.F (p/(1-u))) := by
    funext x
    unfold F dilate Compact.F a b c Compact.a Compact.b Compact.c
    field_simp
    ring
  have hc : C p u = (1-u)^3 * Compact.C (p/(1-u)) := by
    unfold C Compact.C
    field_simp
    ring
  rw [hf,hc]
  exact ⟨_,_,_,_,_,_,(Compact.direct (p/(1-u))).dilate (1-u)⟩

def lawC (p u : ℝ) : WLead.Law := fun q => (q.1,p,a p u,b p u,q.2)
def polyC (p u v : ℝ) := cubic p (a p u) (b p u) v

theorem averaged (p u z : ℝ) : polyC p u (c p u) z = 35/64*(z-1)^2*(p*z+1-p-u) := by
  unfold polyC cubic a b c Compact.a Compact.b Compact.c
  ring

theorem curvature (p u : ℝ) :
    deriv (deriv (polyC p u (c p u))) 1 = 35/32*(1-u) := by
  rw [polyC,cubic_dd]
  unfold a Compact.a
  ring

theorem centerC (p u : ℝ) (h : u < 1) : Center (lawC p u) (polyC p u) (c p u) 1 := by
  refine ⟨by unfold lawC;fun_prop,fun _ => rfl,fun _ _ => rfl,zero_lt_one,?_⟩
  constructor
  · rw [averaged]; ring
  · rw [polyC,cubic_d]
    unfold a b Compact.a Compact.b
    ring
  · rw [curvature]
    exact (mul_pos (by norm_num : (0:ℝ) < 35/32) (sub_pos.mpr h)).ne'
  · exact (vary_c _ _ _ _ _).trans_ne one_ne_zero

theorem branchC (p u : ℝ) (h : u < 1) :
    ∃ B Z : ℝ → ℝ, Track (lawC p u) (c p u) 1 B Z ∧
      ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η :=
  mirrored (centerC p u h) (fun _ _ => ⟨rfl,rfl⟩)

theorem slopeC (p u : ℝ) : deriv (fun v => surface (lawC p u) ((0,v),1)) (c p u) = 1 :=
  partial_c p (a p u) (b p u) (c p u)

theorem C_zero (p : ℝ) : C p 0 = Compact.C p := by
  unfold C Compact.C
  ring

theorem C_deriv (p : ℝ) : deriv (C p) = fun u => (343/301989888) *
    (1500*(p-1+u)^2 - 950*p*(p-1+u) + 205*p^2) := by
  funext u
  have h := (hasDerivAt_id' u).const_add (p-1)
  have d := (((((h.pow 3).const_mul 500).sub ((h.pow 2).const_mul (475*p))).add
    (h.const_mul (205*p^2))).sub_const (41*p^3)).const_mul (343/301989888)
  convert! d.deriv using 1
  norm_num
  ring

theorem C_second (p : ℝ) :
    deriv (deriv (C p)) 0 = (343/301989888) * (2050*p-3000) := by
  rw [C_deriv]
  have h := (hasDerivAt_id' (0:ℝ)).const_add (p-1)
  have d := ((((h.pow 2).const_mul 1500).sub (h.const_mul (950*p))).add_const
    (205*p^2)).const_mul (343/301989888)
  convert! d.deriv using 1
  norm_num
  ring

end Tilt
end Rotor.Drift
end
