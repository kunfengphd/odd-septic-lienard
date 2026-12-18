import WLeadEven
import WLeadDrift
import WLeadDriftFive

/-! The three fixed-peak normalizations. The implicit branches have
even parameter and peak coordinates in signed damping. -/
open Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Rotor.Drift
open WLead
open VarFlow

theorem mirrored {P : WLead.Law} {G : ℝ → ℝ → ℝ} {v z : ℝ}
    (h : Center P G v z) (hp : Mirror P) :
    ∃ B Z : ℝ → ℝ, Track P v z B Z ∧
      ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η := by
  obtain ⟨B,Z,hb⟩ := h.branch
  exact ⟨B,Z,hb,h.track_even hp hb⟩

theorem partial_c (w a b c : ℝ) :
    deriv (fun u => normalized (0,w,a,b,u,1)) c = 1 := by
  have he : (fun u => normalized (0,w,a,b,u,1)) = fun u => cubic w a b u 1 :=
    funext fun _ => normal_zero _ _ _ _ zero_lt_one
  rw [he,vary_c]

theorem partial_b (w a b c : ℝ) :
    deriv (fun u => normalized (0,w,a,u,c,1)) b = 3/4 := by
  have he : (fun u => normalized (0,w,a,u,c,1)) = fun u => cubic w a u c 1 :=
    funext fun _ => normal_zero _ _ _ _ zero_lt_one
  rw [he]
  have hu := (((((hasDerivAt_id' b).const_mul (3/4)).mul_const 1).const_add c).add_const
    (5/8*a*(1:ℝ)^2)).add_const (35/64*w*(1:ℝ)^3)
  simpa only [cubic,mul_one] using hu.deriv

namespace Seventh

def lawC (t : ℝ) : WLead.Law := fun p => (p.1,1,a t,b t,p.2)
def lawB : WLead.Law := fun p => (p.1,1,a 0,p.2,0)
def polyC (t v : ℝ) := cubic 1 (a t) (b t) v
def polyB (v : ℝ) := cubic 1 (a 0) v 0

theorem averaged (t z : ℝ) : polyC t (c t) z = 35/64*(z-1)^2*(z-t) := by
  unfold polyC a b c cubic
  ring

theorem centerC (t : ℝ) (ht : t ≤ 0) : Center (lawC t) (polyC t) (c t) 1 := by
  refine ⟨by unfold lawC;fun_prop,fun _ => rfl,fun _ _ => rfl,zero_lt_one,?_⟩
  constructor
  · rw [averaged]; ring
  · rw [polyC,cubic_d]
    unfold a b
    ring
  · rw [polyC,cubic_dd]
    unfold a
    exact ne_of_gt (by linarith)
  · exact (vary_c _ _ _ _ _).trans_ne one_ne_zero

theorem centerB : Center lawB polyB (b 0) 1 := by
  refine ⟨by unfold lawB;fun_prop,fun _ => rfl,fun _ _ => rfl,zero_lt_one,?_⟩
  constructor
  · norm_num [polyB,cubic,a,b]
  · rw [polyB,cubic_d]
    norm_num [a,b]
  · rw [polyB,cubic_dd]
    norm_num [a]
  · have he : (fun u => normalized (0,1,a 0,u,0,1)) = fun u => polyB u 1 :=
      funext fun _ => normal_zero _ _ _ _ zero_lt_one
    have hm := partial_b 1 (a 0) (b 0) 0
    rw [he] at hm
    exact hm.trans_ne (by norm_num)

theorem branchC (t : ℝ) (ht : t ≤ 0) :
    ∃ B Z : ℝ → ℝ, Track (lawC t) (c t) 1 B Z ∧
      ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η :=
  mirrored (centerC t ht) (fun _ _ => ⟨rfl,rfl⟩)

theorem branchB :
    ∃ B Z : ℝ → ℝ, Track lawB (b 0) 1 B Z ∧
      ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η :=
  mirrored centerB (fun _ _ => ⟨rfl,rfl⟩)

theorem slopeC (t : ℝ) : deriv (fun v => surface (lawC t) ((0,v),1)) (c t) = 1 :=
  partial_c 1 (a t) (b t) (c t)
theorem slopeB : deriv (fun v => surface lawB ((0,v),1)) (b 0) = 3/4 :=
  partial_b 1 (a 0) (b 0) 0

theorem correctionB : C 0 / (3/4) = -(164/3)*(343/301989888) := by norm_num [C]

end Seventh

namespace Fifth

def lawC : WLead.Law := fun p => (p.1,0,1,-5/3,p.2)
def polyC (v : ℝ) := cubic 0 1 (-5/3) v

theorem centerC : Center lawC polyC (5/8) 1 := by
  refine ⟨by unfold lawC;fun_prop,fun _ => rfl,fun _ _ => rfl,zero_lt_one,?_⟩
  constructor
  · norm_num [polyC,cubic]
  · rw [polyC,cubic_d]
    norm_num
  · rw [polyC,cubic_dd]
    norm_num
  · exact (vary_c _ _ _ _ _).trans_ne one_ne_zero

theorem branchC :
    ∃ B Z : ℝ → ℝ, Track lawC (5/8) 1 B Z ∧
      ∀ᶠ η in 𝓝 (0:ℝ), B (-η) = B η ∧ Z (-η) = Z η :=
  mirrored centerC (fun _ _ => ⟨rfl,rfl⟩)
theorem slopeC : deriv (fun v => surface lawC ((0,v),1)) (5/8) = 1 :=
  partial_c 0 1 (-5/3) (5/8)

theorem correction : let X : ℝ := (-5/3)^2/1
    (5/8)/X = 9/40 ∧ C/X^3 = -81/2048000 := by norm_num [C]
end Fifth

end Rotor.Drift
end
