import JoinFlight
import Mathlib.Analysis.Real.Pi.Bounds

/-! Read the required comparison inequalities from the signed integer
records. The inward and outward flights use opposite choices of corner. -/
open Set
noncomputable section
namespace Rotor.Join
open Trap Cert Chains
deriving instance DecidableEq for Cert.Model

def upCode (m : Model) (i j : ℤ) (s : Summary) := decide (
  s.m = m ∧ 700000 < i ∧ s.src = i ∧
  7*S < 1000*s.stopRad.lo ∧ 100000000*s.stopRad.hi < j*S)
def downCode (i j : ℤ) (s : Summary) := decide (
  s.m = Model.lowerA ∧ i ≤ -50000000 ∧ s.src = i ∧
  S ≤ 2*s.stopRad.lo ∧ -(100000000*s.stopRad.lo) < j*S)
def fastCode (k : ℤ) (s : Summary) := decide (k*S < 628*s.axisVel.lo)
def slowCode (k : ℤ) (s : Summary) := decide (630*s.axisVel.hi < k*S)

variable {s : Summary} {m : Model} {P : ℝ → ℝ} {r : ℝ} {i j k : ℤ}

theorem Flight.up (h : Flight s P r) (hc : upCode m i j s)
    (hm : m ≠ Model.lowerA) :
    Up (nominal m) P (start s) r ∧ 100000000 * start s = -(i:ℝ) ∧
    100000000 * r < (j:ℝ) := by
  obtain ⟨he,hi,hsrc,h₁,h₂⟩ := of_decide_eq_true hc
  have es : s.m.sign = -1 := by rw [he]; cases m <;> first | rfl | contradiction
  have h0 : 0 ≤ s.src := by omega
  have hstart : 100000000 * start s = -(i:ℝ) := by
    unfold start E8
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,abs_of_nonneg h0,hsrc]
    norm_num
    ring
  have he' : nominal s.m = nominal m := by rw [he]
  have hd : delta s.m = -0.01 := by norm_num [delta,es]
  have hu : input s.m = 0.007 := by norm_num [input,es]
  have hg := h.graph
  rw [he',hd,hu] at hg
  have H : (s.stopRad.lo:ℝ) ≤ r*S ∧ r*S ≤ (s.stopRad.hi:ℝ) := h.radius
  have hs := Spos'
  refine ⟨⟨hg,?_,?_,h.stop⟩,hstart,?_⟩
  · have hh : 700000 < (i:ℝ) := by exact_mod_cast hi
    linarith
  · apply lt_of_mul_lt_mul_right _ hs.le
    have hh : 7*(S:ℝ) < 1000*s.stopRad.lo := by exact_mod_cast h₁
    linarith
  · apply lt_of_mul_lt_mul_right _ hs.le
    have hh : 100000000*(s.stopRad.hi:ℝ) < j*S := by exact_mod_cast h₂
    linarith

theorem Flight.down (h : Flight s P r) (hc : downCode i j s) :
    Down 10.954931640625 P (start s) r ∧ 100000000 * start s = (i:ℝ) ∧
    -(100000000 * r) < (j:ℝ) := by
  obtain ⟨he,hi,hsrc,h₁,h₂⟩ := of_decide_eq_true hc
  have h0 : s.src ≤ 0 := by omega
  have hstart : 100000000 * start s = (i:ℝ) := by
    unfold start E8
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,abs_of_nonpos h0,hsrc]
    norm_num
    ring
  have he' : nominal s.m = 10.954931640625 := by rw [he]; rfl
  have hd : delta s.m = 0.01 := by norm_num [delta,he,Model.sign]
  have hu : input s.m = -0.007 := by norm_num [input,he,Model.sign]
  have hg := h.graph
  rw [he',hd,hu] at hg
  have H : (s.stopRad.lo:ℝ) ≤ r*S ∧ r*S ≤ (s.stopRad.hi:ℝ) := h.radius
  have hs := Spos'
  refine ⟨⟨hg,?_,?_,h.initial,h.pos⟩,hstart,?_⟩
  · have hh : (i:ℝ) ≤ -50000000 := by exact_mod_cast hi
    linarith
  · apply le_of_mul_le_mul_right _ hs
    have hh : (S:ℝ) ≤ 2*s.stopRad.lo := by exact_mod_cast h₁
    linarith
  · apply lt_of_mul_lt_mul_right _ hs.le
    have hh : -(100000000*(s.stopRad.lo:ℝ)) < j*S := by exact_mod_cast h₂
    linarith

theorem Flight.fast (h : Flight s P r) (hc : fastCode k s) (hk : 0 < k) :
    (k:ℝ) / 100 < 2*Real.pi*P 0 := by
  have h₁ : (k:ℝ)*S < 628*s.axisVel.lo := by
    exact_mod_cast (show k*S < 628*s.axisVel.lo from of_decide_eq_true hc)
  have H : (s.axisVel.lo:ℝ) ≤ P 0 * S := h.axis.1
  have hp : (k:ℝ) < 628 * P 0 := by apply lt_of_mul_lt_mul_right _ Spos'.le; linarith
  have hp' : 0 < P 0 := by linarith [show 0 < (k:ℝ) by exact_mod_cast hk]
  linarith [mul_lt_mul_of_pos_right Real.pi_gt_d2 hp']

theorem Flight.slow (h : Flight s P r) (hc : slowCode k s) (hk : 0 < k) :
    2*Real.pi*P 0 < (k:ℝ) / 100 := by
  have h₁ : 630*(s.axisVel.hi:ℝ) < k*S := by
    exact_mod_cast (show 630*s.axisVel.hi < k*S from of_decide_eq_true hc)
  have H : P 0 * S ≤ (s.axisVel.hi:ℝ) := h.axis.2
  have hp : 630 * P 0 < (k:ℝ) := by apply lt_of_mul_lt_mul_right _ Spos'.le; linarith
  rcases le_or_gt 0 (P 0) with he|he
  · linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d2.le he]
  exact lt_trans (mul_neg_of_pos_of_neg (by positivity) he) (by positivity)

end Rotor.Join
end
