import EnclosureBox

/-! A kernel-checked integer Horner example at the actual scale and step.
The acceleration enclosure is the coarse analytical one from corner_range.
This is a degree-one position / degree-zero velocity calculation. -/
open Set
namespace Rotor.Enclosure.Witness
open Box

def S : ℤ := 2^160
def time := rational S 1 64
def start := rational S 11 5
def rest := hull (rational S (-232) 100) (rational S (-209) 100)
def X := Box.horner S (fun k => if k = 0 then start else unit 0) time 1 (quotient rest 2)
def V := Box.horner S (fun _ => unit 0) time 0 rest

set_option maxHeartbeats 1000000 in
theorem values :
    X = ⟨3214889700297101691682599729044682289653500598026,
         3214930733668266988029180154766303962638671601993⟩ ∧
    V = ⟨-52979434353245230784883575185965259462527554683,
         -47727162844087298422589082818391117360639047106⟩ := by decide

theorem rest_ok {a : ℝ} (hl : -2.32 < a) (hu : a < -2.09) : rest.Has S a := by
  have h₁ : rest.Has S (-2.32) := by
    have h := rational_ok S (-232) (d := 100) (by decide)
    rw [show ((-232:ℤ):ℝ) / ((100:ℤ):ℝ) = -2.32 by norm_num] at h
    exact hull_left h
  have h₂ : rest.Has S (-2.09) := by
    have h := rational_ok S (-209) (d := 100) (by decide)
    rw [show ((-209:ℤ):ℝ) / ((100:ℤ):ℝ) = -2.09 by norm_num] at h
    exact hull_right h
  have hs : (0:ℝ) < S := by norm_num [S]
  exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right hl.le hs.le),
    (mul_le_mul_of_nonneg_right hu.le hs.le).trans h₂.2⟩

theorem endpoint {x v : ℝ → ℝ} (sol : Arc x v corner (1/64))
    (hx : x 0 = 2.2) (hv : v 0 = 0) :
    X.Has S (x (1/64)) ∧ V.Has S (v (1/64)) := by
  have hs : 0 < S := by decide
  have ht : time.Has S (1/64) := by simpa [time] using rational_ok S 1 (d := 64) (by decide)
  have hi : start.Has S 2.2 := by
    have hh := rational_ok S 11 (d := 5) (by decide)
    rw [show ((11:ℤ):ℝ) / ((5:ℤ):ℝ) = 2.2 by norm_num] at hh
    exact hh
  have hz : (unit 0).Has S 0 := by simp [Has,raw,unit]
  have hh : (1/64:ℝ) ∈ Ioc 0 (1/64) := ⟨by norm_num,le_rfl⟩
  obtain ⟨l,u⟩ := corner_quadratic sol hx hv hh
  obtain ⟨_,_,l',u'⟩ := first_step sol hx hv _ hh
  let a := 8192 * (x (1/64) - 2.2)
  let b := 64 * v (1/64)
  have ha : rest.Has S a := rest_ok (by unfold a; linarith) (by unfold a; linarith)
  have hb : rest.Has S b := rest_ok (by unfold b; linarith) (by unfold b; linarith)
  have hr : (quotient rest 2).Has S (a/2) := by
    simpa using quotient_ok (d := 2) (by decide) ha
  constructor
  · have he : x (1/64) = 2.2 + 1/64*(0 + 1/64*(a/2)) := by unfold a; ring
    rw [he]
    exact add_ok hi (mul_ok hs ht (add_ok hz (mul_ok hs ht hr)))
  · have he : v (1/64) = 0 + 1/64*b := by unfold b; ring
    rw [he]
    exact add_ok hz (mul_ok hs ht hb)

end Rotor.Enclosure.Witness
