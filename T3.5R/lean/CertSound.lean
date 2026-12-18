import CertLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebraic decoding of the biased natural-number arithmetic in CertFast.
Every temporary bias is an integer multiple of the scale. Both intermediate
subtractions are therefore exact and no modular overflow can occur. -/
namespace Rotor.Cert.Fast

def decode (a : B) : I :=
  ⟨(a.lo : Int) - val a, (a.hi : Int) - val a⟩
def Good (a : B) := a.lo ≤ 2 * val a ∧ a.hi ≤ 2 * val a

variable {a b : B}

theorem scale : (den : Int) = S := by decide +kernel

theorem den_pos : 0 < den := by decide +kernel

theorem raw_good (n i : Nat) : Good (interval n i) := by
  have aux (j : Nat) : get n j ≤ 2 * den * bias := by
    change (n >>> (224*j)) % (2^224) ≤ _
    exact (Nat.mod_lt _ (by decide : 0 < 2^224)).le.trans (by decide +kernel)
  have h : 2 * den * bias = 2 * (den * bias) := Nat.mul_assoc _ _ _
  exact ⟨(aux _).trans_eq h,(aux _).trans_eq h⟩

theorem raw_eq (n i : Nat) : decode (interval n i) = pair n i := by
  simp only [decode,interval,val,pair,atInt,get]
  rfl

theorem plus_good (ha : Good a) (hb : Good b) : Good (plus a b) := by
  simp only [Good,plus,val,Nat.add_eq,Nat.mul_eq,Nat.mul_add] at *
  omega

theorem plus_eq (a b : B) : decode (plus a b) = add (decode a) (decode b) := by
  simp only [decode,plus,val,add,Nat.add_eq,Nat.mul_eq,Nat.mul_add]
  congr 1 <;> omega

theorem minus_good (ha : Good a) (b : B) : Good (minus a b) := by
  simp only [Good,minus,val,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.mul_add] at *
  omega

theorem minus_eq (a : B) (hb : Good b) : decode (minus a b) = sub (decode a) (decode b) := by
  simp only [Good,decode,minus,val,sub,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mul_add] at *
  congr 1 <;> omega

theorem prod_bound {A D x y : Nat} (hx : x ≤ 2*A) (hy : y ≤ 2*D) :
    A*y+D*x ≤ x*y+2*(A*D) ∧ prod A D x y ≤ 2*(A*D) := by
  have h := Nat.mul_le_mul hx hy
  have h₁ : A*y+D*x ≤ x*y+2*(A*D) := by
    nlinarith [Nat.mul_le_mul_left x hy,Nat.mul_le_mul_left y hx,
      Nat.mul_le_mul_left A hy,Nat.mul_le_mul_left D hx]
  refine ⟨h₁,?_⟩
  simp only [prod,Nat.sub_eq,Nat.mul_eq,Nat.add_eq]
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith [Nat.mul_le_mul_left x hy,Nat.mul_le_mul_left y hx]

theorem prod_eq {A D x y : Nat} (hx : x ≤ 2*A) (hy : y ≤ 2*D) :
    (prod A D x y : Int) = (x-(A:Int))*(y-(D:Int)) + A*D := by
  simp only [prod,Nat.sub_eq,Nat.mul_eq,Nat.add_eq,Int.natCast_sub (prod_bound hx hy).1]
  push_cast
  ring

theorem low_eq (x y : Nat) : low x y = min x y := by
  simp only [low,Nat.sub_eq]
  omega
theorem high_eq (x y : Nat) : high x y = max x y := by
  simp only [high,Nat.add_eq,Nat.sub_eq]
  omega

theorem rounded_bound {x k : Nat} (h : x ≤ 2 * ((den * k) * den)) :
    x / den ≤ 2 * (den*k) ∧ (x + (den-1)) / den ≤ 2 * (den*k) := by
  rw [Nat.div_le_iff_le_mul den_pos,Nat.div_le_iff_le_mul den_pos,Nat.mul_assoc 2]
  have := den_pos
  omega

theorem times_good (ha : Good a) (hb : Good b) : Good (times a b) := by
  let D := 2 * ((den * (a.k*b.k))*den)
  have he : 2 * (val a * val b) = D := by simp only [val,D,Nat.mul_eq]; ring
  have h₁ := ((prod_bound ha.1 hb.1).2.trans_eq he)
  have h₂ := ((prod_bound ha.1 hb.2).2.trans_eq he)
  have h₃ := ((prod_bound ha.2 hb.1).2.trans_eq he)
  have h₄ := ((prod_bound ha.2 hb.2).2.trans_eq he)
  simp only [Good,times,low_eq,high_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,val] at *
  exact ⟨(rounded_bound (min_le_of_left_le (min_le_of_left_le h₁))).1,
    (rounded_bound (max_le (max_le h₁ h₂) (max_le h₃ h₄))).2⟩

theorem rounded {x k : Nat} {w : Int} (h : (x : Int) = w + (↑(den*k) : Int) * ↑den) :
    (↑(x/den) : Int) - ↑(den*k) = w / S ∧
    (↑((x+(den-1))/den) : Int) - ↑(den*k) = -((-w) / S) := by
  have hz : 0 < (den:Int) := by exact_mod_cast den_pos
  have hk : 1 ≤ den := den_pos
  rw [← scale,Int.natCast_ediv,Int.natCast_ediv,Int.natCast_add,
    Int.natCast_sub hk,Int.natCast_one,h,Int.add_mul_ediv_right _ _ hz.ne',sub_eq_iff_eq_add]
  refine ⟨rfl,?_⟩
  rw [show w + (↑(den*k) : Int) * ↑den + (↑den-1) = w + (↑den-1) + ↑(den*k) * ↑den by ring,
    Int.add_mul_ediv_right _ _ hz.ne',add_sub_cancel_right]
  apply (Int.ediv_eq_iff_of_pos hz).mpr
  have hm := (Int.ediv_eq_iff_of_pos hz).mp (rfl : -w / (den : Int) = _)
  constructor <;> linarith

theorem times_eq (ha : Good a) (hb : Good b) :
    decode (times a b) = mul (decode a) (decode b) := by
  have he : (↑(val a) : Int) * ↑(val b) = ↑(den*(a.k*b.k)) * (den : Int) := by
    simp only [val,Nat.mul_eq]
    push_cast
    ring
  have mn (x y z : Int) : min (x + z) (y + z) = min x y + z := by omega
  have mx (x y z : Int) : max (x + z) (y + z) = max x y + z := by omega
  simp only [decode,times,mul,div,low_eq,high_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  congr 1
  · apply (rounded ?_).1
    rw [Nat.cast_min,Nat.cast_min,Nat.cast_min,
      prod_eq ha.1 hb.1,prod_eq ha.1 hb.2,prod_eq ha.2 hb.1,prod_eq ha.2 hb.2,
      he,mn,mn,mn]
  · apply (rounded ?_).2
    rw [Nat.cast_max,Nat.cast_max,Nat.cast_max,
      prod_eq ha.1 hb.1,prod_eq ha.1 hb.2,prod_eq ha.2 hb.1,prod_eq ha.2 hb.2,
      he,mx,mx,mx]

end Rotor.Cert.Fast
