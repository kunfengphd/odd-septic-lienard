import CertJets
import CertDecode
import TaylorTable
namespace Rotor.Cert.Fast

private theorem ndiv (a b : Nat) : Nat.div a b = a / b := rfl

theorem divide_good {a : B} (ha : Good a) (i : Nat) : Good (divide a i) := by
  simp only [Good,divide,ndiv,val,Nat.add_eq,Nat.mul_eq,
    Nat.div_le_iff_le_mul (Nat.succ_pos i)] at *
  obtain ⟨h₁,h₂⟩ := ha
  simp only [Nat.mul_succ,Nat.add_succ,Nat.succ_sub_one]
  constructor <;> nlinarith [Nat.zero_le (i*(den*a.k))]

theorem divide_eq (a : B) (i : Nat) :
    decode (divide a i) = div (decode a) ((i:Int)+1) := by
  have e : val (divide a i) = val a := rfl
  simp only [decode,e,div]
  simp only [divide,ndiv,Nat.add_eq,Nat.mul_eq,
    Int.natCast_ediv,Int.natCast_add,Int.natCast_mul,Int.natCast_succ]
  have h : (0:Int) < i + 1 := by omega
  have he (x : Nat) : (x:Int) + i * val a = ((x:Int)-val a)+val a*(i+1) := by ring
  congr 1
  · rw [he,Int.add_mul_ediv_right _ _ h.ne',add_sub_cancel_right]
  · rw [he,show ((a.hi:Int)-val a)+val a*(i+1)+(i:Int) =
     ((a.hi:Int)-val a+i)+val a*(i+1) by ring,
      Int.add_mul_ediv_right _ _ h.ne',add_sub_cancel_right]
    apply (Int.ediv_eq_iff_of_pos h).mpr
    have hm := (Int.ediv_eq_iff_of_pos h).mp (rfl : -((a.hi:Int)-val a) / ((i:Int)+1) = _)
    constructor <;> linarith

def OK (p : Nat → B) := ∀ i, Good (p i)
def Jet.OK (t : Jet) := Fast.OK t.p ∧ Fast.OK t.q ∧ Fast.OK t.z ∧
  Fast.OK t.g ∧ Fast.OK t.j ∧ Fast.OK t.r
def vals (p : Nat → B) : Nat → I := fun i => decode (p i)
def Jet.unpack (t : Jet) : Taylor.Table :=
  ⟨vals t.p,vals t.q,vals t.z,vals t.g,vals t.j,vals t.r⟩

theorem cc_ok {a : I} (ha : Encodes (enc a) a) (i : Nat) :
    Encodes (cc a i) (Taylor.cc a i) := by
  simp only [cc,Nat.beq_eq,Taylor.cc]
  split
  · exact ha
  · exact enc_ok zero (by decide +kernel)

theorem sum_ok (p : Nat → B) (q : Nat → I) (h : ∀ j, Encodes (p j) (q j)) (i : Nat) :
    Encodes (sum p i) (Taylor.sum q i) := by
  induction i with
  | zero => exact enc_ok zero (by decide +kernel)
  | succ i ih => exact ih.plus (h i)

theorem cv_ok {p q : Nat → B} (hp : OK p) (hq : OK q) (i : Nat) :
    Encodes (cv p q i) (Taylor.cv (vals p) (vals q) i) := by
  apply sum_ok
  intro j
  exact (Encodes.mk (hp j) rfl).times (Encodes.mk (hq (i-j)) rfl)

theorem push_ok {p : Nat → B} {b : B} (hp : OK p) (n : Nat) (hb : Good b) :
    OK (push p n b) := by
  intro i
  unfold push
  split
  · exact hb
  · exact hp i

theorem advance_ok {t : Jet} (ht : t.OK) (m : Model) (i : Nat) :
    (advance m t i).OK := by
  obtain ⟨hp,hq,hz,hg,hj,hr⟩ := ht
  have lc := (cc_ok (enc_ok m.c (by cases m <;> decide +kernel)) i).good
  have lb := (cc_ok (enc_ok m.b (by cases m <;> decide +kernel)) i).good
  have la := (cc_ok (enc_ok m.a (by cases m <;> decide +kernel)) i).good
  have lu := (cc_ok (enc_ok m.u (by cases m <;> decide +kernel)) i).good
  have le := (enc_ok (box 15 1000) (by decide +kernel)).good
  have hz' := push_ok hz i (cv_ok hp hp i).good
  have hg' : OK (advance m t i).g := push_ok hg i (minus_good la _)
  have hj' : OK (advance m t i).j := push_ok hj i (minus_good lb _)
  have hr' : OK (advance m t i).r := push_ok hr i (times_good le (minus_good lc _))
  exact ⟨push_ok hp _ (divide_good (hq i) _),
    push_ok hq _ (divide_good (minus_good (minus_good lu _) _) _),hz',hg',hj',hr'⟩

theorem jets_ok {x v : B} (hx : Good x) (hv : Good v) (m : Model) (n : Nat) :
    (jets m x v n).OK := by
  induction n with
  | zero => exact ⟨fun _ => hx,fun _ => hv,fun _ => hx,fun _ => hx,fun _ => hx,fun _ => hx⟩
  | succ n ih => exact advance_ok ih m n

theorem horner_ok {p : Nat → B} (hp : OK p) {u z : B} {t b : I} (ht : Encodes u t)
    (n : Nat) (hb : Encodes z b) :
    Encodes (horner p u n z) (Taylor.horner (vals p) t n b) := by
  induction n generalizing z b with
  | zero => exact (Encodes.mk (hp 0) rfl).plus (ht.times hb)
  | succ n ih => exact ih ((Encodes.mk (hp (n+1)) rfl).plus (ht.times hb))
end Rotor.Cert.Fast
