import CertCore

/-! Integer specification of the order-fourteen Taylor polynomial and
the order-fifteen remainder. The two recursions use different inputs. -/
namespace Rotor.Cert.Taylor

structure Table where
  p : Nat → I
  q : Nat → I
  z : Nat → I
  g : Nat → I
  j : Nat → I
  r : Nat → I

def sum (p : Nat → I) : Nat → I
  | 0 => zero
  | i+1 => add (sum p i) (p i)

def cv (p q : Nat → I) (i : Nat) : I := sum (fun j => mul (p j) (q (i-j))) (i+1)

def cc (a : I) (i : Nat) : I := if i = 0 then a else zero

def horner (p : Nat → I) (t : I) : Nat → I → I
  | 0, z => add (p 0) (mul t z)
  | i+1, z => horner p t i (add (p (i+1)) (mul t z))

structure Recurrence (m : Model) (x v : I) (n : Nat) (t : Table) : Prop where
  p0 : t.p 0 = x
  q0 : t.q 0 = v
  z : ∀ i < n, t.z i = cv t.p t.p i
  g : ∀ i < n, t.g i = sub (cc m.a i) (mul (t.z i) (point (-7*S)))
  j : ∀ i < n, t.j i = sub (cc m.b i) (cv t.z t.g i)
  r : ∀ i < n, t.r i = mul (box 15 1000) (sub (cc m.c i) (cv t.z t.j i))
  p : ∀ i < n, t.p (i+1) = div (t.q i) ((i:Int)+1)
  q : ∀ i < n, t.q (i+1) = div (sub (sub (cc m.u i) (t.p i)) (cv t.r t.q i)) ((i:Int)+1)

def Step (m : Model) (r : Record) : Prop :=
  ∃ t T : Table, Recurrence m r.x r.v 14 t ∧ Recurrence m r.X r.V 15 T ∧
    T.p 15 = r.rx ∧ T.q 15 = r.rv ∧
    horner t.p (point H) 14 r.rx = r.x1 ∧ horner t.q (point H) 14 r.rv = r.v1 ∧
    horner t.p time 14 r.rx = r.xt ∧ horner t.q time 14 r.rv = r.vt

end Rotor.Cert.Taylor
