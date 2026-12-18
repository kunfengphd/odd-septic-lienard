import CertFast
namespace Rotor.Cert.Fast

def divide (a : B) (i : Nat) : B :=
  let s := Nat.mul i (val a)
  ⟨a.k,Nat.div (Nat.add a.lo s) (Nat.succ i),
       Nat.div (Nat.add (Nat.add a.hi s) i) (Nat.succ i)⟩

structure Jet where
  p : Nat → B
  q : Nat → B
  z : Nat → B
  g : Nat → B
  j : Nat → B
  r : Nat → B

def sum (p : Nat → B) : Nat → B
  | 0 => enc zero
  | n+1 => plus (sum p n) (p n)
def cv (p q : Nat → B) (i : Nat) :=
  sum (fun j => times (p j) (q (Nat.sub i j))) (Nat.succ i)
def push (p : Nat → B) (n : Nat) (x : B) (i : Nat) := if Nat.beq i n then x else p i
def cc (c : I) (i : Nat) := if Nat.beq i 0 then enc c else enc zero
def advance (m : Model) (t : Jet) (i : Nat) : Jet :=
  let z := push t.z i (cv t.p t.p i)
  let g := push t.g i (minus (cc m.a i) (times (z i) (enc (point (-7*S)))))
  let j := push t.j i (minus (cc m.b i) (cv z g i))
  let r := push t.r i (times (enc (box 15 1000)) (minus (cc m.c i) (cv z j i)))
  let p := push t.p (Nat.succ i) (divide (t.q i) i)
  let q := push t.q (Nat.succ i) (divide (minus (minus (cc m.u i) (t.p i)) (cv r t.q i)) i)
  ⟨p,q,z,g,j,r⟩

def jets (m : Model) (x v : B) : Nat → Jet
  | 0 => ⟨fun _ => x,fun _ => v,fun _ => x,fun _ => x,fun _ => x,fun _ => x⟩
  | n+1 => advance m (jets m x v n) n

def horner (p : Nat → B) (t : B) : Nat → B → B
  | 0, z => plus (p 0) (times t z)
  | i+1, z => horner p t i (plus (p (i+1)) (times t z))

def certify (m : Model) (n : Nat) : Bool :=
  let t := jets m (interval n 0) (interval n 1) 14
  let u := jets m (interval n 2) (interval n 3) 15
  let a := interval n 4
  let b := interval n 5
  equal (u.p 15) a && equal (u.q 15) b &&
  equal (horner t.p (enc (point H)) 14 a) (interval n 6) &&
  equal (horner t.q (enc (point H)) 14 b) (interval n 7) &&
  equal (horner t.p (enc time) 14 a) (interval n 8) &&
  equal (horner t.q (enc time) 14 b) (interval n 9)

end Rotor.Cert.Fast
