import CertCore

namespace Rotor.Cert.Fast
def den : Nat := 2^160
def bias : Nat := 2^63

structure B where
  k : Nat
  lo : Nat
  hi : Nat

def get (r j : Nat) := Nat.mod (Nat.shiftRight r (Nat.mul 224 j)) (2^224)
def interval (r j : Nat) : B := ⟨bias,get r (Nat.mul 2 j),get r (Nat.succ (Nat.mul 2 j))⟩
def val (a : B) := Nat.mul den a.k
def plus (a b : B) : B :=
  ⟨Nat.add a.k b.k, Nat.add a.lo b.lo,Nat.add a.hi b.hi⟩
def minus (a b : B) : B :=
  ⟨Nat.add a.k b.k, Nat.add a.lo (Nat.sub (Nat.mul 2 (val b)) b.hi),
    Nat.add a.hi (Nat.sub (Nat.mul 2 (val b)) b.lo)⟩
def prod (A B x y : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul 2 (Nat.mul A B)))
    (Nat.add (Nat.mul A y) (Nat.mul B x))
def low (a b : Nat) := Nat.sub a (Nat.sub a b)
def high (a b : Nat) := Nat.add b (Nat.sub a b)
def times (a b : B) : B :=
  let A := val a
  let D := val b
  let u := prod A D a.lo b.lo
  let v := prod A D a.lo b.hi
  let w := prod A D a.hi b.lo
  let z := prod A D a.hi b.hi
  ⟨Nat.mul a.k b.k, Nat.div (low (low u v) (low w z)) den,
    Nat.div (Nat.add (high (high u v) (high w z)) (Nat.sub den 1)) den⟩
def enc (x : I) : B := ⟨bias,(x.lo + 2^223).toNat,(x.hi + 2^223).toNat⟩
def field (m : Model) (x v : B) : B :=
  let z := times x x
  let dr := minus (enc m.c) (times z (minus (enc m.b) (times z (minus (enc m.a)
      (times z (enc (point (-7*S))))))))
  minus (minus (enc m.u) x) (times (times (enc (box 15 1000)) dr) v)
def strict (a b : B) : Bool :=
  Nat.ble (Nat.succ (Nat.add b.lo (val a))) (Nat.add a.lo (val b)) &&
  Nat.ble (Nat.succ (Nat.add a.hi (val b))) (Nat.add b.hi (val a))
def equal (a b : B) : Bool :=
  Nat.beq (Nat.add b.lo (val a)) (Nat.add a.lo (val b)) &&
  Nat.beq (Nat.add a.hi (val b)) (Nat.add b.hi (val a))
def guards (m : Model) (r : Nat) : Bool :=
  let x := interval r 0
  let v := interval r 1
  let X := interval r 2
  let V := interval r 3
  let xt := interval r 8
  let vt := interval r 9
  strict x X && strict v V &&
  strict (plus x (times (enc time) V)) X &&
  strict (plus v (times (enc time) (field m X V))) V &&
  equal (field m xt vt) (interval r 10)
end Rotor.Cert.Fast
