import CertFast

namespace Rotor.Cert
structure Summary where
  m : Model
  index : Nat
  src : Int
  dst : Int
  count : Nat
  axle : Nat
  axisTime : I
  axisVel : I
  stopTime : I
  stopRad : I
  peak : Int
deriving Repr

def Summary.start (s : Summary) : I := box (s.src.natAbs : Int) E8
def Summary.turn (s : Summary) : I :=
  if s.m == .lowerA then ⟨-s.stopRad.hi,-s.stopRad.lo⟩ else s.stopRad
def Summary.meta (s : Summary) : Bool :=
  decide (0 < s.axle) && decide (s.axle + 1 < s.count) &&
  decide (0 < -s.m.sign * s.src) && decide (s.src.natAbs < 3*E8) &&
  decide (s.axisTime.lo < s.axisTime.hi) && decide (s.stopTime.lo < s.stopTime.hi) &&
  decide ((s.axle : Int)*H ≤ s.axisTime.lo) && decide (s.axisTime.hi ≤ (s.axle+1 : Nat)*H) &&
  decide (((s.count : Int)-1)*H ≤ s.stopTime.lo) && decide (s.stopTime.hi ≤ (s.count : Int)*H) &&
  decide (s.axisTime.hi < s.stopTime.lo) &&
  ordered s.stopRad && ordered s.axisVel && decide (7*S < 1000*s.stopRad.lo) &&
  decide (s.turn.hi * E8 < s.dst*S) &&
  decide (0 < s.axisVel.lo) && decide (s.axisVel.hi ≤ s.peak) &&
  decide (s.peak < 3*S)

namespace Fast
def z : Nat := 2^223
def neg (b : B) : Bool := Nat.ble (Nat.succ b.hi) z
def pos (b : B) : Bool := Nat.ble (Nat.succ z) b.lo
def inside (a b : B) : Bool := Nat.ble b.lo a.lo && Nat.ble a.hi b.hi
def eq (a b : B) : Bool := Nat.beq a.lo b.lo && Nat.beq a.hi b.hi
def ord (a : B) : Bool := Nat.ble a.lo a.hi
def rows (r : Nat) : Bool :=
  ord (interval r 0) && ord (interval r 1) && ord (interval r 2) && ord (interval r 3) &&
  ord (interval r 4) && ord (interval r 5) && ord (interval r 6) && ord (interval r 7) &&
  ord (interval r 8) && ord (interval r 9) && ord (interval r 10) &&
  inside (interval r 0) (interval r 8) && inside (interval r 6) (interval r 8) &&
  inside (interval r 1) (interval r 9) && inside (interval r 7) (interval r 9)
def axis (s : Summary) (j r : Nat) : Bool :=
  if Nat.ble (Nat.succ j) s.axle then pos (interval r 8)
  else if Nat.beq j s.axle then
    pos (interval r 0) && neg (interval r 6) && neg (interval r 9) &&
    inside (enc ⟨-s.axisVel.hi,-s.axisVel.lo⟩) (interval r 9)
  else neg (interval r 8)
def stop (s : Summary) (j r : Nat) : Bool :=
  if Nat.beq j 0 then eq (interval r 1) (enc zero) && neg (interval r 10) && neg (interval r 7)
  else if Nat.beq (Nat.succ j) s.count then
    neg (interval r 1) && pos (interval r 7) && pos (interval r 10) &&
    inside (enc ⟨-s.stopRad.hi,-s.stopRad.lo⟩) (interval r 8)
  else neg (interval r 1) && neg (interval r 7) &&
    (neg (interval r 9) || neg (interval r 10) || pos (interval r 10))
def step (s : Summary) (j r : Nat) : Bool :=
  rows r && axis s j r && stop s j r && inside (interval r 9) (enc ⟨-s.peak,s.peak⟩) &&
  guards s.m r
def chain (s : Summary) : List Nat → Nat → B → B → Bool
  | [], j, _, _ => Nat.beq j s.count
  | r::rs, j, p, q =>
    eq p (interval r 0) && eq q (interval r 1) && step s j r &&
    chain s rs (Nat.succ j) (interval r 6) (interval r 7)
def check (s : Summary) (rs : List Nat) : Bool :=
  s.meta && chain s rs 0 (enc s.start) (enc zero)
end Fast
end Rotor.Cert
