import CertJets
import CertLog
namespace Rotor.Cert
def Summary.window (_s : Summary) (a : I) (j : Nat) : I :=
  sub a (point ((j:Int)*H))
def reflected (a : I) : I := ⟨-a.hi,-a.lo⟩
namespace Fast
def ltzero (a : B) := Nat.ble (Nat.succ a.hi) (val a)
def gtzero (a : B) := Nat.ble (Nat.succ (val a)) a.lo
def valid (a : I) : Bool :=
  decide (-2^223 ≤ a.lo) && decide (a.lo ≤ 2^223) &&
  decide (-2^223 ≤ a.hi) && decide (a.hi ≤ 2^223)

def axisRefine (s : Summary) (n : Nat) : Bool :=
  let t := jets s.m (interval n 0) (interval n 1) 14
  let w := s.window s.axisTime s.axle
  let u := reflected s.axisVel
  valid w && valid u &&
  gtzero (horner t.p (enc (point w.lo)) 14 (interval n 4)) &&
  ltzero (horner t.p (enc (point w.hi)) 14 (interval n 4)) &&
  equal (horner t.q (enc w) 14 (interval n 5)) (enc u)
def stopRefine (s : Summary) (n : Nat) : Bool :=
  let t := jets s.m (interval n 0) (interval n 1) 14
  let w := s.window s.stopTime (s.count-1)
  let u := reflected s.stopRad
  valid w && valid u &&
  ltzero (horner t.q (enc (point w.lo)) 14 (interval n 5)) &&
  gtzero (horner t.q (enc (point w.hi)) 14 (interval n 5)) &&
  equal (horner t.p (enc w) 14 (interval n 4)) (enc u)

def refined (s : Summary) (rs : List Nat) : Bool :=
  let a := rs[s.axle]!
  let b := rs[s.count-1]!
  certify s.m a && certify s.m b && axisRefine s a && stopRefine s b
end Fast
end Rotor.Cert
