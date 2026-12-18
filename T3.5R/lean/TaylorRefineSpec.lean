import TaylorArc
import CertWindow

namespace Rotor.Cert.Taylor
open Fast
structure AtStep (m : Model) (r : Record) (t T : Table) : Prop where
  h : Recurrence m r.x r.v 14 t
  H' : Recurrence m r.X r.V 15 T
  rx : T.p 15 = r.rx
  rv : T.q 15 = r.rv
  x1 : horner t.p (point H) 14 r.rx = r.x1
  v1 : horner t.q (point H) 14 r.rv = r.v1
  xt : horner t.p time 14 r.rx = r.xt
  vt : horner t.q time 14 r.rv = r.vt

def Refines (s : Summary) (rs : List Nat) : Prop :=
  let a := row rs s.axle
  let b := row rs s.last
  let u := s.window s.axisTime s.axle
  let w := s.window s.stopTime s.last
  ∃ t T y Y : Table,
    AtStep s.m a t T ∧ AtStep s.m b y Y ∧
    0 < (horner t.p (point u.lo) 14 a.rx).lo ∧
    (horner t.p (point u.hi) 14 a.rx).hi < 0 ∧
    horner t.q u 14 a.rv = reflected s.axisVel ∧
    (horner y.q (point w.lo) 14 b.rv).hi < 0 ∧
    0 < (horner y.q (point w.hi) 14 b.rv).lo ∧
    horner y.p w 14 b.rx = reflected s.stopRad

theorem AtStep.toStep {m : Model} {r : Record} {t T : Table} (k : AtStep m r t T) :
    Step m r := ⟨t,T,k.h,k.H',k.rx,k.rv,k.x1,k.v1,k.xt,k.vt⟩
end Rotor.Cert.Taylor
