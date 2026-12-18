"""Exact certificates for the polar polynomial calculation in Section 12."""
from WLeadDriftGenerate import base, R, add, shift, mul, diff, integral, at1, definitions

def one_minus(f):
    return add(f,shift(f,1,-1))

def derivative_of_primitive(f):
    return add(shift(f,1,2),shift(f,d=-1),shift(one_minus(diff(f)),1,-2))

def solve(f):
    # d/dθ [sin θ cos θ z^k] = (2k+2) z^(k+1) - (2k+1) z^k
    # with z = cos² θ.
    g={}
    e=f
    for a in reversed(range(1,max(k for k,_ in f)+1)):
        w={(k-1,j):R(v,2*k) for (k,j),v in e.items() if k==a}
        g=add(g,w)
        e=add(e,shift(derivative_of_primitive(w),d=-1))
    assert all(k==0 for k,j in e)
    return g,e

q={(3,0):R(7),(2,0):-R(35,4),(2,1):-R(35,8),(1,0):R(35,16),
   (1,1):R(35,8),(0,1):-R(35,64)}
P,zero=solve(shift(one_minus(q),d=-1))
assert not zero
J=add(q,shift(diff(q),1,2))
Q=integral(shift(one_minus(add(mul(J,P),mul(q,q))),d=R(1,2)))
Q=add(Q,shift(at1(Q),d=-1))
u=add(shift(diff(q),1,3),shift(diff(diff(q)),2,2))
v=add(mul(q,q),shift(mul(q,diff(q)),1,4))
w=add(mul(u,mul(P,P)),mul(v,P),mul(q,mul(q,q)))
T=shift(one_minus(add(mul(J,Q),shift(one_minus(w),1))),d=-1)
S,c=solve(T)
expected={(0,i):R(343*b,2*301989888) for i,b in enumerate([-41,205,-475,500])}
assert c==expected

src="""import WLeadDrift

/-! Exact polynomial identities for the polar recurrence in Section 12.
The final polynomial S is a periodic primitive certificate.
Regenerate with WLeadPolarGenerate.py. -/
noncomputable section
namespace Rotor.Drift.Polar

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

"""
src+=''.join(definitions(name,f,True) for name,f in [('D',diff(q)),('P',P),('Q',Q),('S',S)])
src+="""
def damping (t z : ℝ) : ℝ :=
  7*z^3 + 5*Seventh.a t*z^2 + 3*Seventh.b t*z + Seventh.c t

theorem deriv_damping (t z : ℝ) : HasDerivAt (damping t) (D t z) z := by
  have h := hasDerivAt_id' z
  have H := (((((h.pow 3).const_mul 7).add
    ((h.pow 2).const_mul (5*Seventh.a t))).add
      (h.const_mul (3*Seventh.b t))).add_const (Seventh.c t))
  convert! H using 1
  unfold D Seventh.a Seventh.b
  norm_num
  ring

def J (t z : ℝ) := damping t z + 2*z*D t z

def T (t z : ℝ) :=
  -(1-z) * (J t z*Q t z + z*(1-z) *
    ((3*z*D t z + 2*z^2*d t z)*P t z^2 +
      (damping t z^2 + 4*z*damping t z*D t z)*P t z + damping t z^3))

theorem first (t z : ℝ) :
    (2*z-1)*P t z - 2*z*(1-z)*p t z = -(1-z)*damping t z := by
  unfold P p damping Seventh.a Seventh.b Seventh.c
  ring

theorem second (t z : ℝ) :
    q t z = (1-z)*(J t z*P t z + damping t z^2)/2 := by
  unfold q J D P damping Seventh.a Seventh.b Seventh.c
  ring

theorem origin (t : ℝ) : Q t 1 = 0 := by
  unfold Q
  ring

theorem third (t z : ℝ) :
    T t z = Seventh.C t/2 + ((2*z-1)*S t z - 2*z*(1-z)*s t z) := by
  unfold T J D d P Q damping S s Seventh.C Seventh.a Seventh.b Seventh.c
  ring

end Rotor.Drift.Polar
end
"""
path=base/'WLeadPolar.lean'
if not path.is_file() or path.read_text(encoding='utf8')!=src:
    path.write_text(src,encoding='utf8',newline='\n')
