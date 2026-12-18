"""Exact coefficient elimination for the drift certificate. Standard library only.

A pair (i,j) denotes x**i*t**j. The generator computes candidates, while
the supplied Lean modules prove the polynomial and differential identities.
"""
from pathlib import Path
import math
from fractions import Fraction as R
base=Path(__file__).resolve().parent
def add(*args):
    out={}
    for f in args:
        for k,v in f.items():out[k]=out.get(k,0)+v
    return {p:R(c) for p,c in out.items() if c}
def shift(f,i=0,d=1):
    return {(k+i,j):v*d for (k,j),v in f.items() if v*d}
def mul(f,g):
    return add(*[{(a+b,i+j):x*y} for (a,i),x in f.items() for (b,j),y in g.items()])
def diff(f):
    return {(k-1,j):v*k for (k,j),v in f.items() if k>0}
def integral(f):
    return {(k+1,j):R(v,k+1) for (k,j),v in f.items()}
def at1(f):
    return add(*[{(0,j):v} for (_,j),v in f.items()])
def solve(y):
    # (1-x^2)S'-xS = y + constant. Solve the triangular equations
    # of even degree >=2. The residual at degree 0 fixes the constant.
    f={}
    e=dict(y)
    for a in reversed(range(2,max(k for k,_ in y)+1,2)):
        for j in range(4):
            c=-e.get((a,j),0)*R(1,a)
            if c:
                f[a-1,j]=c
                e[a-2,j]=e.get((a-2,j),0)-(a-1)*c
    residual=add(diff(f),shift(diff(f),2,-1),shift(f,1,-1),shift(y,d=-1))
    assert all(a==0 for a,j in residual)
    return f,residual
def polynomials(F):
    P,res=solve(shift(F,1,2))
    assert not res
    p=diff(P)
    q=mul(p,add(F,P))
    Q=integral(q)
    Q=add(Q,shift(at1(add(Q,mul(F,F),mul(F,P))),d=-1))
    S,C=solve(add(mul(F,q),mul(p,Q)))
    assert not at1(add(mul(F,F),mul(F,P),Q))
    return P,Q,S,C
def integer(n):
    return f'({n})' if n<0 else str(n)
def terms(f,D):
    out=[]
    for i in sorted(set(k for k,j in f)):
        terms=[]
        for k,j in sorted(f):
            if k!=i:continue
            n=D*f[k,j]
            assert n.denominator==1
            terms.append(integer(int(n))+('' if j==0 else '*t' if j==1 else f'*t^{j}'))
        a=' + '.join(terms)
        if len(terms)>1:a='('+a+')'
        out.append((i,a))
    return out
def factor(t):
    i,c=t
    return c if i==0 else f'{c}*x^{i}'
def definitions(name,f,par):
    D=math.lcm(*(v.denominator for v in f.values()))
    a=terms(f,D)
    b=terms(diff(f),D)
    arg='t ' if par else ''
    params='(t : ℝ) ' if par else ''
    src=''
    for k,v in [(name,a),(name.lower(),b)]:
        poly=' +\n    '.join(map(factor,v))
        src+=f'def {k} ({arg}x : ℝ) : ℝ :=\n  ('+poly+f') / {D}\n\n'
    def derterm(t):
        i,c=t
        if i==0:return f'(hasDerivAt_const x ({c} : ℝ))'
        return f'(((hasDerivAt_id\' x).pow {i}).const_mul ({c} : ℝ))'
    expr=derterm(a[0])
    for t in a[1:]: expr=f'({expr}.add\n    {derterm(t)})'
    src+=f"""theorem deriv_{name} {params}(x : ℝ) :
    HasDerivAt ({name} {arg.rstrip()}) ({name.lower()} {arg}x) x := by
  have h := {expr}.div_const {D}
  convert! h using 1
  unfold {name.lower()}
  norm_num
  ring

"""
    return src
def emit(f,par,compact=False):
    P,Q,S,C=polynomials(f)
    print('powers',len(P),len(Q),len(S),'C',C)
    if par:
        coeffs=[-500,1025,-755,189] if compact else [-41,205,-475,500]
        expected={(0,i):R(343*c,301989888) for i,c in enumerate(coeffs)}
        assert C==expected
    ns='Compact' if compact else 'Seventh' if par else 'Fifth'
    typ='(t : ℝ) ' if par else ''
    arg=' t' if par else ''
    header='''import DriftLaw

/-! Exact polynomial identities for the signed energy drift.
Regenerate the candidates with WLeadDriftGenerate.py. -/
noncomputable section
namespace Rotor.Drift.'''+ns+'''

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

'''
    if compact:
        header+='''def a (t : ℝ) := -7*(3*t-1)/8
def b (t : ℝ) := 35*(3*t-2)/48
def c (t : ℝ) := 35*(1-t)/64
def F (t x : ℝ) := t*x^7 + a t*x^5 + b t*x^3 + c t*x
def C (t : ℝ) := (343/301989888) * (189*t^3-755*t^2+1025*t-500)

'''
    elif par:
        header+='''def a (t : ℝ) := -7*(2+t)/8
def b (t : ℝ) := 35*(1+2*t)/48
def c (t : ℝ) := -35*t/64
def F (t x : ℝ) := x^7 + a t*x^5 + b t*x^3 + c t*x
def C (t : ℝ) := (343/301989888) * (500*t^3-475*t^2+205*t-41)

'''
    else:
        header+='''def F (x : ℝ) := x^5 - 5/3*x^3 + 5/8*x
def C : ℝ := '''+str(C[0,0])+''' 

'''
    src=header+''.join(definitions(N,x,par) for N,x in [('P',P),('Q',Q),('S',S)])
    extra=' a b c' if par else ''
    col=lambda n:n+arg
    fs=lambda n:'('+col(n)+')' if par else n
    A,B=fs('F'),fs('C')
    src+=f"""theorem direct {typ}: Law {A} {B} {' '.join(fs(x) for x in 'PQSpqs')} := by
  refine ⟨?_,?_,?_,?_,{col('deriv_P')},{col('deriv_Q')},{col('deriv_S')},?_,?_,?_,?_,?_,?_⟩
  · unfold F; fun_prop
  · unfold p; fun_prop
  · unfold q; fun_prop
  · unfold s; fun_prop
  · intro x; unfold p P F{extra}; ring
  · intro x; unfold q p F P{extra}; ring
  · intro x; unfold s S F q p Q C{extra}; ring
  · unfold F P Q{extra}; ring
  · unfold P; ring
  · unfold S; ring

theorem law {typ}: ∃ P Q S p q s, Law {A} {B} P Q S p q s :=
  ⟨_,_,_,_,_,_,{col('direct')}⟩

end Rotor.Drift.{ns}
end
"""
    name='WLeadCompactLaw.lean' if compact else 'WLeadDrift.lean' if par else 'WLeadDriftFive.lean'
    text=src.replace(' \n','\n')
    if not (base/name).is_file() or (base/name).read_text(encoding='utf8')!=text:
        (base/name).write_text(text,encoding='utf8',newline='\n')
if __name__=='__main__':
    emit({(7,0):R(1),(5,0):-R(7,4),(5,1):-R(7,8),(3,0):R(35,48),
          (3,1):R(35,24),(1,1):-R(35,64)},True)
    emit({(5,0):R(1),(3,0):-R(5,3),(1,0):R(5,8)},False)
    emit({(7,1):R(1),(5,0):R(7,8),(5,1):-R(21,8),(3,0):-R(35,24),
          (3,1):R(35,16),(1,0):R(35,64),(1,1):-R(35,64)},True,True)
