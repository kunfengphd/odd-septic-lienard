"""Generate polynomial identities for the critical ray in degree nine."""
from WLeadDriftGenerate import polynomials, definitions, R, base
F={(9,0):R(1),(5,0):R(-189,80),(3,0):R(21,16)}
P,Q,S,C=polynomials(F)
assert C=={(0,0):R(-3692871,6710886400)}
src="""import DriftLaw

/-! Triangular polynomial elimination at the ninth-degree critical ray.
The identities and derivatives of the certificate are checked in Lean. -/
noncomputable section
namespace Rotor.Drift.Ninth

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def F (x : ℝ) := x^9 - 189/80*x^5 + 21/16*x^3
def C : ℝ := -3692871/6710886400

"""+''.join(definitions(N,x,False) for N,x in [('P',P),('Q',Q),('S',S)])+"""theorem direct : Law F C P Q S p q s := by
  refine ⟨?_,?_,?_,?_,deriv_P,deriv_Q,deriv_S,?_,?_,?_,?_,?_,?_⟩
  · unfold F; fun_prop
  · unfold p; fun_prop
  · unfold q; fun_prop
  · unfold s; fun_prop
  · intro x; unfold p P F; ring
  · intro x; unfold q p F P; ring
  · intro x; unfold s S F q p Q C; ring
  · unfold F P Q; ring
  · unfold P; ring
  · unfold S; ring

end Rotor.Drift.Ninth
end
"""
(base/'NonicExtraLaw.lean').write_text(src.replace(' \n','\n'),encoding='utf8',newline='\n')
