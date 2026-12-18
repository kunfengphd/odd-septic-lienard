import TurnTest
import DTheorem

/-! The large-strength sample of Theorem 12. An exact polynomial
identity gives the force bound on the complete interval [0,2]. -/
open Set
noncomputable section
namespace Rotor.Turn.Sample
open OddOrbit DGlobal OddRotate

def tail : AnalyticFlow.Tail := [(3,1)]

theorem third (z : ℝ) : OddJet.P₃ tail z = 42 := by
  have h : OddJet.T tail = fun x : ℝ => 7*x^3 := by
    funext x
    norm_num [tail,OddJet.T]
  have h₁ : deriv (OddJet.T tail) = fun x => 21*x^2 := by
    rw [h]
    funext x
    exact (((hasDerivAt_id' x).pow 3).const_mul 7).deriv.trans (by norm_num; ring)
  have h₂ : deriv (deriv (OddJet.T tail)) = fun x => 42*x := by
    rw [h₁]
    funext x
    exact (((hasDerivAt_id' x).pow 2).const_mul 21).deriv.trans (by norm_num; ring)
  unfold OddJet.P₃
  rw [h₂]
  exact ((hasDerivAt_id' z).const_mul 42).deriv.trans (by norm_num)

def model : Model := ⟨tail,2000000,-6,1,20-1/1000000,by norm_num,
  fun z _ => by rw [third]; norm_num⟩

theorem polynomial (x : ℝ) :
    force model x = 2000000*(x^7 - 6*x^5 + x^3 + (20-1/1000000)*x) := by
  simp only [force,AnalyticFlow.friction,AnalyticFlow.high,knobs,model,tail]
  ring

theorem upper (x : ℝ) (hx : x ∈ Icc (0:ℝ) 2) : force model x ≤ 32000000 := by
  have hp := hx.1
  have hh : 0 ≤ 4-x^2 := by nlinarith [hx.2]
  rw [polynomial]
  have he : 0 ≤ (x-1)^2*((4-x^2)*(x^3+2*x^2+x)+8*x+16) := by positivity
  linarith only [he,hp]

theorem negative : live model 2 ∧ AnalyticFlow.energy model.tail (knobs model,2) < 0 := by
  have hs : Real.sqrt (2*2) = 2 := by
    rw [← sq]
    exact Real.sqrt_sq (by norm_num)
  apply strong_test (t := 2) (v := 2) (u := 1) (U := 32000000)
  · norm_num
  · rw [hs]; norm_num
  · rw [hs]; norm_num
  · rw [polynomial]; norm_num
  · rw [hs]; exact upper
  rw [polynomial,hs]; norm_num

theorem cycles : twins model ∧ nested model := by
  have hc : coeff model := ⟨3,1,[],rfl,by decide,one_ne_zero,by simp⟩
  have hp : 0 < model.c := by norm_num [model]
  have ht : pair model := hc.cSweep.pair (c := model.c) (t := 2) hp negative
  refine ⟨?_,ht.stability⟩
  obtain ⟨l,r,hlr,hl,hr,ha,hb,_⟩ := ht
  exact two_cycles (hc.cSweep.admissible model.c) (hc.cSweep.regime model.c hp.le)
    hl hr hlr ha hb

end Rotor.Turn.Sample
end
