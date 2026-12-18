import WLeadWork
import WLeadOrbit

/-! A polynomial certificate for the first nontrivial averaged drift
of a double cycle with unperturbed peak one. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.Drift

structure Law (F : ℝ → ℝ) (C : ℝ) (P Q S p q s : ℝ → ℝ) : Prop where
  contF : Continuous F
  contP : Continuous p
  contQ : Continuous q
  contS : Continuous s
  dp : ∀ x, HasDerivAt P (p x) x
  dq : ∀ x, HasDerivAt Q (q x) x
  ds : ∀ x, HasDerivAt S (s x) x
  first : ∀ x, (1-x^2)*p x - x*P x = 2*x*F x
  second : ∀ x, q x = p x*(F x+P x)
  third : ∀ x, (1-x^2)*s x - x*S x = F x*q x + p x*Q x + C
  peak : F 1 ^ 2 + F 1 * P 1 + Q 1 = 0
  axisP : P 0 = 0
  axisS : S 0 = 0

end Rotor.Drift
end
