import VarEnergy
import SharpOddSigns

/-! Scaling of a variable high-order tail. Repeated indices combine
by addition, so the leading coefficient need not be stored in one term. -/
open Filter Set Real
open scoped Topology
noncomputable section
namespace Rotor.WLead
open OddOrbit

def scaled (l : AnalyticFlow.Tail) (n : ℕ) (d : ℝ) : VarFlow.Tail :=
  l.map fun p => (p.1,p.2/d,p.1-n)
def physical (μ : Model) (n : ℕ) (d ρ a b c : ℝ) :=
  OddSharp.adjust μ (d*ρ^(n-2)*a) (d*ρ^(n-1)*b) (d*ρ^n*c)
def scaledE (μ : Model) (n : ℕ) (d ρ a b c z : ℝ) :=
  VarFlow.energy (scaled μ.tail n d) ((ρ,μ.ε*d*ρ^n,a,b,c),z/2)
def scaledLive (μ : Model) (n : ℕ) (d ρ a b c z : ℝ) :=
  ((ρ,μ.ε*d*ρ^n,a,b,c),z/2) ∈ VarFlow.domain (scaled μ.tail n d)

variable {μ : Model} {n : ℕ} {d ρ a b c z : ℝ} {l : AnalyticFlow.Tail}

theorem high_scaled_origin (hl : ∀ p ∈ l, n ≤ p.1) (d x : ℝ) :
    VarFlow.high (scaled l n d) 0 x =
     (((l.filter fun p => p.1 == n).map Prod.snd).sum / d) * x^(2*n+1) := by
  induction l with
  | nil => simp [scaled,VarFlow.high]
  | cons p l ih =>
    rcases p with ⟨j,y⟩
    have hj : n ≤ j := hl (j,y) (by simp)
    have hh := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    rw [show scaled ((j,y)::l) n d = (j,y/d,j-n)::scaled l n d by rfl,VarFlow.high,hh]
    rcases hj.eq_or_lt with he|he
    · subst j
      simp only [List.filter_cons,beq_self_eq_true,ite_true,List.map_cons,List.sum_cons,
        Nat.sub_self,pow_zero,mul_one,add_div,add_mul]
    · have hne : j-n ≠ 0 := by omega
      simp [he.ne',zero_pow hne]

theorem high_scaled_zero (hd : 0 < d) (hl : ∀ p ∈ μ.tail, n ≤ p.1)
    (hs : ((μ.tail.filter fun p => p.1 == n).map Prod.snd).sum = d) (x : ℝ) :
    VarFlow.high (scaled μ.tail n d) 0 x = x^(2*n+1) := by
  rw [high_scaled_origin hl,hs,div_self hd.ne',one_mul]

theorem high_scaled (hd : 0 < d) (hl : ∀ p ∈ l, n ≤ p.1) (hρ : 0 < ρ) (x : ℝ) :
    AnalyticFlow.high l (√ρ*x) = √ρ*d*ρ^n * VarFlow.high (scaled l n d) ρ x := by
  induction l with
  | nil => simp [scaled,VarFlow.high,AnalyticFlow.high]
  | cons p l ih =>
    rcases p with ⟨j,y⟩
    have hj : n ≤ j := hl (j,y) (by simp)
    have hh := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    have hm : (√ρ)^(2*j+1) = ρ^j * √ρ := by
      rw [pow_succ,pow_mul,Real.sq_sqrt hρ.le]
    have ha : ρ^j = ρ^n * ρ^(j-n) := by rw [← pow_add,Nat.add_sub_of_le hj]
    rw [show scaled ((j,y)::l) n d = (j,y/d,j-n)::scaled l n d by rfl,
      AnalyticFlow.high,VarFlow.high,hh,mul_pow,hm,ha]
    field_simp

theorem scale_force (hn : 3 ≤ n) (hd : 0 < d)
    (hl : ∀ p ∈ μ.tail, n ≤ p.1) (hρ : 0 < ρ) (x : ℝ) :
    force (physical μ n d ρ a b c) (√ρ*x) =
    √ρ * VarFlow.friction (scaled μ.tail n d) (ρ,μ.ε*d*ρ^n,a,b,c) x := by
  have h₂ : ρ^(n-2) * ρ^2 = ρ^n := by rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have h₁ : ρ^(n-1) * ρ = ρ^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have h₅ : (√ρ*x)^5 = √ρ * ρ^2 * x^5 := by
    rw [mul_pow,show (√ρ)^5 = √ρ * ((√ρ)^2)^2 by ring,Real.sq_sqrt hρ.le]
  have h₃ : (√ρ*x)^3 = √ρ * ρ * x^3 := by
    rw [mul_pow,show (√ρ)^3 = √ρ * (√ρ)^2 by ring,Real.sq_sqrt hρ.le]
  simp only [force,knobs,physical,OddSharp.adjust,AnalyticFlow.friction,VarFlow.friction,
    high_scaled hd hl hρ,h₅,h₃]
  rw [show d*ρ^(n-2)*a*(√ρ*ρ^2*x^5) = d*a*√ρ*(ρ^(n-2)*ρ^2)*x^5 by ring,
      show d*ρ^(n-1)*b*(√ρ*ρ*x^3) = d*b*√ρ*(ρ^(n-1)*ρ)*x^3 by ring,h₁,h₂]
  ring

end Rotor.WLead
end
