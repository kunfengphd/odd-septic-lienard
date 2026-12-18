import OddFirstReturn
import OddIsolation
import OddFold
import OddEquality
import OddRootsChange

/-! Parameter-level statement for the original polynomial system.
The section is the positive ordinate half-axis and a cycle is the image
of a nonconstant periodic solution, isolated in the plane. -/

open Set Filter Rotor.AnalyticFlow
open scoped Topology ENat
noncomputable section
namespace Rotor.OddOrbit

def transformed (l : Tail) (z : ℝ) := OddRoots.R l z + 2*z*deriv (OddRoots.R l) z

theorem transformed_eq (l : Tail) : transformed l = OddJet.T l := by
  have aux (z : ℝ) : DifferentiableAt ℝ (OddRoots.R l) z ∧ transformed l z = OddJet.T l z := by
    induction l with
    | nil =>
      refine ⟨differentiableAt_const _,?_⟩
      simp [transformed,OddRoots.R,OddJet.T]
    | cons jd l ih =>
      rcases jd with ⟨j,d⟩
      have he := ((((hasDerivAt_id' z).pow j).const_mul d).add ih.1.hasDerivAt)
      refine ⟨he.differentiableAt,?_⟩
      have hh := ih.2
      unfold transformed at hh ⊢
      have hd : deriv (OddRoots.R ((j,d)::l)) z =
          d * ((j : ℝ) * z ^ (j - 1) * 1) + deriv (OddRoots.R l) z := he.deriv
      rw [hd,OddRoots.R,OddJet.T,← hh]
      cases j with
      | zero => simp [add_assoc]
      | succ n =>
        simp only [Nat.add_one_sub_one,Nat.cast_succ,pow_succ]
        ring
  exact funext (fun z => (aux z).2)

theorem shape_eq (l : Tail) :
    deriv (deriv (deriv (transformed l))) = OddJet.P₃ l := by
  rw [transformed_eq]
  rfl

def equation (μ : Model) (x y : ℝ → ℝ) (s : ℝ) : Prop :=
  HasDerivAt x (y s - μ.ε * (x s * (OddRoots.R μ.tail (x s ^ 2) +
    μ.a * x s ^ 4 + μ.b * x s ^ 2 + μ.c))) s ∧ HasDerivAt y (-x s) s

theorem original {μ : Model} {x y : ℝ → ℝ} {s : ℝ} :
    SolvesAt μ x y s ↔ equation μ x y s := by
  unfold equation
  rw [← force_factored]
  exact ⟨fun h => ⟨h.dx,h.dy⟩,fun h => ⟨h.1,h.2⟩⟩

theorem original_orbit {μ : Model} {Γ : Set (ℝ × ℝ)} :
    Orbit μ Γ ↔ ∃ (x y : ℝ → ℝ) (p : ℝ), 0 < p ∧ Function.Periodic x p ∧
    Function.Periodic y p ∧ (∀ s, equation μ x y s) ∧
    (∃ r s, (x r,y r) ≠ (x s,y s)) ∧ Γ = range (fun s => (x s,y s)) := by
  simp only [Orbit,original]

/-- Any function specified locally by genuine first returns gives the
same multiplicity. Such a function exists near every periodic orbit. -/
theorem physical_multiplicity {μ : Model} {Γ : Set (ℝ × ℝ)} (h : Orbit μ Γ) :
    (∃ F : ℝ → ℝ, ∀ᶠ s in 𝓝 (sectionPoint Γ), ∃ x y T, FirstReturn μ s (F s) x y T) ∧
    ∀ F : ℝ → ℝ, (∀ᶠ s in 𝓝 (sectionPoint Γ), ∃ x y T, FirstReturn μ s (F s) x y T) →
      AnalyticAt ℝ (fun s => F s - s) (sectionPoint Γ) ∧
      analyticOrderAt (fun s => F s - s) (sectionPoint Γ) = multiplicity μ Γ := by
  refine ⟨⟨fun s => nextHit μ (nextHit μ s),?_⟩,fun _ hf => physical_order hf⟩
  filter_upwards [(returnDomain_open μ).mem_nhds h.section_spec.1.1] with s hs
  exact first_return_iff.mpr ⟨hs,rfl⟩

def fromCoefficients (l : Tail) (ε a b c : ℝ) (hε : 0 < ε)
    (hs : ∀ z > 0, 0 ≤ deriv (deriv (deriv (transformed l))) z) : Model :=
  ⟨l,ε,a,b,c,hε,by rwa [shape_eq] at hs⟩

/-- No orbit, shooting, root-pattern, chart, domain, sign-of-integral
or return-map hypothesis is part of the parameter input. -/
theorem main {l : Tail} {N : ℕ} {d ε : ℝ}
    (hN : 3 ≤ N) (hd : d ≠ 0) (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N)
    (hε : 0 < ε)
    (hs : ∀ z > 0, 0 ≤ deriv (deriv (deriv (transformed ((N,d)::l)))) z)
    (a b c : ℝ) :
    let m := fromCoefficients ((N,d)::l) ε a b c hε hs
    (∀ Γ, IsLimitCycle m Γ ↔ Orbit m Γ) ∧
    {Γ | IsLimitCycle m Γ}.encard ≤ (cycleMarks m).encard ∧
    (cycleMarks m).encard ≤ (if c < 0 then 3 else 2) ∧
    (∀ Γ, Orbit m Γ → ∃ t, live m t ∧ α m t = sectionPoint Γ ∧ axisGap m t = 0 ∧
      multiplicity m Γ = analyticOrderAt (axisGap m) t) ∧
    (∀ t, live m t → 0 < deriv (OddRotate.gap m t) c) ∧
    (0 ≤ c → ∀ t, live m t → E m t = 0 → deriv (E m) t = 0 →
      deriv (deriv (E m)) t ≠ 0 ∧ analyticOrderAt (E m) t = 2) := by
  let m := fromCoefficients ((N,d)::l) ε a b c hε hs
  have H : Admissible m := admissible_cons rfl hN hd hl
  have he : {Γ | IsLimitCycle m Γ} = {Γ | Orbit m Γ} := Set.ext fun _ => H.limit_cycle
  refine ⟨fun _ => H.limit_cycle,he ▸ ?_,H.cycles,fun _ ho => H.cycle_zero ho,
    fun _ hp => OddRotate.transverse hp,?_⟩
  · exact distinct_cycles m
  · exact fun hc _ hp hz hD => (OddRotate.nondegenerate H hc hp hz hD).2

end Rotor.OddOrbit
end
