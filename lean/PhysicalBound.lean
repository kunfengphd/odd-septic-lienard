module
public import Multiplicity
public import ArcLink

@[expose] public section
/-!
# Counting on the intrinsic section

Only local data near individual peak heights are used. Distances on
the axis agree with the physical endpoints as germs, which suffices
for the logarithmic derivative and the Schwarzian difference.
-/
open Filter Set
open scoped Topology
namespace Septic.Axis
open Septic.Physical Septic.Transport
noncomputable section

variable {ε a b c t d m : ℝ} {X Y : ℝ → ℝ}

theorem schwarz_local (h : X =ᶠ[𝓝 t] Y) : Flow.schwarz X t = Flow.schwarz Y t := by
  have he : Flow.slope X =ᶠ[𝓝 t] Flow.slope Y := h.deriv.div h
  rw [Flow.schwarz,Flow.schwarz,he.deriv_eq,he.self_of_nhds]

def atBase (A : ℝ → ℝ → ℝ) := velocity A (peak A) 0

def panelsAt (ε a b c t : ℝ) : Prop :=
  ∃ (u A B : ℝ → ℝ → ℝ) (l r z : ℝ), ArcLink.Data ε a b c 0 t u A B l r z ∧
    A 0 =ᶠ[𝓝 t] topEnd ε a b c ∧ B 0 =ᶠ[𝓝 t] botEnd ε a b c

theorem panelsAt.agreement (h : panelsAt ε a b c t) :
    ∃ (u A B : ℝ → ℝ → ℝ) (l r z : ℝ), ArcLink.Data ε a b c 0 t u A B l r z ∧
      Flow.ratioLog (atBase A) (atBase B) t = logRatio ε a b c t ∧
      deriv (Flow.ratioLog (atBase A) (atBase B)) t = deriv (logRatio ε a b c) t ∧
      Flow.Z (atBase A) (atBase B) t = Flow.Z (upperRate ε a b c) (lowerRate ε a b c) t := by
  obtain ⟨u,A,B,l,r,z,D,ha,hb⟩ := h
  have pa : atBase A =ᶠ[𝓝 t] upperRate ε a b c := ha.mul ha.deriv
  have pb : atBase B =ᶠ[𝓝 t] lowerRate ε a b c := hb.mul hb.deriv
  have he : Flow.ratioLog (atBase A) (atBase B) =ᶠ[𝓝 t] logRatio ε a b c := by
    filter_upwards [pa,pb] with s hs ht
    unfold logRatio Flow.ratioLog
    rw [hs,ht]
  exact ⟨u,A,B,l,r,z,D,he.self_of_nhds,he.deriv_eq,
    congrArg₂ (· - ·) (schwarz_local pa) (schwarz_local pb)⟩

theorem relevant_signs (h : t ∈ relevant ε a b c) :
    (∃ x ∈ Ioo 0 t, phi ε a b c x < phi ε a b c 0) ∧
    (∃ x ∈ Ioo 0 t, phi ε a b c 0 < phi ε a b c x) := by
  rw [show phi ε a b c 0 = 0 by simp [phi,F]]
  exact h.2

variable (hε : 0 < ε) (hext : ∀ t ∈ heights ε a b c, ExtendsAt ε a b c t)
  (hd : ∀ t ∈ relevant ε a b c, panelsAt ε a b c t)
include hε hext hd

theorem few_count (hf : Classification.Few ε a b c 0) : BoundTwo ε a b c := by
  apply small_count hε hext
  intro t ht hL
  obtain ⟨_,_,_,_,_,_,D,he,hf',_⟩ := (hd t ht).agreement
  rw [← hf']
  exact D.few hf (relevant_signs ht).1 (relevant_signs ht).2 (he.trans hL)

theorem general_count : BoundThree ε a b c := by
  rcases Classification.classify a b c hε (le_refl (0:ℝ)) with hf |
    ⟨q,d,e,hq,hqd,hde,h₁,h₂,h₃,_,_,m,T,_⟩
  · exact (few_count hε hext hd hf).weaken
  have cut (t) (ht : t ∈ relevant ε a b c) (hL : logRatio ε a b c t = 0) :
      phi ε a b c 0 < phi ε a b c d ∧ d < t := by
    obtain ⟨_,_,_,_,_,_,D,he,_,_⟩ := (hd t ht).agreement
    exact D.cutoff hε hq hqd hde h₁ h₂ h₃ (relevant_signs ht).2 (he.trans hL)
  by_cases hm : phi ε a b c 0 ≤ phi ε a b c d
  · refine large_count (d := d) (m := m) hε hext (fun t ht hL => (cut t ht hL).2) ?_ ?_
    · intro t ht hdt htm
      obtain ⟨_,_,_,_,_,_,D,_,hf',_⟩ := (hd t ht).agreement
      rw [← hf']
      exact D.early hε hq hqd hde h₁ h₂ h₃ hm T hdt htm
    · intro t ht hmt
      apply Classical.choice
      obtain ⟨_,_,_,_,_,_,D,_,hf',hz⟩ := (hd t ht).agreement
      rw [← hz,← hf']
      exact ⟨D.late hε hq hqd hde h₁ h₂ h₃ hm T hmt⟩
  exact (small_count hε hext (fun t ht hL => (hm (cut t ht hL).1.le).elim)).weaken

theorem main_of_panels :
    {Γ | Orbit ε a b c Γ}.encard ≤ totalOrder ε a b c ∧
    totalOrder ε a b c ≤ 3 ∧ (0 ≤ c → totalOrder ε a b c ≤ 2) :=
  ⟨orbit_le_total ε a b c,(general_count hε hext hd).total,
   fun hc => (few_count hε hext hd (Classification.few_of_nonneg hε le_rfl hc)).total⟩

end
end Septic.Axis
end
