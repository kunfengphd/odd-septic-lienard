import DFamily
import DClassification
import SharpOddAttain

/-! Appendix D1 and sharpness, stated solely in terms of the original
coefficients. All minima are attained on the closed nonnegative axis. -/
open Set Rotor.AnalyticFlow
open scoped ENat
noncomputable section
namespace Rotor.DGlobal
open OddOrbit OddRotate

def domain (μ : Model) (B : ℝ) :=
  ∀ b, (∃ C, Fold (vary (row μ b)) C) ↔ b < B

structure Frontier (μ : Model) (B : ℝ) : Prop where
  exactDomain : domain μ B
  nonnegative : 0 ≤ μ.a → B = 0
  negative : μ.a < 0 → 0 < B ∧ boundAt (HB μ) B ∧ Diagram (base μ) B
  active : ∀ b < B, ∃! C, Diagram (vary (row μ b)) C ∧ boundAt (HC (row μ b)) C
  inactive : ∀ b ≥ B, ∀ c > 0, noneAt (vary (row μ b) c)

variable {μ : Model} {b B B' : ℝ}

theorem coeff.criterion (h : coeff μ) (b : ℝ) :
    (∃ C, Fold (vary (DGlobal.row μ b)) C) ↔ ∃ t, neg (base μ) (b,t) :=
  (h.row b).cSweep.fold_iff

theorem coeff.frontier (h : coeff μ) (hf : domain μ B)
    (hp : 0 ≤ μ.a → B = 0) (hn : μ.a < 0 → Fold (base μ) B) : Frontier μ B := by
  refine ⟨hf,hp,?_,?_,?_⟩
  · intro ha
    have hh := hn ha
    exact ⟨hh.1,h.profileB.strict μ.positive (formB h.adm) h.bSweep hh,h.bSweep.diagram hh⟩
  · intro b hb
    obtain ⟨C,hC⟩ := (hf b).mpr hb
    have g := h.row b
    exact ⟨C,⟨g.cSweep.diagram hC,g.profileC.strict μ.positive (formC _) g.cSweep hC⟩,
      fun _ hd => g.cSweep.unique hC hd.1.fold⟩
  · intro b hb c hc
    exact (h.row b).cSweep.no_fold (mt (hf b).mp hb.not_gt) hc

theorem domain.unique (h : domain μ B) (h' : domain μ B') : B' = B := by
  have he (b : ℝ) := (h' b).symm.trans (h b)
  exact le_antisymm (le_of_not_gt (fun e => (lt_irrefl B) ((he B).mp e)))
    (le_of_not_gt (fun e => (lt_irrefl B') ((he B').mpr e)))

theorem coeff.exists_frontier (h : coeff μ) : ∃! B, Frontier μ B := by
  suffices ∃ B, Frontier μ B by
    obtain ⟨q,hq⟩ := this
    exact ⟨q,hq,fun _ hv => hq.exactDomain.unique hv.exactDomain⟩
  rcases le_or_gt 0 μ.a with ha|ha
  · refine ⟨0,h.frontier ?_ (fun _ => rfl) (fun hh => (ha.not_gt hh).elim)⟩
    intro b
    rw [h.criterion b]
    exact ⟨fun e => lt_of_not_ge fun hb => orthant h.adm ha hb e,negative_b h.adm⟩
  obtain ⟨q,hq⟩ := h.bSweep.fold_iff.mpr (negative_a h.adm ha)
  refine ⟨q,h.frontier ?_ (fun hh => (hh.not_gt ha).elim) (fun _ => hq)⟩
  intro b
  rw [h.criterion b]
  rcases lt_or_ge b 0 with hb|hb
  · exact iff_of_true (negative_b h.adm hb) (hb.trans hq.1)
  exact h.bSweep.neg_iff hq hb

/-- No global flow, existence of a fold, asymptotic displacement,
transversality or attainment hypothesis is supplied by the caller. -/
theorem global_diagram {l : Tail} {N : ℕ} {d ε : ℝ}
    (hN : 3 ≤ N) (hd : d ≠ 0) (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N)
    (hε : 0 < ε)
    (hs : ∀ z > 0, 0 ≤ deriv (deriv (deriv (transformed ((N,d)::l)))) z) :
    let M := fun a b c => fromCoefficients ((N,d)::l) ε a b c hε hs
    (∀ a, ∃! B, Frontier (M a 0 0) B) ∧
    (∀ a b c, (∀ Γ, IsLimitCycle (M a b c) Γ ↔ Orbit (M a b c) Γ) ∧
       (cycleMarks (M a b c)).encard ≤ (if c < 0 then 3 else 2)) ∧
    (∀ δ > 0, ∃ a ∈ Ioo (-δ) 0, ∃ b ∈ Ioo 0 δ, ∃ c ∈ Ioo (-δ) 0,
       OddSharp.Realizes (M a b c) δ) := by
  let M := fun a b c => fromCoefficients ((N,d)::l) ε a b c hε hs
  have h (a b c : ℝ) : coeff (M a b c) := ⟨N,d,l,rfl,hN,hd,hl⟩
  refine ⟨fun a => (h a 0 0).exists_frontier,?_,fun _ hδ =>
    OddSharp.sharp_three hN hd hl hε hs hδ⟩
  intro a b c
  have H := (h a b c).adm
  exact ⟨fun _ => H.limit_cycle,H.cycles⟩

end Rotor.DGlobal
end
