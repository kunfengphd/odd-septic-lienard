import SharpOddTests
import OddTwo

/-! Sharpness with fixed high tail and fixed positive strength. The
argument uses four alternating tests within the requested peak window.
Each geometric image has analytic multiplicity one. -/
open Set Rotor.OddOrbit
open scoped ENat Topology
noncomputable section
namespace Rotor.OddSharp

variable {μ : Model} {d i j k : ℝ}

def Realizes (μ : Model) (d : ℝ) : Prop :=
  {Γ | IsLimitCycle μ Γ}.encard = 3 ∧ (cycleMarks μ).encard = 3 ∧
  ∀ Γ, Orbit μ Γ → multiplicity μ Γ = 1 ∧
    ∃ t ∈ Ioo 0 d, live μ t ∧ E μ t = 0 ∧ α μ t = sectionPoint Γ

theorem saturated (h : Admissible μ)
    (lo : 3 ≤ {Γ | Orbit μ Γ}.encard) :
    {Γ | IsLimitCycle μ Γ}.encard = 3 ∧ (cycleMarks μ).encard = 3 ∧
    ∀ Γ, Orbit μ Γ → multiplicity μ Γ = 1 := by
  have hb := h.cycles.trans (cap_le _)
  have ha := distinct_cycles μ
  have he := (ha.trans hb).antisymm lo
  have h₁ := hb.antisymm (lo.trans ha)
  have hr : {Γ | IsLimitCycle μ Γ} = {Γ | Orbit μ Γ} := Set.ext fun _ => h.limit_cycle
  rw [hr]
  refine ⟨he,h₁,?_⟩
  let ι : Set (ℝ × ℝ) → Set (ℝ × ℝ) × ℕ := fun Γ => (Γ,0)
  have hi : Function.Injective ι := fun _ _ e => (Prod.mk.inj e).1
  have hs : ι '' {Γ | Orbit μ Γ} ⊆ cycleMarks μ := by
    rintro _ ⟨Γ,hΓ,rfl⟩
    exact zeroth_mark hΓ
  have hf := h.finite_orbits.image ι
  have hm := hf.eq_of_subset_of_encard_le hs
    (show (cycleMarks μ).encard ≤ (ι '' {Γ | Orbit μ Γ}).encard by
      rw [hi.encard_image,he,h₁])
  intro Γ hΓ
  apply le_antisymm _ (by simpa using Order.add_one_le_of_lt hΓ.positive_order)
  by_contra! bad
  have hh : (Γ,(1:ℕ)) ∈ cycleMarks μ := ⟨hΓ,by simpa using bad⟩
  rw [← hm] at hh
  obtain ⟨_,_,eq⟩ := hh
  exact Nat.zero_ne_one (Prod.mk.inj eq).2

theorem realize_of_three (h : Admissible μ)
    (hi : 0 < i) (hij : i < j) (hjk : j < k) (hk : k < d)
    (li : live μ i) (ei : E μ i = 0) (lj : live μ j) (ej : E μ j = 0)
    (lk : live μ k) (ek : E μ k = 0) : Realizes μ d := by
  have hu := α_strict μ li lj hij
  have hv := α_strict μ lj lk hjk
  let S := ({α μ i,α μ j,α μ k} : Set ℝ)
  have hs : S ⊆ returnZeros μ := by
    rintro _ (rfl|rfl|rfl)
    · exact li.return_zero_of_energy ei
    · exact lj.return_zero_of_energy ej
    · exact lk.return_zero_of_energy ek
  have hn : α μ i ∉ ({α μ j,α μ k} : Set ℝ) := by simp [hu.ne,(hu.trans hv).ne]
  have he : S.encard = 3 := by
    unfold S
    rw [encard_insert_of_notMem hn,encard_pair hv.ne]
    norm_num
  have hle := (distinct_cycles μ).trans (h.cycles.trans (cap_le _))
  rw [orbit_card] at hle
  have hf : S.Finite := ((finite_singleton (α μ k)).insert (α μ j)).insert (α μ i)
  have H := hf.eq_of_subset_of_encard_le hs (hle.trans_eq he.symm)
  obtain ⟨h₁,h₂,h₃⟩ := saturated h (by rw [orbit_card,← H,he])
  refine ⟨h₁,h₂,fun Γ hΓ => ⟨h₃ Γ hΓ,?_⟩⟩
  have hq := hΓ.section_spec.1
  rw [← H] at hq
  rcases hq with eq|eq|eq
  · exact ⟨i,⟨hi,hij.trans (hjk.trans hk)⟩,li,ei,eq.symm⟩
  · exact ⟨j,⟨hi.trans hij,hjk.trans hk⟩,lj,ej,eq.symm⟩
  · exact ⟨k,⟨(hi.trans hij).trans hjk,hk⟩,lk,ek,eq.symm⟩

theorem attain (h : Admissible μ) (hd : 0 < d) :
    ∃ a ∈ Ioo (-d) 0, ∃ b ∈ Ioo 0 d, ∃ c ∈ Ioo (-d) 0, Realizes (adjust μ a b c) d := by
  obtain ⟨a,ha,b,hb,c,hc,r,s,t,u,hr,hrs,hst,htu,hud,hr',H⟩ := four_tests h hd
  obtain ⟨i,hi,j,hj,k,hk,li,ei,lj,ej,lk,ek⟩ := three_zeros hr' H hrs hst htu
  exact ⟨a,ha,b,hb,c,hc,realize_of_three (μ := adjust μ a b c) h
    (hr.trans hi.1) (hi.2.trans hj.1) (hj.2.trans hk.1) (hk.2.trans hud)
    li ei lj ej lk ek⟩

/-- In particular, the coefficients and all three peak heights can be
chosen arbitrarily small for the prescribed tail and strength. -/
theorem sharp_three {l : AnalyticFlow.Tail} {N : ℕ} {v ε : ℝ}
    (hN : 3 ≤ N) (hv : v ≠ 0) (hl : ∀ jd ∈ l, 3 ≤ jd.1 ∧ jd.1 < N)
    (hε : 0 < ε)
    (hs : ∀ z > 0, 0 ≤ deriv (deriv (deriv (transformed ((N,v)::l)))) z)
    (hd : 0 < d) :
    ∃ a ∈ Ioo (-d) 0, ∃ b ∈ Ioo 0 d, ∃ c ∈ Ioo (-d) 0,
      Realizes (fromCoefficients ((N,v)::l) ε a b c hε hs) d := by
  let m := fromCoefficients ((N,v)::l) ε 0 0 0 hε hs
  exact attain (admissible_cons (μ := m) rfl hN hv hl) hd

end Rotor.OddSharp
end
