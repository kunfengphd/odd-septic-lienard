module
public import SectionOrder

@[expose] public section
/-!
# An intrinsic section and periodic orbit images

The half-map is used only on the set of ordinates which actually return.
For a second application its image must lie in the same set. No chart,
parameter regularity or assumptions on the signs of the coefficients are
needed for the correspondence.
-/
open Set
namespace Septic.Physical
noncomputable section
variable {ε a b c u v : ℝ} {Γ : Set (ℝ × ℝ)}

def starts (ε a b c : ℝ) := {u | ∃ v, Right ε a b c u v}

def nextHit (ε a b c u : ℝ) := Classical.epsilon (Right ε a b c u)

theorem starts_hit (h : u ∈ starts ε a b c) : Right ε a b c u (nextHit ε a b c u) :=
  Classical.epsilon_spec h

theorem right_next : Right ε a b c u v ↔ u ∈ starts ε a b c ∧ nextHit ε a b c u = v := by
  constructor
  · intro h
    have hu : u ∈ starts ε a b c := ⟨v,h⟩
    exact ⟨hu,(starts_hit hu).single h⟩
  · rintro ⟨hu,rfl⟩
    exact starts_hit hu

theorem next_strict (ε a b c : ℝ) : StrictMonoOn (nextHit ε a b c) (starts ε a b c) :=
  fun _ hu _ hv h => (starts_hit hu).ordered (starts_hit hv) h

def returnDomain (ε a b c : ℝ) :=
  {u ∈ starts ε a b c | nextHit ε a b c u ∈ starts ε a b c}

def returnZeros (ε a b c : ℝ) :=
  {u ∈ returnDomain ε a b c | ReturnMap.displacement (nextHit ε a b c) u = 0}

theorem zero_iff_matched : u ∈ returnZeros ε a b c ↔ Right ε a b c u u := by
  rw [right_next]
  constructor
  · rintro ⟨⟨h,k⟩,e⟩
    have hx := ReturnMap.matched_on (A := id) (B := nextHit ε a b c) (t := u)
      (next_strict ε a b c) h k rfl e
    exact ⟨h,hx.symm⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨h,by rw [k];exact h⟩,by simp [ReturnMap.displacement,k]⟩

theorem Orbit.hits (p : Orbit ε a b c Γ) :
    ∃ u ∈ returnZeros ε a b c, 0 < u ∧ (0,u) ∈ Γ ∧ (0,-u) ∈ Γ ∧
      ∀ v, (0,v) ∈ Γ → v = u ∨ v = -u := by
  obtain ⟨u,hu,hp,hfix,h₁,h₂⟩ := p.crossing (fun _ _ => right_next.mp) (next_strict ε a b c)
  have h : Right ε a b c u u := right_next.mpr ⟨hu,hfix⟩
  obtain ⟨Δ,q,hΔ,_,only⟩ := h.close_section
  rw [← p.common q h₁ hΔ] at only
  exact ⟨u,zero_iff_matched.mpr h,hp,h₁,h₂,only⟩

/-- The equivalence selects the unique positive hit of each orbit. -/
theorem orbit_bijection (ε a b c : ℝ) :
    ∃ f : {Γ // Orbit ε a b c Γ} ≃ ↥(returnZeros ε a b c),
      ∀ g, (0,(f g).val) ∈ g.val ∧ ∀ v, 0 < v → (0,v) ∈ g.val → v = (f g).val := by
  have spec (g : {Γ // Orbit ε a b c Γ}) := Classical.choose_spec g.property.hits
  let F : {Γ // Orbit ε a b c Γ} → ↥(returnZeros ε a b c) :=
    fun g => ⟨Classical.choose g.property.hits,(spec g).1⟩
  have mem (g) : (0,(F g).val) ∈ g.val := (spec g).2.2.1
  have unique (g) (v : ℝ) (hv : 0 < v) (hg : (0,v) ∈ g.val) : v = (F g).val :=
    ((spec g).2.2.2.2 v hg).resolve_right
      (ne_of_gt ((neg_neg_of_pos (spec g).2.1).trans hv))
  have inj : Function.Injective F := by
    intro g k e
    exact Subtype.ext (g.property.common k.property (mem g) (by rw [e];exact mem k))
  have sur : Function.Surjective F := by
    intro s
    have h := zero_iff_matched.mp s.property
    obtain ⟨Δ,q,hq,_⟩ := h.close
    exact ⟨⟨Δ,q⟩,Subtype.ext (unique ⟨Δ,q⟩ s.val h.top hq).symm⟩
  exact ⟨Equiv.ofBijective F ⟨inj,sur⟩,fun g => ⟨mem g, unique g⟩⟩

theorem orbit_card (ε a b c : ℝ) :
    {Γ | Orbit ε a b c Γ}.encard = (returnZeros ε a b c).encard := by
  obtain ⟨f,_⟩ := orbit_bijection ε a b c
  exact Set.encard_congr f

theorem Orbit.signs (p : Orbit ε a b c Γ) (hε : 0 < ε) :
    ∃ t ∈ eligible ε a b c, 0 < t := by
  obtain ⟨u,hu,_⟩ := p.hits
  obtain ⟨f,G,_⟩ := (zero_iff_matched.mp hu).graph
  obtain ⟨z,pk,_⟩ := G.unique_peak
  exact ⟨f z,G.both_signs pk hε (by ring),pk.positive⟩

theorem no_orbit_of_sign (hε : 0 < ε) (hn : ∀ t > 0, 0 ≤ phi ε a b c t) :
    ¬ Orbit ε a b c Γ := by
  intro p
  obtain ⟨_,⟨⟨t,ht,hs⟩,_⟩,_⟩ := p.signs hε
  exact hs.not_ge (hn t ht.1)

theorem no_orbit_of_cubic (hε : 0 < ε) (hn : ∀ t > 0, 0 ≤ cubic a b c t) :
    ¬ Orbit ε a b c Γ := by
  apply no_orbit_of_sign hε
  intro t ht
  rw [phi_factor ht.le]
  exact mul_nonneg (mul_nonneg hε.le (Real.sqrt_nonneg _)) (hn t ht)

theorem no_orbit_of_coefficients (hε : 0 < ε) (hc : 0 ≤ c)
    (hab : (0 ≤ a ∧ 0 ≤ b) ∨ a^2 ≤ 4*b) : ¬ Orbit ε a b c Γ := by
  apply no_orbit_of_cubic hε
  intro t ht
  unfold cubic
  rcases hab with ⟨ha,hb⟩|h
  · positivity
  have he : 0 ≤ (2*t)^2 + a*(2*t) + b := by nlinarith [sq_nonneg (4*t+a)]
  linarith [mul_nonneg (show 0 ≤ 2*t by linarith) he]

end
end Septic.Physical
end
