module
public import MainBound
public import ScaleOrbit

@[expose] public section
/-!
# From alternating test values to attained bounds
-/
open Set Filter
open scoped Topology
namespace Septic
open Physical Axis
noncomputable section
variable {ε a b c l r s t u : ℝ}

def testGap (ε a b c : ℝ) := Section.gap (topEnd ε a b c) (botEnd ε a b c)

theorem test_zero (hl : l ∈ heights ε a b c) (hlr : l < r)
    (h : testGap ε a b c l * testGap ε a b c r < 0) :
    ∃ x ∈ Ioo l r, topEnd ε a b c x ∈ returnZeros ε a b c := by
  have H := canonical_chart ε a b c
  have hs : Icc l r ⊆ heights ε a b c := fun _ hx => heights_upper hx.1 hl
  have hc : ContinuousOn (testGap ε a b c) (Icc l r) :=
    fun _ hx => (Section.gap_deriv H.upper H.lower (hs hx)).continuousAt.continuousWithinAt
  have ex : ∃ x ∈ Icc l r, testGap ε a b c x = 0 := by
    rcases mul_neg_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact intermediate_value_Icc' hlr.le hc ⟨hb.le,ha.le⟩
    · exact intermediate_value_Icc hlr.le hc ⟨ha.le,hb.le⟩
  obtain ⟨x,hx,he⟩ := ex
  have hp := hs hx
  have h₁ : l < x := hx.1.lt_of_ne (by intro e;rw [e,he,zero_mul] at h;exact lt_irrefl _ h)
  have h₂ : x < r := hx.2.lt_of_ne (by intro e;rw [← e,he,mul_zero] at h;exact lt_irrefl _ h)
  have hu := H.upper.pos x hp
  have hv := H.lower.pos x hp
  unfold testGap Section.gap at he
  have eq : botEnd ε a b c x = topEnd ε a b c x := by nlinarith
  exact ⟨x,⟨h₁,h₂⟩,zero_iff_matched.mpr ((H.cover _ _).mpr ⟨x,hp,rfl,eq⟩)⟩

theorem test_two (hl : l ∈ heights ε a b c) (hlr : l < r) (hrs : r < s)
    (h₁ : testGap ε a b c l * testGap ε a b c r < 0)
    (h₂ : testGap ε a b c r * testGap ε a b c s < 0) :
    2 ≤ {Γ | Orbit ε a b c Γ}.encard := by
  obtain ⟨x,hx,ex⟩ := test_zero hl hlr h₁
  obtain ⟨y,hy,ey⟩ := test_zero (heights_upper hlr.le hl) hrs h₂
  have H := canonical_chart ε a b c
  have lt := H.upper.strict H.interval (heights_upper hx.1.le hl)
    (heights_upper (hlr.trans hy.1).le hl) (hx.2.trans hy.1)
  let A := topEnd ε a b c
  have sub : ({A x,A y} : Set ℝ) ⊆ returnZeros ε a b c := by
    rintro _ (rfl|rfl)
    · exact ex
    · exact ey
  rw [orbit_card]
  apply le_trans _ (Set.encard_le_encard sub)
  rw [Set.encard_insert_of_notMem (show A x ∉ ({A y} : Set ℝ) from lt.ne),
    Set.encard_singleton]
  norm_num

theorem test_three (hl : l ∈ heights ε a b c) (hlr : l < r) (hrs : r < s) (hst : s < t)
    (h₁ : testGap ε a b c l * testGap ε a b c r < 0)
    (h₂ : testGap ε a b c r * testGap ε a b c s < 0)
    (h₃ : testGap ε a b c s * testGap ε a b c t < 0) :
    3 ≤ {Γ | Orbit ε a b c Γ}.encard := by
  obtain ⟨x,hx,ex⟩ := test_zero hl hlr h₁
  obtain ⟨y,hy,ey⟩ := test_zero (heights_upper hlr.le hl) hrs h₂
  obtain ⟨z,hz,ez⟩ := test_zero (heights_upper (hlr.trans hrs).le hl) hst h₃
  have H := canonical_chart ε a b c
  let A := topEnd ε a b c
  have hxy : A x < A y := H.upper.strict H.interval (heights_upper hx.1.le hl)
    (heights_upper (hlr.trans hy.1).le hl) (hx.2.trans hy.1)
  have hyz : A y < A z := H.upper.strict H.interval (heights_upper (hlr.trans hy.1).le hl)
    (heights_upper ((hlr.trans hrs).trans hz.1).le hl) (hy.2.trans hz.1)
  have sub : ({A x,A y,A z} : Set ℝ) ⊆ returnZeros ε a b c := by
    rintro _ (rfl|rfl|rfl)
    · exact ex
    · exact ey
    · exact ez
  have hn : A x ∉ ({A y,A z} : Set ℝ) := by simp [hxy.ne,(hxy.trans hyz).ne]
  rw [orbit_card]
  apply le_trans _ (Set.encard_le_encard sub)
  rw [Set.encard_insert_of_notMem hn,
    Set.encard_insert_of_notMem (show A y ∉ ({A z} : Set ℝ) from hyz.ne),Set.encard_singleton]
  norm_num

def Attained (ε a b c : ℝ) (n : ℕ) :=
  {Γ | Orbit ε a b c Γ}.encard = n ∧ totalOrder ε a b c = n ∧
    ∀ s ∈ returnZeros ε a b c, deriv (ReturnMap.displacement (nextHit ε a b c)) s ≠ 0

theorem saturated {n : ℕ} (hi : totalOrder ε a b c ≤ n)
    (lo : (n : ℕ∞) ≤ {Γ | Orbit ε a b c Γ}.encard) : Attained ε a b c n :=
  ⟨((orbit_le_total ε a b c).trans hi).antisymm lo,
   hi.antisymm (lo.trans (orbit_le_total ε a b c)),fun _ hs => simple_when_sharp hi lo hs⟩

end
end Septic
end
