module
public import WeakArc
public import Corrected
public import SharpTests

@[expose] public section
/-!
# Attainment at every positive strength

The test annuli are used only at a sufficiently small positive strength.
A dilation then preserves the number of geometric orbits and the sign
of the linear coefficient. Saturation of the multiplicity bound forces
every resulting cycle to be simple.
-/
open Set Filter
open scoped Topology
namespace Septic
open Physical Axis Energy
noncomputable section
variable {ε a b c t : ℝ}

theorem test_sign (ht : 0 < t) (hp : mean a b c (2*t) ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), t ∈ heights δ a b c ∧
      0 < mean a b c (2*t) * testGap δ a b c t := by
  obtain ⟨η,hη,d,hd,H⟩ := Energy.test (mul_pos two_pos ht) hp
  filter_upwards [Ioo_mem_nhdsGT hd,nhdsWithin_le_nhds (weak_arc a b c ht hη)] with δ hδ he
  obtain ⟨x,y,l,r,e,hu,hv⟩ := ends_real he.1
  have ha := H δ hδ x y l r (e.left.trans e.right) e.ode e.start e.finish (he.2 e)
  refine ⟨he.1,?_⟩
  unfold testGap Section.gap
  rw [← hu,← hv,neg_sq]
  linarith

theorem weak_three : ∃ δ > 0, 3 ≤ {Γ | Orbit δ (-21/4) (385/48) (-105/32) Γ}.encard := by
  have h₁ := test_sign (a := -21/4) (b := 385/48) (c := -105/32) (t := 1/4)
    (by norm_num) (by norm_num [mean])
  have h₂ := test_sign (a := -21/4) (b := 385/48) (c := -105/32) (t := 3/4)
    (by norm_num) (by norm_num [mean])
  have h₃ := test_sign (a := -21/4) (b := 385/48) (c := -105/32) (t := 5/4)
    (by norm_num) (by norm_num [mean])
  have h₄ := test_sign (a := -21/4) (b := 385/48) (c := -105/32) (t := 7/4)
    (by norm_num) (by norm_num [mean])
  obtain ⟨δ,hd,⟨ht,hp⟩,⟨_,hq⟩,⟨_,hr⟩,_,hs⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (h₁.and (h₂.and (h₃.and h₄)))).exists
  let G := testGap δ (-21/4) (385/48) (-105/32)
  norm_num [mean] at hp hq hr hs
  have p : G (1/4) < 0 := by unfold G; linarith only [hp]
  have q : 0 < G (3/4) := by unfold G; linarith only [hq]
  have r : G (5/4) < 0 := by unfold G; linarith only [hr]
  have s : 0 < G (7/4) := by unfold G; linarith only [hs]
  exact ⟨δ,hd,test_three (r := 3/4) (s := 5/4) (t := 7/4) ht (by norm_num)
    (by norm_num) (by norm_num) (mul_neg_of_neg_of_pos p q)
    (mul_neg_of_pos_of_neg q r) (mul_neg_of_neg_of_pos r s)⟩

theorem weak_two : ∃ δ > 0, 2 ≤ {Γ | Orbit δ (-7/4) (-35/48) (35/32) Γ}.encard := by
  have h₁ := test_sign (a := -7/4) (b := -35/48) (c := 35/32) (t := 1/4)
    (by norm_num) (by norm_num [mean])
  have h₂ := test_sign (a := -7/4) (b := -35/48) (c := 35/32) (t := 3/4)
    (by norm_num) (by norm_num [mean])
  have h₃ := test_sign (a := -7/4) (b := -35/48) (c := 35/32) (t := 5/4)
    (by norm_num) (by norm_num [mean])
  obtain ⟨δ,hd,⟨ht,hp⟩,⟨_,hq⟩,_,hr⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (h₁.and (h₂.and h₃))).exists
  let G := testGap δ (-7/4) (-35/48) (35/32)
  norm_num [mean] at hp hq hr
  have p : 0 < G (1/4) := by unfold G; linarith only [hp]
  have q : G (3/4) < 0 := by unfold G; linarith only [hq]
  have r : 0 < G (5/4) := by unfold G; linarith only [hr]
  exact ⟨δ,hd,test_two (r := 3/4) (s := 5/4) ht (by norm_num) (by norm_num)
    (mul_neg_of_pos_of_neg p q) (mul_neg_of_neg_of_pos q r)⟩

theorem attain_three (hε : 0 < ε) : ∃ a b c, c < 0 ∧ Attained ε a b c 3 := by
  obtain ⟨δ,hd,h⟩ := weak_three
  obtain ⟨a,b,c,hc,_,he⟩ := Scale.transfer (-21/4) (385/48) (-105/32) hd hε
  have hn : c < 0 := lt_of_not_ge (fun h' => (by norm_num : ¬(0:ℝ) ≤ -105/32) (hc.mp h'))
  exact ⟨a,b,c,hn,saturated (n := 3) (by simpa using (upper_three a b c hε).total)
    (by rw [he];simpa using h)⟩

theorem attain_two (hε : 0 < ε) : ∃ a b c, 0 < c ∧ Attained ε a b c 2 := by
  obtain ⟨δ,hd,h⟩ := weak_two
  obtain ⟨a,b,c,_,hc,he⟩ := Scale.transfer (-7/4) (-35/48) (35/32) hd hε
  have hn : 0 < c := hc.mpr (by norm_num)
  exact ⟨a,b,c,hn,saturated (n := 2) (by simpa using (upper_two a b hε hn.le).total)
    (by rw [he];simpa using h)⟩

/-- The two upper bounds and their sharpness for each prescribed strength. -/
theorem main_theorem (ε : ℝ) (hε : 0 < ε) :
    (∀ a b c : ℝ, {Γ | Orbit ε a b c Γ}.encard ≤ totalOrder ε a b c ∧
      totalOrder ε a b c ≤ 3 ∧ (0 ≤ c → totalOrder ε a b c ≤ 2)) ∧
    (∃ a b c, c < 0 ∧ Attained ε a b c 3) ∧
    (∃ a b c, 0 < c ∧ Attained ε a b c 2) :=
  ⟨fun a b c => upper_bounds a b c hε,attain_three hε,attain_two hε⟩

end
end Septic
end
