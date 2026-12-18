import BasinClosed
import BasinUp

/-! Limits of genuine successive half returns. The lower edge of the
domain is allowed to be positive. The endpoint is never filled in by
assigning the return map an arbitrary value. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {u v w p : ℝ}

def visits (μ : Model) (u : ℝ) (j : ℕ) := (nextHit μ)^[j] u
def Ends (μ : Model) (u : ℝ) :=
  ∃ n : ℕ, visits μ u n ∉ starts μ ∧ ∀ k < n, visits μ u k ∈ starts μ
def Keeps (μ : Model) (u p : ℝ) :=
  (∀ n : ℕ, visits μ u n ∈ starts μ) ∧ Tendsto (visits μ u) atTop (𝓝 p)

theorem visits_succ (μ : Model) (u : ℝ) (n : ℕ) :
    visits μ u (n+1) = nextHit μ (visits μ u n) := Function.iterate_succ_apply' _ _ _

theorem visits_split (μ : Model) (u : ℝ) :
    Ends μ u ∨ ∀ n, visits μ u n ∈ starts μ := by
  classical
  by_cases h : ∃ n, visits μ u n ∉ starts μ
  · exact Or.inl ⟨Nat.find h,Nat.find_spec h,fun _ hk => not_not.mp (Nat.find_min h hk)⟩
  exact Or.inr (not_exists_not.mp h)

theorem pos_start (h : u ∈ starts μ) : 0 < u :=
  (right_next.mpr ⟨h,rfl⟩).top

theorem fixed_limit (_h : ∀ n, visits μ u n ∈ starts μ) (hp : p ∈ starts μ)
    (ht : Tendsto (visits μ u) atTop (𝓝 p)) : p ∈ returnZeros μ := by
  have ht' : Tendsto (fun i => nextHit μ (visits μ u i)) atTop (𝓝 p) := by
    simpa only [Function.comp_def,visits_succ] using ht.comp (tendsto_add_atTop_nat 1)
  exact zero_iff_matched.mpr (right_next.mpr ⟨hp,
    tendsto_nhds_unique ((next_analytic hp).continuousAt.tendsto.comp ht) ht'⟩)

theorem decreasing_closed (h : coeff μ) (hc : 0 < μ.c)
    (hw : ∀ n, visits μ u n ∈ starts μ) (hm : Antitone (visits μ u))
    (ht : Tendsto (visits μ u) atTop (𝓝 p)) (hp : 0 < p) : p ∈ starts μ := by
  have hy (i : ℕ) := Right.iff_live.mp (right_next.mpr ⟨hw i,rfl⟩)
  choose y hl hu hv using hy
  change ∀ i, α μ (y i) = visits μ u i at hu
  change ∀ i, β μ (y i) = nextHit μ (visits μ u i) at hv
  have hm' : Antitone y := by
    intro i j hij
    apply (α_strict μ).le_iff_le (hl j) (hl i) |>.mp
    rw [hu,hu]
    exact hm hij
  have hb : BddBelow (range y) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (hl i).hits.1.le
  have hv' (n : ℕ) : p ≤ β μ (y n) := by
    rw [hv,← visits_succ]
    exact le_of_tendsto ht ((eventually_ge_atTop (n+1)).mono fun _ h' => hm h')
  have hl' := tendsto_atTop_ciInf hm' hb
  have hg := positive_peak_limit h hc hl hl' hp hv'
  have he : α μ (⨅ n, y n) = p := tendsto_nhds_unique
    (hg.α_analytic.continuousAt.tendsto.comp hl') (ht.congr (fun i => (hu i).symm))
  exact he ▸ hg.start

theorem falling (h : coeff μ) (hc : 0 < μ.c)
    (hw : ∀ n, visits μ u n ∈ starts μ) (he : nextHit μ u < u) :
    ∃ p, Keeps μ u p ∧ 0 ≤ p ∧ p < u ∧ (p = 0 ∨ p ∈ returnZeros μ) := by
  have down (n : ℕ) : visits μ u (n+1) < visits μ u n := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [visits_succ μ u (n+1)]
      exact (next_strict μ (hw _) (hw _) ih).trans_eq (visits_succ μ u n).symm
  have hm := antitone_nat_of_succ_le fun n => (down n).le
  have hb : BddBelow (range (visits μ u)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (pos_start (hw i)).le
  have ht := tendsto_atTop_ciInf hm hb
  have hn := ge_of_tendsto ht (Eventually.of_forall fun n => (pos_start (hw n)).le)
  refine ⟨_,⟨hw,ht⟩,hn,(ciInf_le hb 1).trans_lt he,?_⟩
  exact hn.eq_or_lt.imp Eq.symm (fun hp =>
    fixed_limit hw (decreasing_closed h hc hw hm ht hp) ht)

theorem rising (h : coeff μ) (hc : 0 < μ.c) (hu : u ∈ starts μ)
    (he : u < nextHit μ u) (hp : p ∈ returnZeros μ) (hup : u < p) :
    ∃ z, Keeps μ u z ∧ u < z ∧ z ≤ p ∧ z ∈ returnZeros μ := by
  have hz := right_next.mp (zero_iff_matched.mp hp)
  have hn (n : ℕ) : visits μ u n ∈ starts μ ∧ visits μ u n < p ∧
      visits μ u n < visits μ u (n+1) := by
    induction n with
    | zero => exact ⟨hu,hup,he⟩
    | succ n ih =>
      have hw := starts_mono h hc.le ih.1 ih.2.2.le
      refine ⟨hw,?_,?_⟩
      · rw [visits_succ]
        exact (next_strict μ ih.1 hz.1 ih.2.1).trans_eq hz.2
      rw [visits_succ μ u (n+1)]
      exact (visits_succ μ u n).trans_lt (next_strict μ ih.1 hw ih.2.2)
  have hm := monotone_nat_of_le_succ fun n => (hn n).2.2.le
  have hb : BddAbove (range (visits μ u)) := by
    refine ⟨p,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (hn i).2.1.le
  have ht := tendsto_atTop_ciSup hm hb
  have hw := he.trans_le (le_ciSup hb 1)
  exact ⟨_,⟨fun i => (hn i).1,ht⟩,hw,
    le_of_tendsto ht (Eventually.of_forall fun i => (hn i).2.1.le),
    fixed_limit (fun i => (hn i).1) (starts_mono h hc.le hu hw.le) ht⟩

end Rotor.DGlobal
end
