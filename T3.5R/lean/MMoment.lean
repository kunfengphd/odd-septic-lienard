import MMomentRayleigh

/-! Appendix D2. For derivatives supplied only through order N, use
the infinite moment extension in extend_integrals. Its entries above
N are defined by integration and need not be coefficient derivatives. -/
open Set Matrix
open scoped Matrix
noncomputable section
namespace Rotor.MMoment

structure Conclusions (T : ℝ) (m : ℕ → ℝ) : Prop where
  normalize : m 0 = 1
  positive : ∀ j, 0 < m j
  hankel_pos : ∀ r q, (hankel m r q).PosDef
  localizing_pos : ∀ r q, (hankel (slack T m) r q).PosDef
  greatest : ∀ q, IsGreatest (quotients m q) (maximum m q)
  bound : ∀ q, maximum m q < T
  mono : Monotone (maximum m)
  last : m 2 / m 1 < m 3 / m 2 ∧ m 3 / m 2 ≤ maximum m 1 ∧ maximum m 1 < T

theorem as_matrix (m : ℕ → ℝ) (r : ℕ) {q : ℕ} (u : Vec q) :
    form m r u = u ⬝ᵥ (hankel m r q *ᵥ u) := by
  simp only [dotProduct,mulVec,hankel,Matrix.of_apply,form,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Positive.conclusions {T : ℝ} {m : ℕ → ℝ} (h : Positive T m) : Conclusions T m :=
  ⟨h.normalize,h.entry_pos,fun r q => form_posDef (h.direct r q),
    fun r q => form_posDef (h.bounded r q),h.greatest,h.max_lt,h.max_mono,h.last⟩

theorem from_integrals {a b T : ℝ} {w Z : ℝ → ℝ} (hab : a < b)
    (hw : ContinuousOn w (Icc a b)) (hz : ContinuousOn Z (Icc a b))
    (hwpos : ∀ s ∈ Ioo a b, 0 < w s) (hzpos : ∀ s ∈ Ioo a b, Z s ∈ Ioc 0 T) :
    Conclusions T (fun j : ℕ =>
      (∫ s in a..b, w s * Z s ^ j) / (∫ s in a..b, w s) / (2*(j:ℝ)+1)) :=
  (show ArcData a b T w Z from ⟨hab,hw,hz,hwpos,hzpos⟩).positive.conclusions

theorem extend_integrals {a b T : ℝ} {w Z : ℝ → ℝ} {N : ℕ} {m : ℕ → ℝ}
    (h : ArcData a b T w Z) (he : ∀ j ≤ N, m j = data a b w Z j) :
    ∃ M : ℕ → ℝ, (∀ j ≤ N, m j = M j) ∧ Conclusions T M :=
  ⟨data a b w Z,he,h.positive.conclusions⟩

end Rotor.MMoment
