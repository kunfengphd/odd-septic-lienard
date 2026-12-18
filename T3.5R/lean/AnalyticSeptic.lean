import AnalyticAxis
import Heights

/-! Compatibility with the original seventh degree height chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.AnalyticFlow.Seventh

def tail : Tail := [(3,1)]

variable {ε a b c t s r u v : ℝ}

theorem friction_eq (ε a b c x : ℝ) :
    friction tail (ε,a,b,c) x = ε * Septic.Physical.F a b c x := by
  norm_num [tail,friction,high,Septic.Physical.F]

theorem from_realized (h : Septic.Axis.realized ε a b c t u v) :
    Graph tail ((ε,a,b,c),t) (u-v) := by
  have hr := Septic.Axis.right_iff.mpr (show ∃ q, Septic.Axis.realized ε a b c q u v from ⟨t,h⟩)
  have ht : t ∈ Septic.Axis.heights ε a b c := ⟨u,v,h⟩
  obtain ⟨x,y,l,r,e,rfl,rfl⟩ := h
  have hs : Real.sqrt (2*t) = x 0 := by
    rw [show 2*t = x 0 ^ 2 by linarith [e.peak],Real.sqrt_sq (e.positive 0 ⟨e.left,e.right⟩).le]
  have h₀ : (x 0,y 0) = (peak tail ((ε,a,b,c),t)).2 := by
    simp only [peak,friction_eq,e.turn,hs]
  have hd (j) (hj : j ∈ Icc l r) :
      HasDerivAt (fun q => (x q,y q))
        (y j - friction tail (ε,a,b,c) (x j), -x j) j := by
    rw [friction_eq]
    exact (e.ode j hj).vector
  refine ⟨Septic.Axis.heights_positive ht,l,r,y l,y r,e.left,e.right,?_,?_,by ring⟩
  · refine ⟨fun q => (x q,y q),h₀,?_,e.start,rfl,hr.top.ne',?_⟩
    · intro j hj
      rw [uIcc_of_ge e.left.le] at hj
      exact hd j ⟨hj.1,hj.2.trans e.right.le⟩
    · intro w hw
      exact e.positive _ ⟨by nlinarith [e.left,hw.2],
        (mul_nonpos_of_nonneg_of_nonpos hw.1 e.left.le).trans_lt e.right⟩
  · refine ⟨fun q => (x q,y q),h₀,?_,e.finish,rfl,(neg_pos.mp hr.bottom).ne,?_⟩
    · intro j hj
      rw [uIcc_of_le e.right.le] at hj
      exact hd j ⟨e.left.le.trans hj.1,hj.2⟩
    · intro w hw
      exact e.positive _ ⟨e.left.trans_le (mul_nonneg hw.1 e.right.le),
        by nlinarith [e.right,hw.2]⟩

theorem unpack (h : PhysicalHit tail (peak tail ((ε,a,b,c),t)) s u) :
    ∃ x y : ℝ → ℝ, x 0 = Real.sqrt (2*t) ∧ y 0 = ε * Septic.Physical.F a b c (x 0) ∧
      (∀ j ∈ uIcc 0 s, Septic.Physical.SolvesAt ε a b c x y j) ∧
      x s = 0 ∧ y s = u ∧ ∀ w ∈ Ico (0:ℝ) 1, 0 < x (w*s) := by
  obtain ⟨X,hx,hd,he,hy,_,hp⟩ := h
  simp only [peak,friction_eq] at hx hd
  refine ⟨fun j => (X j).1,fun j => (X j).2,congrArg Prod.fst hx,?_,?_,he,hy,hp⟩
  · change (X 0).2 = ε * Septic.Physical.F a b c (X 0).1
    rw [hx]
  · intro j hj
    exact Septic.Physical.solvesAt_of_vector (z := X) (hd j hj)

theorem to_realized (ht : 0 < t) (hs : s < 0) (hr : 0 < r)
    (h : PhysicalHit tail (peak tail ((ε,a,b,c),t)) s u)
    (k : PhysicalHit tail (peak tail ((ε,a,b,c),t)) r v) :
    Septic.Axis.realized ε a b c t u (-v) := by
  obtain ⟨x,y,hx,hy,hd,hz,hu,hp⟩ := unpack h
  obtain ⟨X,Y,hX,hY,hD,hZ,hv,hP⟩ := unpack k
  rw [uIcc_of_ge hs.le] at hd
  rw [uIcc_of_le hr.le] at hD
  have h₁ := hx.trans hX.symm
  have h₂ : y 0 = Y 0 := by rw [hy,h₁,hY]
  have hj := Septic.Axis.joined h₁ h₂ hd hD hs.le hr.le
  refine ⟨Septic.Axis.join x X 0,Septic.Axis.join y Y 0,s,r,
    ⟨hs,hr,hj,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simp only [Septic.Axis.join,le_refl,ite_true,hx,Real.sq_sqrt (mul_pos two_pos ht).le]
    ring
  · simpa [Septic.Axis.join] using hy
  · simp [Septic.Axis.join,hs.le,hz]
  · simp [Septic.Axis.join,hr.not_ge,hZ]
  · intro j hj'
    by_cases hle : j ≤ 0
    · have hw : j/s ∈ Ico (0:ℝ) 1 := ⟨div_nonneg_of_nonpos hle hs.le,
        (div_lt_iff_of_neg hs).mpr (by simpa using hj'.1)⟩
      simpa [Septic.Axis.join,hle,div_mul_cancel₀ _ hs.ne] using hp _ hw
    · have hw : j/r ∈ Ico (0:ℝ) 1 := ⟨div_nonneg (lt_of_not_ge hle).le hr.le,
        (div_lt_iff₀ hr).mpr (by simpa using hj'.2)⟩
      simpa [Septic.Axis.join,hle,div_mul_cancel₀ _ hr.ne'] using hP _ hw
  · simp [Septic.Axis.join,hs.le,hu]
  · simp [Septic.Axis.join,hr.not_ge,hv]

theorem domain_iff :
    ((ε,a,b,c),t) ∈ domain tail ↔ t ∈ Septic.Axis.heights ε a b c := by
  constructor
  · rintro ⟨_,ht,s,r,u,v,hs,hr,h,k,_⟩
    exact ⟨u,-v,to_realized ht hs hr h k⟩
  · intro ht
    exact ⟨_,from_realized (Septic.Axis.ends_real ht)⟩

theorem displacement_eq (ht : t ∈ Septic.Axis.heights ε a b c) :
    displacement tail ((ε,a,b,c),t) =
      Septic.Axis.topEnd ε a b c t - Septic.Axis.botEnd ε a b c t :=
  (graph_iff.mp (from_realized (Septic.Axis.ends_real ht))).2

def heightDomain : Set Data :=
  {p | p.2 ∈ Septic.Axis.heights p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2}

def difference (p : Data) :=
  Septic.Axis.topEnd p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 -
  Septic.Axis.botEnd p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2

theorem heightDomain_eq : heightDomain = domain tail := by
  ext p
  exact domain_iff.symm

theorem heightDomain_open : IsOpen heightDomain := by
  rw [heightDomain_eq]
  exact domain_open tail

/-- Joint analyticity of the displacement defined by the original endpoints. -/
theorem difference_analytic : AnalyticOnNhd ℝ difference heightDomain := by
  intro p hp
  have hn := heightDomain_open.mem_nhds hp
  rw [heightDomain_eq] at hp
  apply (displacement_analytic tail p hp).congr
  filter_upwards [hn] with q hq
  exact displacement_eq hq

end Rotor.AnalyticFlow.Seventh
