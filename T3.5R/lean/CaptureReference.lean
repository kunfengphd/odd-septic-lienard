import CaptureBound
import CaptureEvent

/-! The only arc data used in the transport proof are the squared-speed law
on the reference interval, endpoints, strict interior positivity on the
lower arc, and the physically scaled crossing speed for the first leg. -/
open Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Rotor.Trap
open Rotor.Chains

variable {s t l r a b c B : ℝ} {x p u P : ℝ → ℝ} {row : Arc} {n : ℤ}

structure Up (B : ℝ) (P : ℝ → ℝ) (l r : ℝ) : Prop where
  profile : Profile (corner B (-0.01)) P 0.007 l r
  left : l < -0.007
  right : 0.007 < r
  stop : P r = 0

structure Down (B : ℝ) (P : ℝ → ℝ) (l r : ℝ) : Prop where
  profile : Profile (corner B 0.01) P (-0.007) l r
  left : l ≤ -0.5
  right : 0.5 ≤ r
  initial : P l = 0
  positive : ∀ q ∈ Ioo l r, 0 < P q

theorem Outer.up (H : Outer B P r) : Up B P (-2.2) r :=
  ⟨H.profile,by norm_num,H.above,H.stop⟩

theorem Scalar.low_stop (h : Scalar a b c x p u s t) (par : Calibration a b c B)
    (H : Up B P l r) (E : Excursion x p s t) (start : x s ≤ 0)
    (hl : l ≤ x s) (hk : p s ≤ P (x s)) (bound : 100000000*r ≤ (n:ℝ)) :
    Ended x p t n := by
  rcases E.event with he | rest
  · exact Or.inl he
  have h₁ := h.endpoint par H.profile H.stop E.interior E.orient hl
    (by linarith [H.right]) hk
  have h₂ := h.rest_bound E.strict E.orient rest
  exact Or.inr ⟨rest,(mul_le_mul_of_nonneg_left
    (show |x t| ≤ r by rw [abs_le]; exact ⟨by linarith [H.right],h₁⟩)
    (by norm_num : (0:ℝ) ≤ 100000000)).trans bound⟩

theorem Calibration.high_corner (par : Calibration a b c B) :
    Box (-6.890625+0.01) (B+0.01) (0.05+0.01) := by
  rcases par.nom with rfl | rfl <;> constructor <;> norm_num

/-! The lower reference cannot enter the small invariant set:
on [-1/2,1/2] its squared radius is nonincreasing. -/
theorem Down.exclusion (H : Down B P l r) (par : Calibration a b c B)
    {z : ℝ} (hz : z ∈ Icc (-0.5) 0.5) : 0.25 ≤ z^2 + P z^2 := by
  have sub := Icc_subset_Icc (H.left.trans hz.1) H.right
  let R := fun j : ℝ => j^2 + (P j)^2
  have ac : AbsolutelyContinuousOnInterval R z 0.5 := by
    have hc : ContDiffOn ℝ 1 R (Icc z 0.5) :=
      (contDiffOn_id.pow 2).add (H.profile.reg.mono sub)
    rw [← uIcc_of_le hz.2] at hc
    exact hc.absolutelyContinuousOnInterval
  have hr : R 0.5 ≤ R z := by
    apply Strip.barrier hz.2 ac le_rfl
    filter_upwards [volume.ae_ne z,volume.ae_ne (0.5:ℝ)] with i iz it hi _
    have hI : Icc l r ∈ 𝓝 i := Icc_mem_nhds
      ((H.left.trans hz.1).trans_lt (hi.1.lt_of_ne iz.symm))
      ((hi.2.lt_of_ne it).trans_le H.right)
    have hd := (H.profile.law _ (sub hi)).hasDerivAt hI
    have hD : HasDerivAt R (↑(2:ℕ)*i^(2-1)*1+
        2*(-i-corner B 0.01 i*P i+(-0.007))) i := ((hasDerivAt_id' i).pow 2).add hd
    rw [hD.deriv]
    have b₁ := hz.1.trans hi.1
    have b₂ := hi.2
    have hx : i^2 ≤ 0.26 := by nlinarith
    have hh : 0 ≤ corner B 0.01 i := (Strip.bounds par.high_corner hx).2.1
    norm_num
    linarith only [mul_nonneg hh (H.profile.nonneg _ (sub hi))]
  dsimp only [R] at hr
  linarith only [hr,sq_nonneg (P 0.5)]

def LowerStart (x p P : ℝ → ℝ) (s l : ℝ) :=
  x s ≤ l ∨ (x s = 0 ∧ P 0 ≤ p s)

theorem Scalar.from_lower (h : Scalar a b c x p u s t) (par : Calibration a b c B)
    (H : Down B P l r) (orient : ∀ i ∈ Icc s t, 0 ≤ p i)
    (start : LowerStart x p P s l) (he : x t ∈ Icc l r) : P (x t) ≤ p t := by
  rcases start with hs | ⟨hs,hp⟩
  · obtain ⟨z,⟨sz,zt⟩,hz⟩ := intermediate_value_Icc h.ord h.xcont
      (show l ∈ Icc (x s) (x t) from ⟨hs,he.1⟩)
    apply (h.restrict sz zt le_rfl).lower par H.profile
      (fun j hj => orient _ (Icc_subset_Icc sz le_rfl hj)) hz.ge he.2
    rw [hz,H.initial]
    exact orient _ ⟨sz,zt⟩
  exact h.lower par H.profile orient (by linarith [H.left]) he.2 (by rw [hs]; exact hp)

theorem Scalar.high_stop (h : Scalar a b c x p u s t) (par : Calibration a b c B)
    (H : Down B P l r) (E : Excursion x p s t)
    (start : LowerStart x p P s l) : p t = 0 ∧ r ≤ x t := by
  have hs : p t = 0 := by
    rcases E.event with he | rest
    · have hx : x t ∈ Icc (-0.5) 0.5 := by
        constructor <;> nlinarith [sq_nonneg (p t),sq_nonneg (x t-0.5),sq_nonneg (x t+0.5)]
      have hp := h.from_lower par H E.orient start (Icc_subset_Icc H.left H.right hx)
      have hn := H.profile.nonneg _ (Icc_subset_Icc H.left H.right hx)
      linarith only [he,H.exclusion par hx,pow_le_pow_left₀ hn hp 2]
    exact rest
  refine ⟨hs,?_⟩
  by_contra! ht
  have hl : l < x t := by linarith [H.left,h.rest_bound E.strict E.orient hs]
  have hp := h.from_lower par H E.orient start ⟨hl.le,ht.le⟩
  exact (H.positive _ ⟨hl,ht⟩).not_ge (hp.trans hs.le)

end Rotor.Trap
end
