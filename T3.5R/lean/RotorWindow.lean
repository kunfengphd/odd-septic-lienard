import RotorHigh
import Mathlib.Analysis.Real.Pi.Bounds

/-! Window maxima for given finite trajectories. A high-response comparison
can be invoked only if 35.2 normalized time units remain. We therefore
leave this much time after a high-response observation window. -/
open Set
noncomputable section
namespace Rotor.Trap
open Rotor.Chains

variable {a b c : ℝ} {x v w y f₁ f₂ : ℝ → ℝ} {s q T : ℝ}

/-- Follow the opposite-side returns until the leg containing q is found.
Its rectangle controls every intermediate displacement. -/
theorem upper_after_large (h : System a b c x v w y f₁ f₂ 0 T)
    (hold : Lower x v T lowerA40.hold) (hs : 0 ≤ s) (hsq : s ≤ q)
    (hq : q + 35.2 ≤ T) (start : Large x v s (-210000000)) :
    |20*x q| ≤ 44 := by
  have run (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (huq : u ≤ q) (left : q ≤ u+(n:ℝ))
      (here : Large x v u (-210000000)) : |x q| ≤ 2.2 := by
    induction n generalizing u with
    | zero =>
      rw [Nat.cast_zero,add_zero] at left
      rw [le_antisymm left huq]
      exact here.2.1
    | succ n ih =>
      have hsrc : lowerA40.hold.src = -210000000 := by rfl
      have hhi : lowerA40.hold.hi < -210000000 := by decide +kernel
      obtain ⟨t,ht,L,hop,ok⟩ := hold u hu (by linarith) (by rw [hsrc]; exact here)
      rcases le_total q t with hqt | htq
      · exact (L.rect q ⟨huq,hqt⟩).1
      have there := ok.mono hhi
      have gap := L.gap (h.restrict hu L.ord ht) (separated here there hop)
      rw [Nat.cast_succ] at left
      exact ih t (hu.trans L.ord) htq (by linarith) there
  obtain ⟨n,hn⟩ := exists_nat_gt (q-s)
  have bound := run n s hs hsq (by linarith) start
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 20)]
  linarith

theorem high_A_upper (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hw : w 0 = 0) (hy : y 0 = 0)
    (initial : ∃ s, s ≤ T ∧ Leg x v 0 s ∧ Large x v s (-188000000))
    (cmp : ∀ row ∈ lowerA40.steps, Lower x v T row)
    (hold : Lower x v T lowerA40.hold)
    (hq : 563.2 ≤ q) (ht : q+35.2 ≤ T) : |20*x q| ≤ 44 := by
  obtain ⟨u,hu,hv,hlo,hhi⟩ :=
    high_A p h hw hy initial cmp hold (z := 528) le_rfl (by linarith)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 20)] at hlo hhi
  apply upper_after_large h hold (s := u) (q := q) (by linarith [hu.1]) (by linarith [hu.2]) ht
  refine ⟨hv,by linarith,?_⟩
  norm_num
  linarith

/-- Time in seconds and absolute displacement in micrometres. -/
def amplitude (x : ℝ → ℝ) (s : ℝ) := |20*x (s*(100*Real.pi))|

def peak150 (x : ℝ → ℝ) (s : ℝ) :=
  sSup (amplitude x '' Icc s (s+0.15))

theorem peak150_attained (h : System a b c x v w y f₁ f₂ 0 T)
    (hs : 0 ≤ s) (ht : (s+0.15)*(100*Real.pi) ≤ T) :
    ∃ t ∈ Icc s (s+0.15), peak150 x s = amplitude x t ∧
      ∀ u ∈ Icc s (s+0.15), amplitude x u ≤ amplitude x t := by
  have hω : 0 < 100*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hc : ContinuousOn x (Icc 0 T) := by
    rw [← uIcc_of_le h.ord]
    exact h.acX.continuousOn
  have scale : ContinuousOn (fun u : ℝ => u*(100*Real.pi)) (Icc s (s+0.15)) := by
    fun_prop
  have sub : MapsTo (fun u : ℝ => u*(100*Real.pi)) (Icc s (s+0.15)) (Icc 0 T) := by
    intro u hu
    exact ⟨mul_nonneg (hs.trans hu.1) hω.le,(mul_le_mul_of_nonneg_right hu.2 hω.le).trans ht⟩
  have h20 : ContinuousOn (fun _ : ℝ => (20:ℝ)) (Icc s (s+0.15)) := continuousOn_const
  have ha : ContinuousOn (amplitude x) (Icc s (s+0.15)) :=
    (h20.mul (hc.comp scale sub)).abs
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show s ≤ s+0.15 by linarith)) ha
  have hg : IsGreatest (amplitude x '' Icc s (s+0.15)) (amplitude x t) := by
    refine ⟨mem_image_of_mem (amplitude x) ht',?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hm hu
  exact ⟨t,ht',hg.csSup_eq,fun _ hu => hm hu⟩

theorem window_times (hs : 5 ≤ s) :
    1232 ≤ s*(100*Real.pi) ∧ s*(100*Real.pi)+35.2 ≤ (s+0.15)*(100*Real.pi) := by
  have hω : 0 < 100*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have he := mul_le_mul_of_nonneg_right hs hω.le
  constructor <;> linarith [Real.pi_gt_three]

/-- The 150 ms maximum uses a finite trajectory extending past the window.
The extra 35.2 is in normalized units, about 112 ms. -/
theorem high_A_peak150 (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hw : w 0 = 0) (hy : y 0 = 0)
    (initial : ∃ r, r ≤ T ∧ Leg x v 0 r ∧ Large x v r (-188000000))
    (cmp : ∀ row ∈ lowerA40.steps, Lower x v T row)
    (hold : Lower x v T lowerA40.hold)
    (hs : 5 ≤ s) (ht : (s+0.15)*(100*Real.pi)+35.2 ≤ T) :
    42 ≤ peak150 x s ∧ peak150 x s ≤ 44 := by
  have hω : 0 < 100*Real.pi := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨hstart,hwidth⟩ := window_times hs
  obtain ⟨t,ht',he,hm⟩ := peak150_attained h (s := s) (by linarith) (by linarith)
  rw [he]
  constructor
  · obtain ⟨r,hr,_,hlo,_⟩ := high_A p h hw hy initial cmp hold
      (z := s*(100*Real.pi)) (by linarith) (by linarith)
    have hu : r/(100*Real.pi) ∈ Icc s (s+0.15) :=
      ⟨(le_div_iff₀ hω).mpr hr.1,(div_le_iff₀ hω).mpr (hr.2.trans hwidth)⟩
    refine le_trans ?_ (hm _ hu)
    unfold amplitude
    rw [div_mul_cancel₀ _ hω.ne']
    exact hlo
  · have hl := mul_le_mul_of_nonneg_right ht'.1 hω.le
    have hu := mul_le_mul_of_nonneg_right ht'.2 hω.le
    exact high_A_upper p h hw hy initial cmp hold (q := t*(100*Real.pi))
      (by linarith) (by linarith)

theorem low_peak150 (h : System a b c x v w y f₁ f₂ 0 T)
    (hs : 5 ≤ s) (ht : (s+0.15)*(100*Real.pi) ≤ T)
    (low : ∀ i ∈ Icc 1232 T, |20*x i| ≤ 10) : peak150 x s ≤ 10 := by
  obtain ⟨t,ht',he,_⟩ := peak150_attained h (s := s) (by linarith) ht
  have hω : 0 < 100*Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [he]
  exact low _ ⟨(window_times hs).1.trans (mul_le_mul_of_nonneg_right ht'.1 hω.le),
    (mul_le_mul_of_nonneg_right ht'.2 hω.le).trans ht⟩

theorem low_A_peak150 (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hw : w 0 = 0) (hy : y 0 = 0)
    (initial : ∃ r, r ≤ T ∧ Leg x v 0 r ∧ Ended x v r 175800000)
    (cmp : ∀ row ∈ smallA40.steps, Comparison x v T row)
    (hs : 5 ≤ s) (ht : (s+0.15)*(100*Real.pi) ≤ T) : peak150 x s ≤ 10 := by
  obtain ⟨h₁,h₂⟩ := window_times hs
  exact low_peak150 h hs ht (low_A p h hw hy initial cmp (by linarith))

theorem low_B_peak150 (p : Box a b c) (h : System a b c x v w y f₁ f₂ 0 T)
    (hw : w 0 = 0) (hy : y 0 = 0)
    (initial : ∃ r, r ≤ T ∧ Leg x v 0 r ∧ Ended x v r 220000000)
    (cmp : ∀ row ∈ smallB40.steps, Comparison x v T row)
    (hs : 5 ≤ s) (ht : (s+0.15)*(100*Real.pi) ≤ T) : peak150 x s ≤ 10 := by
  obtain ⟨h₁,h₂⟩ := window_times hs
  have low := low_B p h hw hy initial cmp (by linarith)
  exact low_peak150 h hs ht fun i hi => low i ⟨by linarith [hi.1],hi.2⟩

end Rotor.Trap
end
