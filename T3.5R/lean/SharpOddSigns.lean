import SharpOddLive

/-! Small peaks with prescribed displacement signs. Each new coefficient
controls the sign at the origin. The previously chosen tests remain
valid by continuity of the physical endpoint functions. -/
open Set Filter Rotor.OddOrbit Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.OddSharp

def adjust (μ : Model) (a b c : ℝ) : Model := {μ with a := a, b := b, c := c}
def test (μ : Model) (t σ : ℝ) : Prop := live μ t ∧ 0 < σ * E μ t

variable {μ : Model} {a b c d t σ : ℝ}

theorem persist {A B C : ℝ → ℝ} (hA : ContinuousAt A d)
    (hB : ContinuousAt B d) (hC : ContinuousAt C d)
    (he : test (adjust μ (A d) (B d) (C d)) t σ) :
    ∀ᶠ s in 𝓝 d, test (adjust μ (A s) (B s) (C s)) t σ := by
  let γ := fun s => ((μ.ε, A s, B s, C s),t)
  have hc : ContinuousAt γ d := (continuousAt_const.prodMk
    (hA.prodMk (hB.prodMk hC))).prodMk continuousAt_const
  have hh : γ d ∈ domain μ.tail := he.1
  have hg : ContinuousAt (fun s => σ * energy μ.tail (γ s)) d :=
    continuousAt_const.mul ((energy_analytic μ.tail _ hh).continuousAt.comp hc)
  exact (hc.eventually ((domain_open μ.tail).mem_nhds hh)).and
    (hg.eventually (lt_mem_nhds he.2))

theorem signed_energy (h : live μ t) (hs : ∀ x ∈ Ioo 0 t, 0 < σ * phi μ x) :
    test μ t σ := by
  have G := h.moving.family
  have he : E μ t = (Yp μ (L μ t) t)^2/2 - (Yp μ (R μ t) t)^2/2 := by
    rw [← sub_div]
    rfl
  have H := G.peak
  have ht := h.hits.1
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr ht
  have hx' := hs x hx
  have hpeak : u μ (phi μ t) t = t := height_at_peak h.excursion
  have hs' (y : ℝ) (hy : y ∈ Ioo 0 (u μ (phi μ t) t)) :
      0 < σ * phi μ y := hs y (hpeak ▸ hy)
  have hh : x ∈ Ioo 0 (u μ (phi μ t) t) := by rw [hpeak]; exact hx
  refine ⟨h,?_⟩
  rw [he]
  rcases mul_pos_iff.mp hx' with ⟨hσ,hx⟩|⟨hσ,hx⟩
  · apply mul_pos hσ
    by_contra! hn
    obtain ⟨y,hy,hy'⟩ := loss G.graph H ⟨x,hh,hx⟩ hn
    exact (hs' y hy).not_ge (mul_nonpos_of_nonneg_of_nonpos hσ.le hy'.le)
  · apply mul_pos_of_neg_of_neg hσ
    by_contra! hn
    obtain ⟨y,hy,hy'⟩ := OddGain.gain G.graph H ⟨x,hh,hx⟩ hn
    exact (hs' y hy).not_ge (mul_nonpos_of_nonpos_of_nonneg hσ.le hy'.le)

theorem factored {l : Tail} (hl : OddRoots.High l) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ z : ℝ, OddRoots.R l z = z^3 * g z := by
  induction l with
  | nil => exact ⟨fun _ => 0,continuous_const,fun _ => (mul_zero _).symm⟩
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    have hj : 3 ≤ j := hl (j,d) (by simp)
    obtain ⟨g,hg,he⟩ := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    refine ⟨fun z => d*z^(j-3)+g z,(continuous_const.mul (continuous_id.pow _)).add hg,?_⟩
    intro z
    rw [OddRoots.R,he,show z^j = z^3*z^(j-3) by rw [← pow_add,Nat.add_sub_of_le hj]]
    ring

def shape (μ : Model) (z : ℝ) := OddRoots.R μ.tail z + μ.a*z^2 + μ.b*z + μ.c

theorem profile (μ : Model) {x : ℝ} (hx : 0 < x) :
    phi μ x = μ.ε * (Real.sqrt (2*x) * shape μ (2*x)) := by
  have hs := Real.sq_sqrt (mul_pos two_pos hx).le
  rw [phi,force_factored,show Real.sqrt (2*x)^4 = (Real.sqrt (2*x)^2)^2 by ring,hs]
  rfl

theorem small_test (h : Admissible μ) (hc : |μ.ε * μ.c| < 2) (hd : 0 < d)
    {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ)
    (hf : ∀ z, shape μ z = z^n * g z) (hσ : 0 < σ * g 0) :
    ∃ t ∈ Ioo 0 d, test μ t σ := by
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < σ * g (2*x) := by
    have hh : Continuous (fun x : ℝ => σ * g (2*x)) :=
      continuous_const.mul (hg.comp (continuous_const.mul continuous_id))
    have h₀ : 0 < σ * g (2*0) := by simpa using hσ
    exact nhdsWithin_le_nhds (hh.continuousAt.eventually (lt_mem_nhds h₀))
  obtain ⟨t,ht,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and hp)
  obtain ⟨s,hs,hs'⟩ := exists_between (show 0 < t from ht)
  refine ⟨s,(he ⟨hs,hs'⟩).1,signed_energy (live_focus h.1 hc hs) ?_⟩
  intro x hx
  have hz := mul_pos two_pos hx.1
  have hh : 0 < σ * g (2*x) := (he ⟨hx.1,hx.2.trans hs'⟩).2
  rw [profile μ hx.1,hf]
  convert! mul_pos μ.positive (mul_pos (Real.sqrt_pos.mpr hz) (mul_pos (pow_pos hz n) hh)) using 1
  ring

theorem positive_start (h : Admissible μ) (hd : 0 < d) :
    test (adjust μ 0 0 0) d 1 := by
  apply signed_energy (live_of_zero (μ := adjust μ 0 0 0) h rfl hd)
  intro x hx
  have hz := mul_pos two_pos hx.1
  have hs := (OddRoots.tail_signs h.1 h.2 μ.shape hz).2.2.2
  rw [profile _ hx.1,one_mul]
  simpa [shape,adjust] using mul_pos μ.positive (mul_pos (Real.sqrt_pos.mpr hz) hs)

theorem negative_a (h : Admissible μ) (ha : a < 0) (hd : 0 < d) :
    ∃ t ∈ Ioo 0 d, test (adjust μ a 0 0) t (-1) := by
  obtain ⟨g,hg,h₃⟩ := factored h.1
  apply small_test (μ := adjust μ a 0 0) (g := fun z => z*g z+a) h (by simp [adjust]) hd
    ((continuous_id.mul hg).add continuous_const) 2
  · intro z
    simp only [shape,adjust,h₃]
    ring
  · simpa using ha

theorem positive_b (h : Admissible μ) (a : ℝ) (hb : 0 < b) (hd : 0 < d) :
    ∃ t ∈ Ioo 0 d, test (adjust μ a b 0) t 1 := by
  obtain ⟨g,hg,h₃⟩ := factored h.1
  apply small_test (μ := adjust μ a b 0) (g := fun z => z^2*g z+a*z+b) h (by simp [adjust]) hd
    (by fun_prop) 1
  · intro z
    simp only [shape,adjust,h₃]
    ring
  · simpa using hb

theorem negative_c (h : Admissible μ) (a b : ℝ) (hc : c < 0) (hc' : |μ.ε * c| < 2)
    (hd : 0 < d) : ∃ t ∈ Ioo 0 d, test (adjust μ a b c) t (-1) := by
  have hh : Continuous (shape (adjust μ a b c)) := by
    have hr := R_continuous μ.tail
    unfold shape adjust
    fun_prop
  apply small_test (μ := adjust μ a b c) h hc' hd hh 0
  · simp
  · simpa [shape,adjust,R_zero h.1] using hc

end Rotor.OddSharp
end
