import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Volterra majorants for a single normalized time step. -/

open Set
namespace Septic.Residual
noncomputable section

/-- A Volterra estimate at time t is only assumed while all earlier
state errors lie in the chosen tube. The scalar function is an error
magnitude. No global contraction estimate outside the tube is needed. -/
def InTube (x : ℝ → ℝ) (R t : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) t, x s ≤ R

theorem first_exit {x : ℝ → ℝ} {R : ℝ}
    (hx : ContinuousOn x (Icc 0 1)) (h0 : x 0 < R)
    (strict : ∀ t ∈ Icc (0:ℝ) 1, InTube x R t → x t < R) :
    ∀ t ∈ Icc (0:ℝ) 1, x t < R := by
  intro t ht
  by_contra! h
  let S := Icc (0:ℝ) 1 ∩ x ⁻¹' ({R} : Set ℝ)
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hit (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hh : R ≤ x u) :
      ∃ w ∈ S, w ≤ u := by
    have hs : Icc (0:ℝ) u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hu.2
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hu.1 (hx.mono hs)
      (show R ∈ Icc (x 0) (x u) from ⟨h0.le,hh⟩)
    exact ⟨w,⟨hs hw,hw'⟩,hw.2⟩
  obtain ⟨w,hw,_⟩ := hit t ht h
  obtain ⟨τ,hτ⟩ := hc.exists_isLeast ⟨w,hw⟩
  have hτ' : x τ = R := hτ.1.2
  have hpre : InTube x R τ := by
    intro s hs
    by_contra! hbad
    obtain ⟨v,hv,hvs⟩ := hit s ⟨hs.1,hs.2.trans hτ.1.1.2⟩ hbad.le
    have heq : s = τ := le_antisymm hs.2 ((hτ.2 hv).trans hvs)
    exact (ne_of_gt hbad) (heq ▸ hτ')
  exact (ne_of_lt (strict τ hτ.1.1 hpre)) hτ'

/-- The local defect and Lipschitz estimate on each prefix of [0,1]. -/
def LocalBound (x : ℝ → ℝ) (R k δ : ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, InTube x R t →
    ∀ M : ℝ, InTube x M t → x t ≤ δ + k*M

theorem state_bound {x : ℝ → ℝ} {R k δ : ℝ}
    (hx : ContinuousOn x (Icc 0 1)) (h0 : x 0 < R)
    (hmargin : 0 < 1-k) (hr : δ/(1-k) < R)
    (hb : LocalBound x R k δ) :
    (∀ t ∈ Icc (0:ℝ) 1, x t < R) ∧ InTube x (δ/(1-k)) 1 := by
  have all := first_exit hx h0 (fun t ht hpre => by
    have hh := (div_lt_iff₀ hmargin).mp hr
    linarith only [hh, hb t ht hpre R hpre])
  refine ⟨all, ?_⟩
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) hx
  have pre : InTube x R u := fun s hs => (all s ⟨hs.1,hs.2.trans hu.2⟩).le
  have hh := hb u hu pre (x u) (fun s hs => hmax ⟨hs.1,hs.2.trans hu.2⟩)
  intro s hs
  apply le_trans (hmax hs)
  apply (le_div_iff₀ hmargin).mpr
  linarith only [hh]

/-- A linearized step only needs a state tube; the variation is not
assumed to have been bounded before the estimate is applied. -/
theorem linear_bound {x y : ℝ → ℝ} {R k δ : ℝ}
    (hy : ContinuousOn y (Icc 0 1)) (hmargin : 0 < 1-k)
    (tube : InTube x R 1)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, InTube x R t →
      ∀ M : ℝ, InTube y M t → y t ≤ δ + k*M) :
    InTube y (δ/(1-k)) 1 := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) hy
  have hh := hb u hu (fun s hs => tube s ⟨hs.1,hs.2.trans hu.2⟩)
    (y u) (fun s hs => hmax ⟨hs.1,hs.2.trans hu.2⟩)
  intro s hs
  apply le_trans (hmax hs)
  apply (le_div_iff₀ hmargin).mpr
  linarith only [hh]

theorem product_error {u v U V a b e f : ℝ}
    (hu : |u| ≤ a) (hv : |v| ≤ b) (he : |U-u| ≤ e) (hf : |V-v| ≤ f) :
    |U*V-u*v| ≤ e*b + a*f + e*f := by
  have ha := (abs_nonneg _).trans hu
  have hp := (abs_nonneg _).trans he
  have h1 : |(U-u)*v| ≤ e*b := by
    rw [abs_mul]
    exact mul_le_mul he hv (abs_nonneg _) hp
  have h2 : |u*(V-v)| ≤ a*f := by
    rw [abs_mul]
    exact mul_le_mul hu hf (abs_nonneg _) ha
  have h3 : |(U-u)*(V-v)| ≤ e*f := by
    rw [abs_mul]
    exact mul_le_mul he hf (abs_nonneg _) hp
  rw [show U*V-u*v=(U-u)*v+u*(V-v)+(U-u)*(V-v) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- The same margin controls the state, all first variations and all
ordered pairs of second variations. The source formulas match pieces.py. -/
def first (δ k he err M₂ size U₁ : ℝ) :=
  (δ + he*err*(M₂*size + U₁))/(1-k)

def source (err M₂ M₃ a b e f g h dg dh size : ℝ) :=
  M₂*(e*b+a*f+e*f)+g*f+h*e+err*(M₃*a*b+dg*b+dh*a+M₂*size)

theorem two_orders {ι : Type*} {x : ℝ → ℝ} {y : ι → ℝ → ℝ}
    {z : ι → ι → ℝ → ℝ} {R k δ he M₂ M₃ : ℝ}
    (d size U₁ U₂ : ι → ℝ) (dd sz : ι → ι → ℝ)
    (hx : ContinuousOn x (Icc 0 1)) (h0 : x 0 < R)
    (hy : ∀ i, ContinuousOn (y i) (Icc 0 1))
    (hz : ∀ i j, ContinuousOn (z i j) (Icc 0 1))
    (hm : 0 < 1-k) (hr : δ/(1-k) < R)
    (hb : LocalBound x R k δ)
    (h1 : ∀ i t, t ∈ Icc (0:ℝ) 1 → InTube x R t →
      ∀ r u, InTube x r t → InTube (y i) u t →
        y i t ≤ (d i + he*r*(M₂*size i+U₁ i)) + k*u)
    (h2 : ∀ i j t, t ∈ Icc (0:ℝ) 1 → InTube x R t →
      ∀ r e f u, InTube x r t → InTube (y i) e t →
      InTube (y j) f t → InTube (z i j) u t →
        z i j t ≤ (dd i j + he*source r M₂ M₃ (size i) (size j)
          e f (U₁ i) (U₁ j) (U₂ i) (U₂ j) (sz i j)) + k*u) :
    let r := δ/(1-k)
    let e := fun i => first (d i) k he r M₂ (size i) (U₁ i)
    InTube x r 1 ∧ (∀ i, InTube (y i) (e i) 1) ∧
      ∀ i j, InTube (z i j) ((dd i j + he*source r M₂ M₃ (size i) (size j)
        (e i) (e j) (U₁ i) (U₁ j) (U₂ i) (U₂ j) (sz i j))/(1-k)) 1 := by
  intro r e
  obtain ⟨hR,hx'⟩ := state_bound hx h0 hm hr hb
  have tube : InTube x R 1 := fun t ht => (hR t ht).le
  have cut {f : ℝ → ℝ} {a t : ℝ} (hf : InTube f a 1)
      (ht : t ∈ Icc (0:ℝ) 1) : InTube f a t :=
    fun s hs => hf s ⟨hs.1,hs.2.trans ht.2⟩
  have hfirst (i : ι) : InTube (y i) (e i) 1 := by
    apply linear_bound (hy i) hm tube
    intro t ht H u hu
    exact h1 i t ht H r u (cut hx' ht) hu
  refine ⟨hx',hfirst,?_⟩
  intro i j
  apply linear_bound (hz i j) hm tube
  intro t ht H u hu
  exact h2 i j t ht H r (e i) (e j) u (cut hx' ht)
    (cut (hfirst i) ht) (cut (hfirst j) ht) hu

end
end Septic.Residual
#print axioms Septic.Residual.first_exit
#print axioms Septic.Residual.state_bound
#print axioms Septic.Residual.linear_bound
#print axioms Septic.Residual.product_error
#print axioms Septic.Residual.two_orders

