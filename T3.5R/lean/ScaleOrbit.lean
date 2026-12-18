module

public import OrbitZero

/-!
# Scaling the strength of the damping

Under the dilation (x,y) ↦ (q x,q y) time stays unchanged. The
coefficient of the leading monomial becomes ε when ε q⁶ = δ.
The image of each geometric orbit is transported by an injective map.
-/

@[expose] public section
open Set
namespace Septic.Scale
open Septic.Physical
noncomputable section

variable {δ ε a b c q s : ℝ} {X Y : ℝ → ℝ} {Γ : Set (ℝ × ℝ)}

def dilate (q : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (q * v.1,q * v.2)

theorem injective (hq : 0 < q) : Function.Injective (dilate q) := by
  intro v w h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  exact Prod.ext (mul_left_cancel₀ hq.ne' hx) (mul_left_cancel₀ hq.ne' hy)

theorem primitive (a b c q x : ℝ) :
    F (q^2*a) (q^4*b) (q^6*c) (q*x) = q^7 * F a b c x := by
  unfold F
  ring

theorem solution (he : ε * q^6 = δ) (h : SolvesAt δ a b c X Y s) :
    SolvesAt ε (q^2*a) (q^4*b) (q^6*c) (fun r => q * X r) (fun r => q * Y r) s := by
  constructor
  · convert! h.dx.const_mul q using 1
    rw [primitive,← he]
    ring
  · convert! h.dy.const_mul q using 1
    ring

theorem orbit (hq : 0 < q) (he : ε * q^6 = δ) (h : Orbit δ a b c Γ) :
    Orbit ε (q^2*a) (q^4*b) (q^6*c) (dilate q '' Γ) := by
  obtain ⟨x,y,T,hT,hx,hy,hode,⟨v,w,hne⟩,rfl⟩ := h
  refine ⟨fun r => q * x r,fun r => q * y r,T,hT,?_,?_,fun r => solution he (hode r),
    ⟨v,w,fun hh => hne (injective hq hh)⟩,?_⟩
  · exact fun r => congrArg (fun u => q*u) (hx r)
  · exact fun r => congrArg (fun u => q*u) (hy r)
  · ext z
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨s,rfl⟩
    · rintro ⟨s,rfl⟩
      exact ⟨_,⟨s,rfl⟩,rfl⟩

theorem orbit_le (a b c : ℝ) (hq : 0 < q) (he : ε * q^6 = δ) :
    {Γ | Orbit δ a b c Γ}.encard ≤
      {Γ | Orbit ε (q^2*a) (q^4*b) (q^6*c) Γ}.encard := by
  apply Set.encard_le_encard_of_injOn (f := fun Γ => dilate q '' Γ)
  · exact fun _ h => orbit hq he h
  · intro G _ H _ h
    exact (injective hq).image_injective h

theorem orbit_eq (a b c : ℝ) (hq : 0 < q) (he : ε * q^6 = δ) :
    {Γ | Orbit δ a b c Γ}.encard =
      {Γ | Orbit ε (q^2*a) (q^4*b) (q^6*c) Γ}.encard := by
  refine le_antisymm (orbit_le a b c hq he) ?_
  have he' : δ * (q⁻¹)^6 = ε := by rw [← he]; field_simp
  have h := orbit_le (q^2*a) (q^4*b) (q^6*c) (inv_pos.mpr hq) he'
  have eqn (x : ℝ) (n : ℕ) : (q⁻¹)^n * (q^n * x) = x := by
    rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hq.ne')]
  rwa [eqn a 2,eqn b 4,eqn c 6] at h

theorem factor (hδ : 0 < δ) (hε : 0 < ε) : ∃ q > 0, ε * q^6 = δ := by
  have h : 0 < δ / ε := div_pos hδ hε
  let v := max 1 (δ / ε)
  have hv : 1 ≤ v := le_max_left _ _
  have hv' : δ / ε ≤ v^6 := by
    calc
      δ / ε ≤ v := le_max_right _ _
      _ = v^1 := (pow_one _).symm
      _ ≤ v^6 := pow_le_pow_right₀ hv (by norm_num)
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (zero_le_one.trans hv)
    (show ContinuousOn (fun q : ℝ => q^6) (Icc 0 v) by fun_prop)
    (show δ / ε ∈ Icc ((0:ℝ)^6) (v^6) from ⟨by simpa using h.le,hv'⟩)
  change q^6 = δ / ε at he
  have hp : 0 < q := hq.1.lt_of_ne (by
    intro h0
    rw [← h0,zero_pow (by decide : (6:ℕ) ≠ 0)] at he
    exact h.ne he)
  exact ⟨q,hp,by rw [he,mul_div_cancel₀ _ hε.ne']⟩

/-- A single coefficient triple at one positive strength gives an
equally large family for every prescribed positive strength. -/
theorem transfer (a b c : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A B C : ℝ, (0 ≤ C ↔ 0 ≤ c) ∧ (0 < C ↔ 0 < c) ∧
      {Γ | Orbit ε A B C Γ}.encard = {Γ | Orbit δ a b c Γ}.encard := by
  obtain ⟨q,hq,he⟩ := factor hδ hε
  exact ⟨q^2*a,q^4*b,q^6*c, mul_nonneg_iff_of_pos_left (pow_pos hq 6),
    mul_pos_iff_of_pos_left (pow_pos hq 6),(orbit_eq a b c hq he).symm⟩

theorem transfer_one (a b c : ℝ) (hε : 0 < ε) :
    ∃ A B C : ℝ, (0 ≤ C ↔ 0 ≤ c) ∧ (0 < C ↔ 0 < c) ∧
      {Γ | Orbit ε A B C Γ}.encard = {Γ | Orbit 1 a b c Γ}.encard :=
  transfer a b c one_pos hε


end
end Septic.Scale
end
