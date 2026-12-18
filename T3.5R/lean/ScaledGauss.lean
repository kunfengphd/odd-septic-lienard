import PhysicalScale
import GaussSwitch

/-!
# Gaussian curvature of the fold height defined from the physical orbit set

Directional derivatives on the physical graph are transformed using
height_normalize at nearby coefficient pairs, with fixed scaling constants.
No assertion of twice differentiability of the physical fold is assumed
silently. The quadratic second variation is an explicit hypothesis.
-/
open Set Filter Topology
noncomputable section
namespace Septic.Fold.Gauss

def HasQuadraticSecond (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, second F x y =
    second F 1 0 * x^2 + 2 * mixed F * x*y + second F 0 1 * y^2

def slopeA (a b ε : ℝ) := deriv (fun u => height ε u b) a
def slopeB (a b ε : ℝ) := deriv (height ε a) b

def physicalSecond (a b ε x y : ℝ) : ℝ :=
  deriv (deriv (fun t => height ε (a+t*x) (b+t*y))) 0

def physicalMixed (a b ε : ℝ) :=
  (physicalSecond a b ε 1 1 - physicalSecond a b ε 1 0 - physicalSecond a b ε 0 1)/2

def physicalDet (a b ε : ℝ) :=
  physicalSecond a b ε 1 0 * physicalSecond a b ε 0 1 - physicalMixed a b ε ^ 2

def physicalK (a b ε : ℝ) :=
  physicalDet a b ε / (1+(slopeA a b ε)^2+(slopeB a b ε)^2)^2

variable {a b : ℝ}

/-- The scaling factors stay fixed when taking the two derivatives. -/
theorem physical_second_scale (ε x y : ℝ) (ha : 0 < a) (hb : b < 0) :
    physicalSecond a b ε x y = (b^2/a) *
      second (normHeight (-b/a^2) (ε*(b^2/a))) (x/a) (y/(-b)) := by
  have he : (fun t => height ε (a+t*x) (b+t*y)) =
      (fun t => (b^2/a) * normHeight (-b/a^2) (ε*(b^2/a))
        (1+t*(x/a)) (-1+t*(y/(-b)))) := by
    funext t
    rw [height_normalize ε (a+t*x) (b+t*y) ha hb]
    rw [show (a+t*x)/a = 1+t*(x/a) by field_simp,
        show (b+t*y)/(-b) = -1+t*(y/(-b)) by rw [add_div,mul_div_assoc,div_neg,div_self hb.ne]]
  unfold physicalSecond second
  rw [he,deriv_const_mul_field',deriv_const_mul_field]

private theorem det_congruence (F : ℝ → ℝ → ℝ) (ha : 0 < a) (_hb : b < 0)
    (h : HasQuadraticSecond F) :
    let q := fun (x y : ℝ) => (b^2/a)*second F (x/a) (y/(-b))
    q 1 0 * q 0 1 - ((q 1 1 - q 1 0 - q 0 1)/2)^2 = (-b/a^2)^2 * detH F := by
  let q := fun (x y : ℝ) => (b^2/a)*second F (x/a) (y/(-b))
  have hxx : q 1 0 = (b^2/a)*second F 1 0*(1/a)^2 := by
    unfold q
    rw [h (1/a) (0/(-b))]
    ring
  have hyy : q 0 1 = (b^2/a)*second F 0 1*(1/(-b))^2 := by
    unfold q
    rw [h (0/a) (1/(-b))]
    ring
  have hxy : (q 1 1 - q 1 0 - q 0 1)/2 = (b^2/a)*mixed F*(1/a)*(1/(-b)) := by
    rw [hxx,hyy]
    unfold q
    rw [h (1/a) (1/(-b))]
    ring
  change q 1 0 * q 0 1 - ((q 1 1 - q 1 0 - q 0 1)/2)^2 = _
  rw [hxy,hxx,hyy]
  unfold detH
  field_simp

theorem physical_det_scale (ε : ℝ) (ha : 0 < a) (hb : b < 0)
    (hquad : HasQuadraticSecond (normHeight (-b/a^2) (ε*(b^2/a)))) :
    physicalDet a b ε = (-b/a^2)^2 * detH (normHeight (-b/a^2) (ε*(b^2/a))) := by
  unfold physicalDet physicalMixed
  simp only [physical_second_scale ε _ _ ha hb]
  exact det_congruence _ ha hb hquad

theorem physical_scale (ε : ℝ) (ha : 0 < a) (hb : b < 0)
    (hquad : HasQuadraticSecond (normHeight (-b/a^2) (ε*(b^2/a)))) :
    physicalK a b ε = (-b/a^2)^2 * detH (normHeight (-b/a^2) (ε*(b^2/a))) /
      (1+(slopeA a b ε)^2+(slopeB a b ε)^2)^2 := by
  unfold physicalK
  rw [physical_det_scale ε ha hb hquad]

/-- At p=0 normHeight is the zero convention, so the input is restricted
to the half-open interval of genuinely septic coefficients. -/
theorem physical_box_switch {δ k : ℝ}
    (ha : 0 < a) (hb : b < 0) (hp : -b / a^2 ≤ δ)
    (box : ∀ p ∈ Ioc (0 : ℝ) δ,
      detH (normHeight p 8) < 0 ∧ 0 < second (normHeight p 28) 1 0 ∧
      0 < detH (normHeight p 28))
    (hquad : ∀ ε, 0 < ε → HasQuadraticSecond (normHeight (-b/a^2) (ε*(b^2/a))))
    (hK : AnalyticOnNhd ℝ (physicalK a b) (Ioi 0))
    (hlim : Tendsto (physicalK a b) atTop (𝓝 k)) (hk : k < 0) :
    StrictConvexH (normHeight (-b/a^2) 28) ∧ TwoChanges (physicalK a b) := by
  have hp' : 0 < -b/a^2 := div_pos (neg_pos.mpr hb) (by positivity)
  have hT : 0 < b^2/a := div_pos (sq_pos_of_ne_zero hb.ne) ha
  obtain ⟨h₁,h₂,h₃⟩ := box _ ⟨hp',hp⟩
  exact ⟨convex_of_leading_det h₂ h₃, scaled_changes hp' hT (by norm_num) (by norm_num)
    h₁ h₃ (fun ε hε => physical_scale ε ha hb (hquad ε hε)) hK hlim hk⟩

#print axioms physical_second_scale
#print axioms physical_det_scale
#print axioms physical_scale
#print axioms physical_box_switch
end Septic.Fold.Gauss
end

