import DCoercive
import SharpOddB

/-! The abstract comparison applies both to the linear parameter and
to the cubic parameter on the plane c=0. -/
open Set Filter Rotor.AnalyticFlow
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit OddRotate

def row (μ : Model) (b : ℝ) := DBeam.varyB μ b
def base (μ : Model) (b : ℝ) := vary (row μ b) 0

variable {μ : Model} {a b c : ℝ}

theorem coeff.row (h : coeff μ) (b : ℝ) : coeff (DGlobal.row μ b) := h

theorem formC (μ : Model) : shaped (vary μ) μ.ε (HC μ) 1 := by
  intro p x
  rw [force_factored]
  simp only [vary,HC]
  ring

theorem formB (h : Admissible μ) : shaped (base μ) μ.ε (HB μ) 3 := by
  intro p x
  rw [force_factored]
  have hw := (evalB h.1 μ.a (x^2)).1
  change x^2 * HB μ (x^2) = _ at hw
  simp only [base,vary,row,DBeam.varyB]
  linear_combination -μ.ε*x*hw

theorem coeff.cSweep (h : coeff μ) : Sweep (vary μ) := by
  apply h.profileC.sweep μ.positive (by decide) (formC μ) (fun _ => h.adm)
    (fun _ hp => hp) rfl (fun _ _ => rfl)
  · change Continuous (fun p => (μ.ε,μ.a,μ.b,p))
    fun_prop
  · intro p t ht
    exact transverse (μ := vary μ p) ht

theorem coeff.bSweep (h : coeff μ) : Sweep (base μ) := by
  apply h.profileB.sweep μ.positive (by decide) (formB h.adm) (fun _ => h.adm)
    (fun _ _ => le_rfl) rfl (fun _ _ => rfl)
  · change Continuous (fun p : ℝ => (μ.ε,μ.a,p,(0:ℝ)))
    fun_prop
  · intro p t ht
    exact DBeam.transverseB (μ := base μ p) ht

theorem negative_b (h : Admissible μ) (hb : b < 0) :
    ∃ t, neg (base μ) (b,t) := by
  obtain ⟨g,hg,h₃⟩ := OddSharp.factored h.1
  obtain ⟨t,_,ht,he⟩ := OddSharp.small_test (μ := base μ b) (σ := -1)
    (g := fun z => z^2*g z+μ.a*z+b) h (by simp [base,vary]) zero_lt_one
    (by fun_prop) 1 (by
      intro z
      simp only [OddSharp.shape,base,vary,row,DBeam.varyB,h₃]
      ring) (by simpa using hb)
  exact ⟨t,ht,by simpa using he⟩

theorem negative_a (h : Admissible μ) (ha : μ.a < 0) :
    ∃ t, neg (base μ) (0,t) := by
  obtain ⟨t,_,ht,he⟩ := OddSharp.negative_a h ha zero_lt_one
  have hn : E (OddSharp.adjust μ μ.a 0 0) t < 0 := by simpa using he
  exact ⟨t,ht,hn⟩

theorem orthant (h : Admissible μ) (ha : 0 ≤ μ.a) (hb : 0 ≤ b) :
    ¬ ∃ t, neg (base μ) (b,t) := by
  rintro ⟨t,ht,he⟩
  have hp : live (base μ b) t := ht
  have hv : OddSharp.test (base μ b) t 1 := by
    apply OddSharp.signed_energy hp
    intro x hx
    have hz := mul_pos two_pos hx.1
    have hs := (OddRoots.tail_signs h.1 h.2 μ.shape hz).2.2.2
    rw [OddSharp.profile _ hx.1,one_mul]
    simp only [OddSharp.shape,base,vary,row,DBeam.varyB]
    have hε := μ.positive
    positivity
  exact (show E (base μ b) t < 0 from he).asymm (by simpa using hv.2)

end Rotor.DGlobal
end
