module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Return-map multiplicities

The statements are local in the peak parameter and the section coordinate.
The half-return relation, positivity and smoothness are hypotheses. Existence
of the maps and the geometric identification of the section are external.
Only orders through three derivatives are needed to exclude a fourth root
in a selection counted with multiplicity.
-/

open Filter Set
open scoped Topology

namespace Septic.ReturnMap

noncomputable section

def displacement (R : ℝ → ℝ) (s : ℝ) : ℝ := R (R s) - s

def half (R : ℝ → ℝ) (s : ℝ) : ℝ := R s - s

structure Regular (f : ℝ → ℝ) (x : ℝ) : Prop where
  first : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t
  second : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (deriv f) t
  third : DifferentiableAt ℝ (deriv (deriv f)) x

/-- Agreement of the successive vanishing conditions, including the one
that would make a root count at least four times. -/
structure SameOrder (f : ℝ → ℝ) (x : ℝ) (g : ℝ → ℝ) (y : ℝ) : Prop where
  zero : f x = 0 ↔ g y = 0
  one : f x = 0 → (deriv f x = 0 ↔ deriv g y = 0)
  two : f x = 0 → deriv f x = 0 → (deriv (deriv f) x = 0 ↔ deriv (deriv g) y = 0)
  three : f x = 0 → deriv f x = 0 → deriv (deriv f) x = 0 →
    (deriv (deriv (deriv f)) x = 0 ↔ deriv (deriv (deriv g)) y = 0)

variable {f g h : ℝ → ℝ} {x y z : ℝ} {p q r u v w : ℝ}

theorem SameOrder.trans (a : SameOrder f x g y) (b : SameOrder g y h z) :
    SameOrder f x h z where
  zero := a.zero.trans b.zero
  one e := (a.one e).trans (b.one (a.zero.mp e))
  two e d := (a.two e d).trans (b.two (a.zero.mp e) ((a.one e).mp d))
  three e d c := (a.three e d c).trans
    (b.three (a.zero.mp e) ((a.one e).mp d) ((a.two e d).mp c))

/-- A local derivative description with specified values at x. -/
def Jet (f : ℝ → ℝ) (x p q r : ℝ) : Prop :=
  ∃ (g h : ℝ → ℝ), (∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t) ∧
    (∀ᶠ t in 𝓝 x, HasDerivAt g (h t) t) ∧ HasDerivAt h r x ∧ g x = p ∧ h x = q

theorem Regular.jet (a : Regular f x) :
    Jet f x (deriv f x) (deriv (deriv f) x) (deriv (deriv (deriv f)) x) :=
  ⟨deriv f, deriv (deriv f), a.first.mono (fun _ ht => ht.hasDerivAt),
    a.second.mono (fun _ ht => ht.hasDerivAt), a.third.hasDerivAt, rfl, rfl⟩

theorem Jet.values (a : Jet f x p q r) :
    deriv f x = p ∧ deriv (deriv f) x = q ∧ deriv (deriv (deriv f)) x = r := by
  obtain ⟨g, h, hg, hh, hr, hp, hq⟩ := a
  have eg : deriv f =ᶠ[𝓝 x] g := hg.mono fun _ ht => ht.deriv
  have eh : deriv (deriv f) =ᶠ[𝓝 x] h := eg.deriv.trans (hh.mono fun _ ht => ht.deriv)
  exact ⟨eg.eq_of_nhds.trans hp, eh.eq_of_nhds.trans hq, eh.deriv_eq.trans hr.deriv⟩

theorem Jet.congr (a : Jet f x p q r) (he : g =ᶠ[𝓝 x] f) : Jet g x p q r := by
  obtain ⟨f₁, f₂, h₁, h₂, h₃, h₄, h₅⟩ := a
  refine ⟨f₁, f₂, ?_, h₂, h₃, h₄, h₅⟩
  filter_upwards [h₁, eventually_eventually_nhds.mpr he] with t ht et
  exact ht.congr_of_eventuallyEq et

theorem jet_id (x : ℝ) : Jet id x 1 0 0 :=
  ⟨fun _ => 1, fun _ => 0, Eventually.of_forall fun t => hasDerivAt_id t,
    Eventually.of_forall fun t => hasDerivAt_const t (1 : ℝ),
    hasDerivAt_const x (0 : ℝ), rfl, rfl⟩

theorem Jet.sub (a : Jet f x p q r) (b : Jet g x u v w) :
    Jet (fun t => f t - g t) x (p - u) (q - v) (r - w) := by
  obtain ⟨f₁, f₂, a₁, a₂, a₃, rfl, rfl⟩ := a
  obtain ⟨g₁, g₂, b₁, b₂, b₃, rfl, rfl⟩ := b
  refine ⟨f₁ - g₁, f₂ - g₂, ?_, ?_, a₃.sub b₃, rfl, rfl⟩
  · filter_upwards [a₁, b₁] with t ht kt
    exact ht.sub kt
  · filter_upwards [a₂, b₂] with t ht kt
    exact ht.sub kt

theorem Jet.comp (a : Jet f (g x) p q r) (b : Jet g x u v w) :
    Jet (f ∘ g) x (p * u) (q * u ^ 2 + p * v)
      (r * u ^ 3 + 3 * q * u * v + p * w) := by
  obtain ⟨f₁, f₂, a₁, a₂, a₃, rfl, rfl⟩ := a
  obtain ⟨g₁, g₂, b₁, b₂, b₃, rfl, rfl⟩ := b
  have hc := b₁.self_of_nhds.continuousAt
  refine ⟨(f₁ ∘ g) * g₁, ((f₂ ∘ g) * g₁) * g₁ + (f₁ ∘ g) * g₂, ?_, ?_, ?_, rfl, ?_⟩
  · filter_upwards [hc.eventually a₁, b₁] with t ht kt
    exact ht.comp t kt
  · filter_upwards [hc.eventually a₂, b₁, b₂] with t ht kt lt
    exact (ht.comp t kt).mul lt
  · have k := b₁.self_of_nhds
    have l := b₂.self_of_nhds
    have m := (((a₃.comp x k).mul l).mul l).add (((a₂.self_of_nhds).comp x k).mul b₃)
    convert! m using 1
    simp only [Pi.mul_apply, Function.comp_apply]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
    ring

theorem Jet.mul (a : Jet f x p q r) (b : Jet g x u v w) :
    Jet (fun t => f t * g t) x (p * g x + f x * u)
      (q * g x + 2 * p * u + f x * v) (r * g x + 3 * q * u + 3 * p * v + f x * w) := by
  obtain ⟨f₁, f₂, a₁, a₂, a₃, rfl, rfl⟩ := a
  obtain ⟨g₁, g₂, b₁, b₂, b₃, rfl, rfl⟩ := b
  refine ⟨f₁ * g + f * g₁, (f₂ * g + f₁ * g₁) + (f₁ * g₁ + f * g₂), ?_, ?_, ?_, rfl, ?_⟩
  · filter_upwards [a₁, b₁] with t ht kt
    exact ht.mul kt
  · filter_upwards [a₁, b₁, a₂, b₂] with t ht kt lt mt
    exact (lt.mul kt).add (ht.mul mt)
  · have l := a₁.self_of_nhds
    have k := b₁.self_of_nhds
    have j := a₂.self_of_nhds
    have i := b₂.self_of_nhds
    have m := ((a₃.mul k).add (j.mul i)).add ((j.mul i).add (l.mul b₃))
    convert! m using 1
    ring
  · simp only [Pi.add_apply, Pi.mul_apply]
    ring

theorem jet_const (x c : ℝ) : Jet (fun _ => c) x 0 0 0 :=
  ⟨fun _ => 0, fun _ => 0, Eventually.of_forall fun t => hasDerivAt_const t c,
    Eventually.of_forall fun t => hasDerivAt_const t (0 : ℝ),
    hasDerivAt_const x (0 : ℝ), rfl, rfl⟩

theorem Jet.add (a : Jet f x p q r) (b : Jet g x u v w) :
    Jet (fun t => f t + g t) x (p + u) (q + v) (r + w) := by
  obtain ⟨f₁, f₂, a₁, a₂, a₃, rfl, rfl⟩ := a
  obtain ⟨g₁, g₂, b₁, b₂, b₃, rfl, rfl⟩ := b
  refine ⟨f₁ + g₁, f₂ + g₂, ?_, ?_, a₃.add b₃, rfl, rfl⟩
  · filter_upwards [a₁, b₁] with t ht kt
    exact ht.add kt
  · filter_upwards [a₂, b₂] with t ht kt
    exact ht.add kt

theorem same_of_jets (a : Jet f x p q r) (b : Jet g y u v w)
    (h₀ : f x = 0 ↔ g y = 0)
    (h₁ : f x = 0 → (p = 0 ↔ u = 0))
    (h₂ : f x = 0 → p = 0 → (q = 0 ↔ v = 0))
    (h₃ : f x = 0 → p = 0 → q = 0 → (r = 0 ↔ w = 0)) :
    SameOrder f x g y := by
  obtain ⟨ap, aq, ar⟩ := a.values
  obtain ⟨bu, bv, bw⟩ := b.values
  refine ⟨h₀, ?_, ?_, ?_⟩
  · rw [ap, bu]
    exact h₁
  · rw [aq, bv, ap]
    exact h₂
  · rw [ar, bw, aq, ap]
    exact h₃

/-- A regular change of section coordinate preserves multiplicity. -/
theorem order_comp (a : Jet f (g x) p q r) (b : Jet g x u v w)
    (hu : u ≠ 0) (he : h =ᶠ[𝓝 x] f ∘ g) : SameOrder f (g x) h x := by
  refine same_of_jets a ((a.comp b).congr he) ?_ ?_ ?_ ?_
  · rw [he.eq_of_nhds]
    rfl
  · intro _
    simp [hu]
  · intro _ hp
    simp [hp, hu]
  · intro _ hp hq
    simp [hp, hq, hu]

/-- Multiplying by a nonzero smooth factor preserves multiplicity. -/
theorem order_mul (a : Jet f x p q r) (b : Jet g x u v w)
    (hn : g x ≠ 0) (he : h =ᶠ[𝓝 x] fun t => f t * g t) : SameOrder f x h x := by
  refine same_of_jets a ((a.mul b).congr he) ?_ ?_ ?_ ?_
  · rw [he.eq_of_nhds]
    simp [hn]
  · intro hf
    simp [hf, hn]
  · intro hf hp
    simp [hf, hp, hn]
  · intro hf hp hq
    simp [hf, hp, hq, hn]

variable {A B R D : ℝ → ℝ} {t s : ℝ}

/-- An increasing half-return cannot have a nontrivial two-cycle.
The comparison is needed only at the two points in question. -/
theorem matched_on {S : Set ℝ} (hm : StrictMonoOn R S)
    (ha : A t ∈ S) (hb : B t ∈ S) (hr : R (A t) = B t)
    (hz : displacement R (A t) = 0) : A t = B t := by
  have h := sub_eq_zero.mp hz
  rw [hr] at h
  rcases lt_trichotomy (A t) (B t) with lt | eq | gt
  · exact (lt.not_ge (by simpa only [hr, h] using (hm ha hb lt).le)).elim
  · exact eq
  · exact (gt.not_ge (by simpa only [hr, h] using (hm hb ha gt).le)).elim

theorem matched_of_zero (hm : StrictMono R) (hr : R (A t) = B t)
    (hz : displacement R (A t) = 0) : A t = B t :=
  matched_on (A := A) (B := B) (t := t) (hm.strictMonoOn (s := univ))
    (mem_univ _) (mem_univ _) hr hz

/-- At a matched half-orbit the full and half displacements have the
same order. At first order the extra factor is R' + 1. If R' = 1 the
second derivatives differ by a factor of two, and similarly at third
order once the second derivatives vanish. -/
theorem full_half (a : Regular R s) (hfix : R s = s) (hpos : 0 < deriv R s) :
    SameOrder (displacement R) s (half R) s := by
  have outer : Jet R (R s) (deriv R s) (deriv (deriv R) s)
      (deriv (deriv (deriv R)) s) := by rw [hfix]; exact a.jet
  have jf := (outer.comp a.jet).sub (jet_id s)
  have jh := a.jet.sub (jet_id s)
  refine same_of_jets (f := displacement R) (g := half R) jf jh ?_ ?_ ?_ ?_
  · simp [displacement, half, hfix]
  · intro _
    have hn : deriv R s + 1 ≠ 0 := by linarith
    rw [show deriv R s * deriv R s - 1 = (deriv R s - 1) * (deriv R s + 1) by ring]
    simp [hn]
  · intro _ hp
    have ep : deriv R s = 1 := by nlinarith
    rw [ep]
    constructor <;> intro h <;> linarith
  · intro _ hp hq
    have ep : deriv R s = 1 := by nlinarith
    rw [ep] at hq ⊢
    have eq : deriv (deriv R) s = 0 := by linarith
    rw [eq]
    constructor <;> intro h <;> linarith

/-- A local relation R(A) = B identifies the derivative of the half-return. -/
theorem return_positive (hA : Regular A t) (hR : Regular R (A t))
    (hu : 0 < deriv A t) (hv : 0 < deriv B t) (hr : (R ∘ A) =ᶠ[𝓝 t] B) :
    0 < deriv R (A t) := by
  have hp := (hR.first.self_of_nhds.hasDerivAt.comp t hA.first.self_of_nhds.hasDerivAt).deriv
  rw [← hr.deriv_eq, hp] at hv
  exact pos_of_mul_pos_left hv hu.le

/-- The factor relating B - A to the squared endpoint displacement
is -(A + B)/2. Only its nonvanishing at the point is required. -/
theorem square_order (hA : Regular A t) (hB : Regular B t) (hn : A t + B t ≠ 0)
    (hd : D =ᶠ[𝓝 t] fun x => (A x ^ 2 - B x ^ 2) / 2) :
    SameOrder (fun x => B x - A x) t D t := by
  have hf := (hA.jet.add hB.jet).mul (jet_const t (-(1 : ℝ) / 2))
  refine order_mul (hB.jet.sub hA.jet) hf ?_ ?_
  · exact mul_ne_zero hn (by norm_num)
  · filter_upwards [hd] with x hx
    rw [hx]
    ring

/-- The local return-map multiplicity agrees with the vanishing order of
the squared endpoint displacement in the peak coordinate through order three. -/
theorem return_order (hA : Regular A t) (hB : Regular B t) (hR : Regular R (A t))
    (ha : 0 < A t) (hu : 0 < deriv A t) (hv : 0 < deriv B t) (he : A t = B t)
    (hr : (R ∘ A) =ᶠ[𝓝 t] B)
    (hd : D =ᶠ[𝓝 t] fun x => (A x ^ 2 - B x ^ 2) / 2) :
    SameOrder (displacement R) (A t) D t := by
  have hfix : R (A t) = A t := hr.eq_of_nhds.trans he.symm
  have hpos := return_positive hA hR hu hv hr
  have h₀ := full_half hR hfix hpos
  have h₁ : SameOrder (half R) (A t) (fun x => B x - A x) t := by
    refine order_comp (f := half R) (hR.jet.sub (jet_id (A t))) hA.jet hu.ne' ?_
    filter_upwards [hr] with x hx
    exact congrArg (fun z => z - A x) hx.symm
  exact (h₀.trans h₁).trans (square_order hA hB (by linarith) hd)

end

end Septic.ReturnMap
