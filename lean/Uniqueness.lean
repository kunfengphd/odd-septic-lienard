module

public import Physical
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-!
# Local solutions and uniqueness of orbit images

The vector field is polynomial. Its local Lipschitz bounds suffice for
uniqueness on the entire common time line of two given global solutions.
No global existence claim for general initial data is needed.
-/

open Set Filter
open scoped Topology

namespace Septic.Physical

noncomputable section

def field (ε a b c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 - ε * F a b c z.1, -z.1)

variable {ε a b c s t : ℝ} {x y X Y : ℝ → ℝ}

theorem field_C1 (ε a b c : ℝ) : ContDiff ℝ 1 (field ε a b c) := by
  have u : ContDiff ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
  have v : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have k (r : ℝ) : ContDiff ℝ 1 (fun _ : ℝ × ℝ => r) := contDiff_const
  have p := ((u.pow 7).add ((k a).mul (u.pow 5))).add ((k b).mul (u.pow 3))
  exact (v.sub ((k ε).mul (p.add ((k c).mul u)))).prodMk u.neg

theorem SolvesAt.vector (p : SolvesAt ε a b c x y s) :
    HasDerivAt (fun r => (x r, y r)) (field ε a b c (x s, y s)) s :=
  p.dx.prodMk p.dy

theorem solvesAt_of_vector {z : ℝ → ℝ × ℝ}
    (p : HasDerivAt z (field ε a b c (z s)) s) :
    SolvesAt ε a b c (fun r => (z r).1) (fun r => (z r).2) s :=
  by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s p
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s p
    exact ⟨h₁, h₂⟩

/-- Every initial point admits a solution on a nonempty open time interval. -/
theorem local_ivp (ε a b c s x₀ y₀ : ℝ) :
    ∃ (x y : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ x s = x₀ ∧ y s = y₀ ∧
      ∀ r ∈ Ioo (s - δ) (s + δ), SolvesAt ε a b c x y r := by
  have hf : ContDiffAt ℝ 1 (field ε a b c) (x₀, y₀) := (field_C1 ε a b c).contDiffAt
  obtain ⟨z, hz, δ, hδ, d⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s
  exact ⟨fun r => (z r).1, fun r => (z r).2, δ, hδ, congrArg Prod.fst hz,
    congrArg Prod.snd hz, fun r hr => solvesAt_of_vector (d r hr)⟩

theorem local_unique (p : ∀ᶠ r in 𝓝 s, SolvesAt ε a b c x y r)
    (q : ∀ᶠ r in 𝓝 s, SolvesAt ε a b c X Y r) (hx : x s = X s) (hy : y s = Y s) :
    (fun r => (x r, y r)) =ᶠ[𝓝 s] fun r => (X r, Y r) := by
  have hf : ContDiffAt ℝ 1 (field ε a b c) (x s, y s) := (field_C1 ε a b c).contDiffAt
  obtain ⟨K, U, hU, hl⟩ := hf.exists_lipschitzOnWith
  have hg : U ∈ 𝓝 (X s, Y s) := by rwa [← hx, ← hy]
  refine ODE_solution_unique_of_eventually (v := fun _ => field ε a b c)
    (s := fun _ => U) (K := K) (Eventually.of_forall fun _ => hl) ?_ ?_ (Prod.ext hx hy)
  · exact p.and (p.self_of_nhds.vector.continuousAt.preimage_mem_nhds hU) |>.mono
      (fun _ hr => ⟨hr.1.vector, hr.2⟩)
  · exact q.and (q.self_of_nhds.vector.continuousAt.preimage_mem_nhds hg) |>.mono
      (fun _ hr => ⟨hr.1.vector, hr.2⟩)

/-- For two globally defined solutions the set of coincidence times is
closed by continuity and open by local uniqueness. -/
theorem global_unique (p : ∀ r, SolvesAt ε a b c x y r)
    (q : ∀ r, SolvesAt ε a b c X Y r) (hx : x s = X s) (hy : y s = Y s) :
    ∀ r, (x r, y r) = (X r, Y r) := by
  let S := {r | (x r, y r) = (X r, Y r)}
  have hp : Continuous (fun r => (x r, y r)) := continuous_iff_continuousAt.mpr
    fun r => (p r).vector.continuousAt
  have hq : Continuous (fun r => (X r, Y r)) := continuous_iff_continuousAt.mpr
    fun r => (q r).vector.continuousAt
  have hc : IsClosed S := isClosed_eq hp hq
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    have e : (x r, y r) = (X r, Y r) := hr
    exact local_unique (s := r) (Eventually.of_forall p) (Eventually.of_forall q)
      (congrArg Prod.fst e) (congrArg Prod.snd e)
  have h : S = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨s, Prod.ext hx hy⟩
  intro r
  show r ∈ S
  rw [h]
  exact mem_univ _

theorem time_shift (p : ∀ r, SolvesAt ε a b c x y r) (u r : ℝ) :
    SolvesAt ε a b c (fun t => x (t + u)) (fun t => y (t + u)) r := by
  have d := (hasDerivAt_id' r).add_const u
  have h₁ := (p (r + u)).dx.comp r d
  have h₂ := (p (r + u)).dy.comp r d
  rw [mul_one] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem aligned (p : ∀ r, SolvesAt ε a b c x y r)
    (q : ∀ r, SolvesAt ε a b c X Y r) (hx : x s = X t) (hy : y s = Y t) :
    ∀ r, (x r, y r) = (X (r + (t - s)), Y (r + (t - s))) := by
  apply global_unique (s := s) p (time_shift q (t - s))
  · rwa [show s + (t - s) = t by ring]
  · rwa [show s + (t - s) = t by ring]

/-- A single common point identifies the two solution images, even if
the parametrizations arrive there at different times. -/
theorem same_image (p : ∀ r, SolvesAt ε a b c x y r)
    (q : ∀ r, SolvesAt ε a b c X Y r) (hx : x s = X t) (hy : y s = Y t) :
    Set.range (fun r => (x r, y r)) = Set.range (fun r => (X r, Y r)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨r, rfl⟩
    exact ⟨r + (t - s), (aligned p q hx hy r).symm⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨r + (s - t), (aligned q p hx.symm hy.symm r).symm⟩

/-- If a globally defined solution reaches the opposite point then the
time shift taking the first hit to the second is a central inversion. -/
theorem opposite_shift (p : ∀ r, SolvesAt ε a b c x y r)
    (hx : x s = -x t) (hy : y s = -y t) :
    ∀ r, (x (r + (t - s)), y (r + (t - s))) = (-x r, -y r) := by
  have h := aligned (fun r => (p r).central) p
    (show -x s = x t by rw [hx, neg_neg]) (show -y s = y t by rw [hy, neg_neg])
  exact fun r => (h r).symm

theorem centrally_matched_periodic (p : ∀ r, SolvesAt ε a b c x y r)
    (hx : x s = -x t) (hy : y s = -y t) :
    Function.Periodic (fun r => (x r, y r)) (2 * (t - s)) := by
  have h := opposite_shift p hx hy
  intro r
  change (x (r + 2 * (t - s)), y (r + 2 * (t - s))) = (x r, y r)
  rw [show r + 2 * (t - s) = r + (t - s) + (t - s) by ring, h]
  have he := Prod.mk.inj (h r)
  rw [he.1, he.2, neg_neg, neg_neg]

end

end Septic.Physical
