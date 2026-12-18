module
public import Eligibility

@[expose] public section
/-!
# Order of the right half-return without smooth dependence

Two right arcs with reversed endpoint order must intersect as graphs
over y. Backward uniqueness in physical time identifies their first
points on the axis, including the case of a shared terminal point.
-/
open Set Filter
open scoped Topology
namespace Septic.Physical
noncomputable section
variable {ε a b c l r s L R S u v w z : ℝ} {x y X Y : ℝ → ℝ}

theorem back_agree (f : ∀ j ∈ Icc l s, SolvesAt ε a b c x y j)
    (g : ∀ j ∈ Icc l s, SolvesAt ε a b c X Y j)
    (e : (x s, y s) = (X s, Y s)) :
    EqOn (fun j => (x j,y j)) (fun j => (X j,Y j)) (Icc l s) := by
  let Z := fun j => (x j,y j)
  let W := fun j => (X j,Y j)
  let J := Icc l s
  have zc : ContinuousOn Z J := fun j hj => (f j hj).vector.continuousAt.continuousWithinAt
  have wc : ContinuousOn W J := fun j hj => (g j hj).vector.continuousAt.continuousWithinAt
  have hc : IsCompact (Z '' J ∪ W '' J) :=
    (isCompact_Icc.image_of_continuousOn zc).union (isCompact_Icc.image_of_continuousOn wc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    (field_C1 ε a b c).locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => field ε a b c)
    (s := fun _ => Z '' J ∪ W '' J) (fun _ _ => hK)
    zc (fun j hj => (f j (Ioc_subset_Icc_self hj)).vector.hasDerivWithinAt)
    (fun j hj => Or.inl (mem_image_of_mem Z (Ioc_subset_Icc_self hj)))
    wc (fun j hj => (g j (Ioc_subset_Icc_self hj)).vector.hasDerivWithinAt)
    (fun j hj => Or.inr (mem_image_of_mem W (Ioc_subset_Icc_self hj))) e

theorem same_start (f : ∀ j ∈ Icc l s, SolvesAt ε a b c x y j)
    (g : ∀ j ∈ Icc L S, SolvesAt ε a b c X Y j)
    (hl : l < s) (hL : L < S) (hx : x l = 0) (hX : X L = 0)
    (hp : ∀ j ∈ Ioo l s, 0 < x j) (hq : ∀ j ∈ Ioo L S, 0 < X j)
    (e : (x s,y s) = (X S,Y S)) : y l = Y L := by
  let q := max l (L - (S-s))
  have hq₁ : l ≤ q := le_max_left _ _
  have hq₂ : L - (S-s) ≤ q := le_max_right _ _
  have hqs : q < s := max_lt hl (by linarith)
  have eq := back_agree (l := q) (s := s)
    (fun j hj => f j ⟨hq₁.trans hj.1,hj.2⟩)
    (X := fun j => X (j+(S-s))) (Y := fun j => Y (j+(S-s)))
    (fun j hj => (g _ ⟨by linarith [hj.1],by linarith [hj.2]⟩).shift)
    (by simpa using e) (left_mem_Icc.mpr hqs.le)
  obtain ⟨ex,ey⟩ := Prod.mk.inj eq
  rcases lt_trichotomy l (L - (S-s)) with ha|ha|ha
  · have h : q + (S-s) = L := by unfold q;rw [max_eq_right ha.le];ring
    rw [h,hX] at ex
    exact ((hp q ⟨ha.trans_le hq₂,hqs⟩).ne' ex).elim
  · have h : q = l := max_eq_left ha.ge
    have k : q + (S-s) = L := by linarith
    rwa [k,h] at ey
  · have h : q = l := max_eq_left ha.le
    rw [h,hx] at ex
    exact ((hq _ ⟨by linarith,by linarith⟩).ne ex).elim

theorem Right.reverse (h : Right ε a b c u v) : Right (-ε) a b c v u := by
  obtain ⟨x,y,l,r,hlr,ode,xl,yl,xr,yr,hp⟩ := h
  refine ⟨fun j => x (-j),fun j => -y (-j),-r,-l,neg_lt_neg hlr,?_,
    by simpa using xr,by simp [yr],by simpa using xl,by simp [yl],?_⟩
  · intro j hj
    have hd := ode (-j) ⟨by linarith [hj.2],by linarith [hj.1]⟩
    constructor
    · convert! hd.dx.comp j (hasDerivAt_id' j).neg using 1
      ring
    · convert! (hd.dy.comp j (hasDerivAt_id' j).neg).neg using 1
      ring
  · exact fun j hj => hp _ ⟨by linarith [hj.2],by linarith [hj.1]⟩

theorem Right.bottom (h : Right ε a b c u v) : 0 < v := by
  obtain ⟨x,y,l,r,hlr,ode,_,_,xr,yr,hp⟩ := h
  have hn : v ≠ 0 := by
    intro hv
    have g (j) (_ : j ∈ Icc l r) :
        SolvesAt ε a b c (fun _ => 0) (fun _ => 0) j := by
      constructor <;> simpa [F] using hasDerivAt_const j (0 : ℝ)
    obtain ⟨j,hj⟩ := nonempty_Ioo.mpr hlr
    have he := back_agree ode g (by simp [xr,yr,hv]) (Ioo_subset_Icc_self hj)
    exact (hp j hj).ne' (Prod.mk.inj he).1
  apply lt_of_not_ge
  intro hle
  have hd : 0 < deriv x r := by
    rw [(ode r (right_mem_Icc.mpr hlr.le)).dx.deriv]
    simpa [xr,yr,F] using hle.lt_of_ne hn
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd xr
  have hh : ∀ᶠ j in 𝓝[<] r, x j < 0 := by
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with j hj (hz : j < r)
    rw [← sign_eq_neg_one_iff, hj, sign_eq_neg_one_iff]
    exact sub_neg.mpr hz
  obtain ⟨j,hj,hv⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hlr)).and hh).exists
  exact (hp j hj).not_ge hv.le

theorem Right.top (h : Right ε a b c u v) : 0 < u := h.reverse.bottom

/-- Each point below the upper endpoint has a physical preimage and
the starting ordinate is determined by that point. -/
def entered (ε a b c u k q : ℝ) : Prop :=
  ∃ (x y : ℝ → ℝ) (l s : ℝ), l < s ∧ (∀ j ∈ Icc l s, SolvesAt ε a b c x y j) ∧
    x l = 0 ∧ y l = u ∧ (∀ j ∈ Ioo l s, 0 < x j) ∧ x s = k ∧ y s = q

theorem entered.unique {p q : ℝ} (h : entered ε a b c u p q)
    (g : entered ε a b c w p q) : u = w := by
  obtain ⟨x,y,l,s,hl,f,hx,rfl,hp,hs,hy⟩ := h
  obtain ⟨X,Y,L,S,hL,g,hX,rfl,hq,hS,hY⟩ := g
  exact same_start f g hl hL hx hX hp hq (by rw [hs,hS,hy,hY])

theorem Right.graph (h : Right ε a b c u v) :
    ∃ f, ClosedGraph ε a b c f (-v) u ∧
      ∀ j ∈ Ico (-v) u, entered ε a b c u (Real.sqrt (2*f j)) j := by
  obtain ⟨x,y,l,r,hlr,ode,xl,rfl,xr,yr,hp⟩ := h
  obtain ⟨τ,_,hi,_,G⟩ := closed_graph hlr ode xl xr hp
  rw [← yr]
  refine ⟨arc x τ,G,?_⟩
  intro j hj
  obtain ⟨hs,hy⟩ := hi j (Ico_subset_Icc_self hj)
  have hlt : l < τ j := hs.1.lt_of_ne fun e => hj.2.ne (hy.symm.trans (congrArg y e.symm))
  have hx : 0 ≤ x (τ j) := by
    rcases hs.2.eq_or_lt with e|e
    · rw [e,xr]
    exact (hp _ ⟨hlt,e⟩).le
  exact ⟨x,y,l,τ j,hlt,fun k hk => ode _ ⟨hk.1,hk.2.trans hs.2⟩,xl,rfl,
    fun k hk => hp _ ⟨hk.1,hk.2.trans_le hs.2⟩,by
      rw [show 2 * arc x τ j = x (τ j)^2 by unfold arc; ring, Real.sqrt_sq hx],hy⟩

theorem Right.ordered (h : Right ε a b c u v) (k : Right ε a b c w z)
    (hu : u < w) : v < z := by
  by_contra! hv
  have hzu := (neg_neg_of_pos k.bottom).trans h.top
  obtain ⟨f,G,F⟩ := h.graph
  obtain ⟨g,H,K⟩ := k.graph
  have hn := neg_le_neg hv
  have hc := (G.cont.mono (Icc_subset_Icc hn le_rfl)).sub
    (H.cont.mono (Icc_subset_Icc le_rfl hu.le))
  have hleft : 0 ≤ f (-z) - g (-z) := by
    rw [H.lower,sub_zero]
    rcases hn.eq_or_lt with he|he
    · rw [← he,G.lower]
    exact (G.interior _ ⟨he,hzu⟩).1.le
  have hright : f u - g u < 0 := by
    rw [G.upper,zero_sub]
    exact neg_neg_of_pos (H.interior _ ⟨hzu,hu⟩).1
  obtain ⟨j,hj,he⟩ := intermediate_value_Icc' hzu.le hc
    (show (0:ℝ) ∈ Icc (f u - g u) (f (-z) - g (-z)) from ⟨hright.le,hleft⟩)
  change f j - g j = 0 at he
  have hj' : j < u := hj.2.lt_of_ne (by intro e;rw [e] at he;exact hright.ne he)
  have ha := F j ⟨hn.trans hj.1,hj'⟩
  rw [sub_eq_zero.mp he] at ha
  exact hu.ne (ha.unique (K j ⟨hj.1,hj'.trans hu⟩))

theorem Right.single (h : Right ε a b c u v) (k : Right ε a b c u z) : v = z := by
  exact le_antisymm (le_of_not_gt fun he => (lt_irrefl u) (k.reverse.ordered h.reverse he))
    (le_of_not_gt fun he => (lt_irrefl u) (h.reverse.ordered k.reverse he))

end
end Septic.Physical
end
