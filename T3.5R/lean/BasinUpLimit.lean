import BasinUp
import OddFirstReturn

/-! A right half-orbit that fails to return converges to the equilibrium.
The shifted energy and the ordinate each have a finite limit. Their
difference determines the limit of x squared. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {x y f g : ℝ → ℝ} {t u v : ℝ}

theorem no_start_right (h : ∀ t ≥ 0, SolvesAt μ x y t)
    (hx : x 0 = 0) (hy : 0 < y 0) (hn : y 0 ∉ starts μ) (ht : 0 < t) : 0 < x t := by
  have hd : 0 < deriv x 0 := by
    rw [(h 0 le_rfl).dx.deriv,hx]
    simpa [force_zero] using hy
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hx
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < x s := by
    filter_upwards [nhdsWithin_le_nhds he,self_mem_nhdsWithin] with s hs (hlt : 0 < s)
    rw [← sign_eq_one_iff,hs,sign_eq_one_iff]
    exact sub_pos.mpr hlt
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨q,hq,hq'⟩ := exists_between (lt_min hr ht)
  obtain ⟨qr,qt⟩ := lt_min_iff.mp hq'
  have hv : 0 < x q := hsub ⟨hq,qr⟩
  by_contra! hn'
  have hc : ContinuousOn x (Icc q t) :=
    fun s hs => (h s (hq.le.trans hs.1)).dx.continuousAt.continuousWithinAt
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' qt.le hc
    (show 0 ∈ Icc (x t) (x q) from ⟨hn',hv.le⟩)
  obtain ⟨i,_,_,hi⟩ := right_until (hq.trans_le hs.1) (fun j hj => h j hj.1) hx hy hs'
  exact hn ⟨_,hi⟩

theorem ray_limit (ha : AntitoneOn f (Ici 0)) (hb : ∀ t ≥ 0, u ≤ f t) :
    ∃ a, Tendsto f atTop (𝓝 a) := by
  let F := fun t : ℝ => f (max t 0)
  have hm : Antitone F := fun _ _ h => ha (mem_Ici.mpr (le_max_right _ _))
    (mem_Ici.mpr (le_max_right _ _))
    (max_le_max h le_rfl)
  have he : BddBelow (range F) := by
    refine ⟨u,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hb _ (le_max_right _ _)
  refine ⟨_,(tendsto_atTop_ciInf hm he).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [F,max_eq_left ht]

theorem derivative_limit_zero (hd : ∀ t ≥ 0, HasDerivAt f (g t) t)
    (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v)) : v = 0 := by
  let b := fun t : ℝ => max t 0
  have h (t : ℝ) : ∃ z ∈ Ioo (b t) (b t + 1), g z = f (b t+1) - f (b t) := by
    have hs : 0 ≤ b t := le_max_right _ _
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope f g
      (by linarith : b t < b t+1)
      (fun i hi => (hd i (hs.trans hi.1)).continuousAt.continuousWithinAt)
      (fun i hi => hd i (hs.trans hi.1.le))
    exact ⟨z,hz,by simpa only [add_sub_cancel_left,div_one] using hz'⟩
  choose z hz hz' using h
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id
  have hb' : Tendsto (fun t => b t+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hb
  have hz₀ : Tendsto z atTop atTop := tendsto_atTop_mono (fun t => (hz t).1.le) hb
  have hc : Tendsto (g ∘ z) atTop (𝓝 (u-u)) :=
    ((hf.comp hb').sub (hf.comp hb)).congr (fun t => (hz' t).symm)
  exact (tendsto_nhds_unique (hg.comp hz₀) hc).trans (sub_self _)

theorem right_limits (h : coeff μ) (hc : 0 ≤ μ.c)
    (ode : ∀ t ≥ 0, SolvesAt μ x y t)
    (pos : ∀ t > 0, 0 < x t) :
    ∃ X Y, Tendsto x atTop (𝓝 X) ∧ Tendsto y atTop (𝓝 Y) := by
  obtain ⟨K,_,hf⟩ := h.cSweep.floor
  have ha : AntitoneOn y (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t ht => (ode t ht).dy.continuousAt.continuousWithinAt)
    · exact fun i hi => (ode i (interior_subset hi)).dy.differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro i hi
    rw [(ode i (le_of_lt hi)).dy.deriv]
    exact neg_nonpos.mpr (pos i hi).le
  let E := fun t => x t^2 + (y t+K)^2
  have he : AntitoneOn E (Ici 0) := by
    intro i hi j _ ij
    have h₀ : 0 ≤ i := hi
    have hm := energy_down (μ := μ) (x := x) (y := y) (l := i) (r := j) (k := K)
      (fun s hs => ode _ (h₀.trans hs.1))
      (fun s hs => pos _ (h₀.trans_lt hs.1))
      (fun s hs => by
        have hx := pos s (h₀.trans_lt hs.1)
        have hk : force (OddRotate.vary μ 0) (x s) ≤ force μ (x s) := h.cSweep.inc _ _ hc _ hx
        linarith only [hk,hf _ hx])
    exact hm (left_mem_Icc.mpr ij) (right_mem_Icc.mpr ij) ij
  have hl (t : ℝ) (ht : 0 ≤ t) : -(E 0 + 1)-K ≤ y t := by
    have h₁ := he (show 0 ∈ Ici (0:ℝ) from mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    change x t^2 + (y t+K)^2 ≤ E 0 at h₁
    linarith only [h₁,sq_nonneg (x t),sq_nonneg (y t+K+0.5)]
  obtain ⟨Y,hy⟩ := ray_limit ha hl
  obtain ⟨V,hV⟩ := ray_limit he (u := 0) (fun _ _ => by unfold E; positivity)
  have ht := (hV.sub ((hy.add_const K).pow 2)).sqrt
  refine ⟨_,Y,ht.congr' ?_,hy⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  simp only [E,add_sub_cancel_right,Real.sqrt_sq (pos t ht').le]

theorem no_start_zero (h : coeff μ) (hc : 0 ≤ μ.c)
    (ode : ∀ t ≥ 0, SolvesAt μ x y t) (hx : x 0 = 0) (hy : 0 < y 0)
    (hn : y 0 ∉ starts μ) : Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨X,Y,hX,hY⟩ := right_limits h hc ode (fun _ ht => no_start_right ode hx hy hn ht)
  have ex : X = 0 := neg_eq_zero.mp
    (derivative_limit_zero (fun t ht => (ode t ht).dy) hY hX.neg)
  have ey := derivative_limit_zero (fun t ht => (ode t ht).dx) hX
    (hY.sub (((force_smooth μ).continuous.tendsto X).comp hX))
  rw [ex,force_zero,sub_zero] at ey
  exact ⟨ex ▸ hX,ey ▸ hY⟩

end Rotor.DGlobal
end
