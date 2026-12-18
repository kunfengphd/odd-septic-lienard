import BasinUpHit

/-! Successive half returns are separated by genuine open arcs without
an axis hit. A finite accumulation of hits would force a zero derivative
at the limiting crossing. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit
variable {μ : Model} {x y : ℝ → ℝ} {s u v p : ℝ}

theorem next_time (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hs : 0 ≤ s) (hx : x s = 0) (hy : |y s| = u) (hr : Right μ u v) :
    ∃ t > s, x t = 0 ∧ |y t| = v ∧ ∀ z ∈ Ioo s t, x z ≠ 0 := by
  obtain ⟨X,Y,k,X₀,Y₀,he⟩ := axis_reflect ode hs hx hy
  obtain ⟨f,g,T,hT,hfg,f₀,g₀,hf,hg,hpos⟩ := hr.at_zero
  have hall := odd_unique (t := T) (fun i hi => k i hi.1) hfg
    (X₀.trans f₀.symm) (Y₀.trans g₀.symm)
  have ht := hall (right_mem_Icc.mpr hT.le)
  have e₁ : X T = f T := congrArg Prod.fst ht
  have e₂ : Y T = g T := congrArg Prod.snd ht
  refine ⟨T+s,by linarith,abs_eq_zero.mp ?_,?_,?_⟩
  · rw [← (he T).1,e₁,hf,abs_zero]
  · rw [← (he T).2,e₂,hg,abs_neg,abs_of_pos hr.bottom]
  intro z hz
  have hm : z-s ∈ Ioo 0 T := ⟨sub_pos.mpr hz.1,by linarith [hz.2]⟩
  have eq : X (z-s) = f (z-s) := congrArg Prod.fst (hall (Ioo_subset_Icc_self hm))
  have hp := (he (z-s)).1
  rw [eq,sub_add_cancel,abs_of_pos (hpos _ hm)] at hp
  exact abs_pos.mp ((hpos _ hm).trans_eq hp)

theorem unbounded_times {T : ℕ → ℝ} (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (ht : StrictMono T) (h₀ : 0 ≤ T 0) (hz : ∀ i, x (T i) = 0)
    (hp : 0 < p) (hy : Tendsto (fun i => |y (T i)|) atTop (𝓝 p)) :
    Tendsto T atTop atTop := by
  apply ht.monotone.tendsto_atTop_atTop
  intro b
  by_contra! hbound
  have hb : BddAbove (range T) := ⟨b,by rintro _ ⟨i,rfl⟩; exact (hbound i).le⟩
  let L := ⨆ i, T i
  have hl : Tendsto T atTop (𝓝 L) := tendsto_atTop_ciSup ht.monotone hb
  have hL : 0 ≤ L := h₀.trans (le_ciSup hb 0)
  have hne (i : ℕ) : T i ≠ L :=
    ((ht (Nat.lt_succ_self i)).trans_le (le_ciSup hb (i+1))).ne
  have hl' : Tendsto T atTop (𝓝[≠] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hne⟩
  have hx := (ode L hL).dx
  have xL : x L = 0 :=
    tendsto_nhds_unique (hx.continuousAt.tendsto.comp hl)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hz i).symm))
  have yL : |y L| = p := tendsto_nhds_unique
    (((ode L hL).dy.continuousAt.tendsto.comp hl).abs) hy
  have ds := hx.tendsto_slope.comp hl'
  have hD : y L - force μ (x L) = 0 :=
    tendsto_nhds_unique ds (tendsto_const_nhds.congr' (Eventually.of_forall fun i => by
      simp only [Function.comp_apply,slope_def_field,xL,hz,sub_zero,zero_div]))
  rw [xL,force_zero,sub_zero] at hD
  rw [hD,abs_zero] at yL
  exact hp.ne yL

theorem times_from_zero (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : x 0 = 0)
    (hy : |y 0| = u) (hk : Keeps μ u p) (hp : 0 < p) :
    ∃ T : ℕ → ℝ, T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧
      (∀ i, 0 ≤ T i ∧ x (T i) = 0 ∧ |y (T i)| = visits μ u i) ∧
      ∀ i, ∀ t ∈ Ioo (T i) (T (i+1)), x t ≠ 0 := by
  let At (i : ℕ) (s : ℝ) := 0 ≤ s ∧ x s = 0 ∧ |y s| = visits μ u i
  have hstep (i : ℕ) (s : {z // At i z}) :
      ∃ t : {z // At (i+1) z}, s.val < t.val ∧ ∀ z ∈ Ioo s.val t.val, x z ≠ 0 := by
    have hr := right_next.mpr ⟨hk.1 i,rfl⟩
    obtain ⟨t,ht,hxt,hyt,hn⟩ := next_time ode s.2.1 s.2.2.1 s.2.2.2 hr
    exact ⟨⟨t,s.2.1.trans ht.le,hxt,hyt.trans (visits_succ μ u i).symm⟩,ht,hn⟩
  choose step h using hstep
  let seq : (i : ℕ) → {z // At i z} :=
    Nat.rec (motive := fun i => {z // At i z}) ⟨0,le_rfl,hx,hy⟩ step
  let T (i : ℕ) := (seq i).val
  have ht : StrictMono T := strictMono_nat_of_lt_succ fun i => (h i (seq i)).1
  have ty : Tendsto (fun i => |y (T i)|) atTop (𝓝 p) :=
    hk.2.congr' (Eventually.of_forall fun i => (seq i).2.2.2.symm)
  exact ⟨T,rfl,ht,unbounded_times ode ht le_rfl (fun i => (seq i).2.2.1) hp ty,
    fun i => (seq i).2, fun i => (h i (seq i)).2⟩

theorem times (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : x 0 = 0)
    (hy : |y 0| = u) (hk : Keeps μ u p) (hp : 0 < p) :
    ∃ T : ℕ → ℝ, StrictMono T ∧ Tendsto T atTop atTop ∧
      (∀ i, 0 ≤ T i ∧ x (T i) = 0 ∧ |y (T i)| = visits μ u i) ∧
      ∀ i, ∀ t ∈ Ioo (T i) (T (i+1)), x t ≠ 0 := by
  obtain ⟨T,_,ht⟩ := times_from_zero ode hx hy hk hp
  exact ⟨T,ht⟩

end Rotor.DGlobal
