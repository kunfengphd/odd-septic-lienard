import BasinUpLimit
import BasinUpGlobal
import BasinHalf

/-! Realization of each finite sequence of half returns by a single
forward solution. Reflection is made only at the chosen axis time. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {x y X Y : ℝ → ℝ} {s t u v : ℝ}

theorem axis_path (h : ∀ i ∈ Icc 0 t, SolvesAt μ x y i) :
    Shift.Path (field μ) 0 (fun i => (x i,y i)) (x 0,y 0) t := by
  refine ⟨rfl,?_⟩
  intro i hi
  simp only [Shift.Law,Pi.zero_apply,add_zero]
  exact (h i hi).vector

theorem odd_unique (h : ∀ i ∈ Icc 0 t, SolvesAt μ x y i)
    (k : ∀ i ∈ Icc 0 t, SolvesAt μ X Y i) (hx : x 0 = X 0) (hy : y 0 = Y 0) :
    EqOn (fun i => (x i,y i)) (fun i => (X i,Y i)) (Icc 0 t) := by
  have hp := axis_path h
  rw [hx,hy] at hp
  exact Shift.Path.unique (field_C1 μ) (show Continuous (0 : ℝ → ℝ × ℝ)
    from continuous_const) hp (axis_path k)

theorem axis_reflect (h : ∀ i ≥ 0, SolvesAt μ x y i)
    (hs : 0 ≤ s) (hx : x s = 0) (hy : |y s| = u) :
    ∃ X Y : ℝ → ℝ, (∀ j ≥ 0, SolvesAt μ X Y j) ∧ X 0 = 0 ∧ Y 0 = u ∧
      ∀ j, |X j| = |x (j+s)| ∧ |Y j| = |y (j+s)| := by
  rcases le_total 0 (y s) with h₀|h₀
  · rw [abs_of_nonneg h₀] at hy
    exact ⟨fun j => x (j+s),fun j => y (j+s),fun j hj => (h _ (add_nonneg hj hs)).shift,
      by simpa using hx,by simpa using hy,fun _ => ⟨rfl,rfl⟩⟩
  rw [abs_of_nonpos h₀] at hy
  exact ⟨fun j => -x (j+s),fun j => -y (j+s),
    fun j hj => ((h _ (add_nonneg hj hs)).shift).central,
    by simp [hx],by simpa using hy,fun _ => ⟨abs_neg _,abs_neg _⟩⟩

theorem actual_hit (h : ∀ i ≥ 0, SolvesAt μ x y i)
    (hs : 0 ≤ s) (hx : x s = 0) (hy : |y s| = u) (hr : Right μ u v) :
    ∃ t > s, x t = 0 ∧ |y t| = v := by
  obtain ⟨X,Y,k,X₀,Y₀,he⟩ := axis_reflect h hs hx hy
  obtain ⟨f,g,T,hT,hfg,f₀,g₀,hf,hg,_⟩ := hr.at_zero
  have ht := odd_unique (t := T) (fun i hi => k i hi.1) hfg
    (X₀.trans f₀.symm) (Y₀.trans g₀.symm) (right_mem_Icc.mpr hT.le)
  have e₁ : X T = f T := congrArg Prod.fst ht
  have e₂ : Y T = g T := congrArg Prod.snd ht
  refine ⟨T+s,by linarith,abs_eq_zero.mp ?_,?_⟩
  · rw [← (he T).1,e₁,hf,abs_zero]
  rw [← (he T).2,e₂,hg,abs_neg,abs_of_pos hr.bottom]

theorem actual_visits (h : ∀ i ≥ 0, SolvesAt μ x y i) (hx : x 0 = 0)
    (hy : |y 0| = u) (hu : 0 < u) (n : ℕ)
    (before : ∀ k < n, visits μ u k ∈ starts μ) :
    0 < visits μ u n ∧ ∃ t ≥ 0, x t = 0 ∧ |y t| = visits μ u n := by
  induction n with
  | zero => exact ⟨hu,0,le_rfl,hx,hy⟩
  | succ n ih =>
    obtain ⟨_,s,hs,h₁,h₂⟩ := ih (fun i hi => before i (Nat.lt_succ_of_lt hi))
    have hr := right_next.mpr ⟨before n (Nat.lt_succ_self n),rfl⟩
    obtain ⟨t,ht,h₃,h₄⟩ := actual_hit h hs h₁ h₂ hr
    rw [visits_succ]
    exact ⟨hr.bottom,t,hs.trans ht.le,h₃,h₄⟩

theorem ends_zero (h : coeff μ) (hc : 0 ≤ μ.c)
    (ode : ∀ i ≥ 0, SolvesAt μ x y i) (hx : x 0 = 0) (hy : |y 0| = u)
    (hu : 0 < u) (hn : Ends μ u) : Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨n,hn,hprev⟩ := hn
  obtain ⟨hpos,s,hs,h₁,h₂⟩ := actual_visits ode hx hy hu n hprev
  obtain ⟨X,Y,k,X₀,Y₀,he⟩ := axis_reflect ode hs h₁ h₂
  obtain ⟨hX,hY⟩ := no_start_zero h hc k X₀ (by rw [Y₀]; exact hpos)
    (by rw [Y₀]; exact hn)
  have transfer (p P : ℝ → ℝ) (hp : Tendsto P atTop (𝓝 0))
      (heq : ∀ j, |P j| = |p (j+s)|) : Tendsto p atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hp ε hε)
    filter_upwards [eventually_ge_atTop (M+s)] with j hj
    have hk := hM (j-s) (by linarith)
    rw [Real.dist_eq,sub_zero,heq,sub_add_cancel] at hk
    rwa [Real.dist_eq,sub_zero]
  exact ⟨transfer x X hX (fun j => (he j).1),transfer y Y hY (fun j => (he j).2)⟩

end Rotor.DGlobal
end
