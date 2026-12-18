import BasinTube
import BasinTimes
import BasinUpCycle
import BasinUpFades
import BasinEntry
import BasinPairSigns

/-! From all genuine axis visits to the complete continuous trajectory.
The orbit limit is an estimate for every sufficiently late time, not just
for the successive hits. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {x y : ℝ → ℝ} {u p s : ℝ} {Γ : Set (ℝ × ℝ)}

def NearOrbit (Γ : Set (ℝ × ℝ)) (x y : ℝ → ℝ) :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∃ z ∈ Γ, dist (x t,y t) z < ε

def ToCycle (μ : Model) (p : ℝ) (x y : ℝ → ℝ) :=
  ∃ Γ, Orbit μ Γ ∧ (0,p) ∈ Γ ∧ NearOrbit Γ x y

def ToOrigin (x y : ℝ → ℝ) :=
  Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)

theorem partition_time {T : ℕ → ℝ} (hm : StrictMono T) (hg : Tendsto T atTop atTop)
    {N : ℕ} {t : ℝ} (ht : T N ≤ t) :
    ∃ n ≥ N, t ∈ Ico (T n) (T (n+1)) := by
  classical
  have he := (hg.eventually (eventually_gt_atTop t)).exists
  have ho := Nat.find_spec he
  have hi := hm.lt_iff_lt.mp (ht.trans_lt ho)
  have hk := Nat.find_min he (m := Nat.find he - 1) (by omega)
  exact ⟨Nat.find he-1,by omega,le_of_not_gt hk,by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem keeps_cycle (h : coeff μ) (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hx : x 0 = 0) (hy : |y 0| = u) (hk : Keeps μ u p) (hp : p ∈ returnZeros μ) :
    ToCycle μ p x y := by
  obtain ⟨Γ,hΓ,hpΓ,hw⟩ := cycle_window hp
  have hp' := pos_start hp.1.1
  obtain ⟨T,hm,hg,hT,hn⟩ := times ode hx hy hk hp'
  refine ⟨Γ,hΓ,hpΓ,fun ε he => ?_⟩
  let Good (q : ℝ) := ∀ t ≥ 0, (∀ i ∈ Ioo 0 t, (shot μ (i,q)).1 ≠ 0) →
    ∃ z ∈ Γ, dist (shot μ (t,q)) z < ε
  have hw' (q : ℝ) (hq : |q| = p) : ∀ᶠ z in 𝓝 q, Good z := by
    obtain ⟨X,Y,a,b,sol,h₀,h₁,h₂,ha,hb,h₃⟩ := hw q hq
    exact flight_close h he sol h₀ h₁ h₂ ha hb h₃
  have ev : ∀ᶠ n in atTop, Good (y (T n)) := by
    filter_upwards [hk.2.eventually (hw' p (abs_of_pos hp')),
      hk.2.neg.eventually (hw' (-p) (by simp [abs_of_pos hp']))] with n hv hn'
    have hz := (hT n).2.2
    rcases le_total 0 (y (T n)) with h'|h'
    · rwa [← hz,abs_of_nonneg h'] at hv
    change Good (-visits μ u n) at hn'
    rwa [← hz,abs_of_nonpos h',neg_neg] at hn'
  obtain ⟨N,hN⟩ := eventually_atTop.mp ev
  filter_upwards [eventually_ge_atTop (T N)] with t ht
  obtain ⟨n,hnn,hl,hr⟩ := partition_time hm hg ht
  have hs := hT n
  have H (j : ℝ) (hj : 0 ≤ j) :
      shot μ (j,y (T n)) = (x (j+T n),y (j+T n)) :=
    shot_eq (x := fun i => x (i+T n)) (y := fun i => y (i+T n))
      (fun _ hi => (ode _ (add_nonneg hi hs.1)).shift) (by simpa using hs.2.1)
      (by rw [zero_add]) hj
  have hq := hN n hnn (t-T n) (sub_nonneg.mpr hl) (fun i hi => by
    rw [H _ hi.1.le]
    exact hn n _ ⟨by linarith [hi.1],by linarith [hi.2]⟩)
  rwa [H _ (sub_nonneg.mpr hl),sub_add_cancel] at hq

theorem from_hit_cycle (h : coeff μ) (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hs : 0 ≤ s) (hx : x s = 0) (hk : Keeps μ |y s| p) (hp : p ∈ returnZeros μ) :
    ToCycle μ p x y := by
  obtain ⟨Γ,hΓ,he,hh⟩ := keeps_cycle (x := fun i => x (i+s)) (y := fun i => y (i+s))
    h (fun _ hi => (ode _ (add_nonneg hi hs)).shift) (by simpa using hx)
    (by rw [zero_add]) hk hp
  refine ⟨Γ,hΓ,he,fun ε hε => ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hh ε hε)
  filter_upwards [eventually_ge_atTop (M+s)] with t ht
  simpa only [sub_add_cancel] using hM (t-s) (by linarith)

theorem from_hit_zero (h : coeff μ) (hc : 0 < μ.c) (ode : ∀ i ≥ 0, SolvesAt μ x y i)
    (hs : 0 ≤ s) (hx : x s = 0) (hy : 0 < |y s|) (hk : Fades μ |y s|) :
    ToOrigin x y := by
  obtain ⟨hx',hy'⟩ := fades_zero (x := fun i => x (i+s)) (y := fun i => y (i+s))
    h hc (fun _ hi => (ode _ (add_nonneg hi hs)).shift) (by simpa using hx)
    (by rw [zero_add]) hy hk
  have hi : Tendsto (fun t => t-s) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+s)] with t ht
    linarith
  constructor
  · simpa only [Function.comp_def,sub_add_cancel] using hx'.comp hi
  · simpa only [Function.comp_def,sub_add_cancel] using hy'.comp hi

end Rotor.DGlobal
end
