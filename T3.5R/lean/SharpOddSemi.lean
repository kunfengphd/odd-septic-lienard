import SharpOddStabilityIter

/-! A double cycle attracts from the side of larger section values.
Smaller starting values leave a fixed interval in finitely many turns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.OddOrbit
variable {μ : Model} {t u v p a b : ℝ}

theorem step_strict (μ : Model) : StrictMonoOn (sectionStep μ) (returnDomain μ) :=
  fun _ hu _ hv h => next_strict μ hu.2 hv.2 (next_strict μ hu.1 hv.1 h)

theorem step_cont (hu : u ∈ returnDomain μ) : ContinuousAt (sectionStep μ) u :=
  ((next_analytic hu.2).comp (next_analytic hu.1)).continuousAt

theorem live.fold_step (hp : live μ t) (h : Admissible μ) (hc : 0 ≤ μ.c)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) :
    ∀ᶠ u in 𝓝 (α μ t), u ∈ returnDomain μ ∧ (u ≠ α μ t → sectionStep μ u < u) := by
  have hdom := (returnDomain_open μ).eventually_mem (hp.return_data hz).1
  have hm : ∀ᶠ s in 𝓝 t, E μ t ≤ E μ s :=
    isLocalMin_of_deriv_deriv_pos (OddRotate.direction h hc hp hz hd) hd hp.energy_analytic.continuousAt
  rw [← (to_regular hp.α_analytic).strict.map_nhds_eq hp.α_deriv.ne'] at hdom ⊢
  apply eventually_map.mpr
  filter_upwards [eventually_map.mp hdom, hp.near, hm] with s hs hl hmin
  refine ⟨hs, fun hn => ?_⟩
  have hpos : 0 < E μ s := (hz.symm.trans_le hmin).lt_of_ne (fun he =>
    hn (congrArg (α μ) (stationary_unique_peak h hc hp hz hd hl he.symm)))
  have hlt : nextHit μ (α μ s) < α μ s := by
    rw [hl.next]
    have hene : E μ s = (α μ s ^ 2 - β μ s ^ 2) / 2 := by
      unfold E OddAxis.D AnalyticFlow.energy α β
      rw [neg_sq]
    rw [hene] at hpos
    nlinarith [hl.β_pos,hl.α_pos]
  exact (next_strict μ hs.2 hs.1 hlt).trans hlt

def SemiStable (μ : Model) (p : ℝ) : Prop :=
  ∃ a b : ℝ, p ∈ Ioo a b ∧
    (∀ u ∈ Ioo a p, ∃ n : ℕ, 0 < n ∧
      (∀ k < n, (sectionStep μ)^[k] u ∈ returnDomain μ ∧ (sectionStep μ)^[k] u ∈ Ioo a p) ∧
      (sectionStep μ)^[n] u ≤ a) ∧
    (∀ u ∈ Ioo p b,
      (∀ n : ℕ, (sectionStep μ)^[n] u ∈ returnDomain μ ∧ (sectionStep μ)^[n] u ∈ Ioc p u) ∧
      Tendsto (fun n : ℕ => (sectionStep μ)^[n] u) atTop (𝓝 p))

theorem bounded_descent (h : ∀ s ∈ Icc a b,
    s ∈ returnDomain μ ∧ (s ≠ p → sectionStep μ s < s))
    (hs : ∀ n : ℕ, (sectionStep μ)^[n] u ∈ Icc a b ∧ (sectionStep μ)^[n] u ≠ p) :
    p ≤ u ∧ Tendsto (fun n : ℕ => (sectionStep μ)^[n] u) atTop (𝓝 p) := by
  let x (n : ℕ) := (sectionStep μ)^[n] u
  have hnext (n : ℕ) : x (n+1) = sectionStep μ (x n) := Function.iterate_succ_apply' _ _ _
  have hmono : Antitone x := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hnext]
    exact ((h _ (hs n).1).2 (hs n).2).le
  have hb : BddBelow (range x) := ⟨a,by rintro _ ⟨n,rfl⟩; exact (hs n).1.1⟩
  have hlim := tendsto_atTop_ciInf hmono hb
  have hi : (⨅ n, x n) ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hs n).1)
  have hs' := h _ hi
  have hlim' : Tendsto (fun n => sectionStep μ (x n)) atTop (𝓝 (⨅ n, x n)) := by
    simpa only [Function.comp_def,hnext] using hlim.comp (tendsto_add_atTop_nat 1)
  have hfix := tendsto_nhds_unique ((step_cont hs'.1).tendsto.comp hlim) hlim'
  have heq : (⨅ n, x n) = p := by
    by_contra hn
    exact (hs'.2 hn).ne hfix
  rw [heq] at hlim
  exact ⟨heq.symm.trans_le (ciInf_le hb 0),hlim⟩

theorem live.semistable (hp : live μ t) (h : Admissible μ) (hc : 0 ≤ μ.c)
    (hz : E μ t = 0) (hd : deriv (E μ) t = 0) : SemiStable μ (α μ t) := by
  let p := α μ t
  obtain ⟨l,r,hi,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hp.fold_step h hc hz hd)
  obtain ⟨a,hla,hap⟩ := exists_between hi.1
  obtain ⟨b,hpb,hbr⟩ := exists_between hi.2
  have inner (s : ℝ) (hs : s ∈ Icc a b) :
      s ∈ returnDomain μ ∧ (s ≠ p → sectionStep μ s < s) :=
    hsub ⟨hla.trans_le hs.1,hs.2.trans_lt hbr⟩
  have hfix : sectionStep μ p = p := (hp.return_data hz).2.1
  refine ⟨a,b,⟨hap,hpb⟩,?_,?_⟩
  · intro u hu
    let x (n : ℕ) := (sectionStep μ)^[n] u
    have before (n : ℕ) (hk : ∀ k < n, a < x k) : x n < p := by
      induction n with
      | zero => exact hu.2
      | succ n ih =>
        have hl := ih (fun k hkn => hk k (Nat.lt_succ_of_lt hkn))
        rw [show x (n+1) = sectionStep μ (x n) from Function.iterate_succ_apply' _ _ _]
        exact ((inner _ ⟨(hk n (Nat.lt_succ_self _)).le,(hl.trans hpb).le⟩).2 hl.ne).trans hl
    have escape : ∃ n, x n ≤ a := by
      by_contra! hstay
      have hl (n : ℕ) := before n fun k _ => hstay k
      exact hu.2.not_ge (bounded_descent (u := u) inner (fun n =>
        ⟨⟨(hstay n).le,((hl n).trans hpb).le⟩,(hl n).ne⟩)).1
    classical
    have hk (k : ℕ) (hkn : k < Nat.find escape) := lt_of_not_ge (Nat.find_min escape hkn)
    refine ⟨Nat.find escape,?_,?_,Nat.find_spec escape⟩
    · exact Nat.pos_of_ne_zero (fun hn => hu.1.not_ge (by simpa [hn,x] using Nat.find_spec escape))
    intro k hkn
    have hl := before k (fun i hik => hk i (hik.trans hkn))
    exact ⟨(inner _ ⟨(hk k hkn).le,(hl.trans hpb).le⟩).1,hk k hkn,hl⟩
  · intro u hu
    let x (n : ℕ) := (sectionStep μ)^[n] u
    have hh (s : ℝ) (hs : s ∈ Ioc p u) : s ∈ Icc a b :=
      ⟨(hap.trans hs.1).le,hs.2.trans hu.2.le⟩
    have stay (n : ℕ) : x n ∈ Ioc p u := by
      induction n with
      | zero => exact ⟨hu.1,le_rfl⟩
      | succ n ih =>
        have hstep := inner _ (hh _ ih)
        rw [show x (n+1) = sectionStep μ (x n) from Function.iterate_succ_apply' _ _ _]
        exact ⟨hfix.symm.trans_lt (step_strict μ (hp.return_data hz).1 hstep.1 ih.1),
          (hstep.2 ih.1.ne').le.trans ih.2⟩
    exact ⟨fun n => ⟨(inner _ (hh _ (stay n))).1,stay n⟩,
      (bounded_descent inner (fun n => ⟨hh _ (stay n),(stay n).1.ne'⟩)).2⟩

end Rotor.OddOrbit
