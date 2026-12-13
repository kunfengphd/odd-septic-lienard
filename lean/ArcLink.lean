module

public import IntegralProfile
public import BranchFlow

/-!
# From inverse branch fields to the estimates for fixed peaks

A compact lower panel and a regular upper chart overlap at a positive
height below the peak. Their first variations have the same trace there.
The cutoff, both low integral signs, and the early derivative estimate
are consequences of the geometry and the three polynomial roots.
-/

@[expose] public section
open Set MeasureTheory Filter
open scoped Topology
namespace Septic.ArcLink
open Septic.Physical Septic.Profile Septic.Pairing Septic.LowProfile
open Septic.IntegralProfile Septic.Transport
noncomputable section

variable {ε a b c l r z p q d e m t : ℝ} {u A B : ℝ → ℝ → ℝ}

def trace (X : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if x = t then 1 else velocity X (peak X) x t

theorem extend_trace {X : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hd : d ∈ Ioo p t)
    (hc : ContinuousOn (fun x => velocity X (peak X) x t) (Icc p d))
    (hp : ∀ x ∈ Icc p d, 0 < velocity X (peak X) x t)
    (hf : ContinuousOn f (Icc d t)) (he : f t = 1)
    (hpos : ∀ x ∈ Ico d t, 0 < f x)
    (hprod : ∀ x ∈ Ico d t, f x = X x t * peak X x t) :
    ContinuousOn (trace X t) (Icc p t) ∧ ∀ x ∈ Icc p t, 0 < trace X t x := by
  have hleft : EqOn (trace X t) (fun x => velocity X (peak X) x t) (Icc p d) := by
    intro x hx
    exact ite_eq_right (hx.2.trans_lt hd.2).ne
  have hright : EqOn (trace X t) f (Icc d t) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl|h
    · simpa only [trace, ite_true] using he.symm
    · exact (ite_eq_right h.ne).trans (hprod x ⟨hx.1,h⟩).symm
  constructor
  · refine ((hc.congr hleft).union_of_isClosed (hf.congr hright) isClosed_Icc isClosed_Icc).mono ?_
    intro x hx
    rcases le_total x d with h|h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2⟩
  · intro x hx
    rcases le_total x d with h|h
    · rw [hleft ⟨hx.1,h⟩]
      exact hp x ⟨hx.1,h⟩
    · rw [hright ⟨h,hx.2⟩]
      rcases hx.2.eq_or_lt with rfl|ht
      · rw [he]
        exact one_pos
      · exact hpos x ⟨h,ht⟩

theorem early_estimate {X Y U V y v : ℝ → ℝ} {P Q F : ℝ → ℝ → ℝ}
    (D : Lower p d t X Y U V (k ε a b c) P Q)
    (O : Ordinate d t (k₁ ε a b c) (k₂ ε a b c) y v P Q F U V)
    (H : Upper d t X Y U V y v (fun r => F r t))
    (ht : Profile.Turn ε a b c d e m) (hd : 0 < d) (htm : t ≤ m)
    (h₁ : 0 < ∫ x in p..d, k ε a b c x * C₁ X Y U V x) :
    deriv (Flow.ratioLog (P p) (Q p)) t < 0 := by
  have hw : ContinuousOn (k₁ ε a b c) (Icc d t) :=
    fun _ hx => (k₁_derivative (hd.trans_le hx.1)).continuousAt.continuousWithinAt
  have hdw : ContinuousOn (k₂ ε a b c) (Icc d t) :=
    fun _ hx => (k₂_cont (hd.trans_le hx.1)).continuousWithinAt
  have h : (∫ x in d..t, k₁ ε a b c x * (U x + V x)) ≤ 0 := by
    obtain ⟨hu,hv,_⟩ := H.integrable
    have hi := (hu.add hv).continuousOn_mul (g := k₁ ε a b c)
      (by rw [uIcc_of_le H.dt.le]; exact hw)
    have hzero : IntervalIntegrable (fun _ => (0 : ℝ)) volume d t := intervalIntegrable_const
    have hle : (∫ x in d..t, k₁ ε a b c x * (U x + V x)) ≤ ∫ _ in d..t, (0:ℝ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo H.dt.le hi hzero ?_
      intro x hx
      have hxt : x ∈ Ico d t := ⟨hx.1.le,hx.2⟩
      exact mul_nonpos_of_nonpos_of_nonneg (ht.neg x ⟨hx.1.le,hx.2.trans_le htm⟩).le
        (add_pos (H.up x hxt) (H.vp x hxt)).le
    simpa using hle
  rw [D.transport.2, (O.transport H hw hdw).2]
  exact sub_neg.mpr (h.trans_lt h₁)


/-- The upper charts use the original profile. On each compact lower
interval the branch hypotheses concern the two distance functions. -/
structure Data (ε a b c p t : ℝ) (u A B : ℝ → ℝ → ℝ) (l r z : ℝ) : Prop where
  hp : 0 ≤ p
  pt : p < t
  peakAt : Peak ε a b c (fun v => u v t) l r z
  sides : ∀ x ∈ Ioo p t, above (phi ε a b c) A x t ∈ Icc z r ∧
    below (phi ε a b c) B x t ∈ Icc l z
  branchA : ∀ x ∈ Ioo p t, Branch p x t A (k ε a b c)
  branchB : ∀ x ∈ Ioo p t, Branch p x t B (-(k ε a b c))
  levels : ∀ x ∈ Ioo p t, Levels x t u A B
    (phi ε a b c) (k ε a b c) (k₁ ε a b c) (k₂ ε a b c)

theorem Data.sectionAt (D : Data ε a b c p t u A B l r z) {x} (hx : x ∈ Ioo p t) :
    SectionAt ε a b c (fun v => u v t) l r z A B t x := by
  have h := D.levels x hx
  have hxx : x ∈ Ico x t := ⟨le_rfl,hx.2⟩
  have hc := h.charts x (Ico_subset_Icc_self hxx)
  obtain ⟨ha,hb⟩ := D.sides x hx
  have ha' := (hc (above (phi ε a b c) A x t) (by simp)).value
  have hb' := (hc (below (phi ε a b c) B x t) (by simp)).value
  unfold above at ha ha'
  rw [add_comm] at ha ha'
  exact ⟨ha,hb,ha',hb',h.positiveA x hxx,h.positiveB x hxx⟩

theorem Data.base (D : Data ε a b c p t u A B l r z) :
    BaseArc ε a b c (fun v => u v t) l r z A B (peak A) (peak B) t p := by
  obtain ⟨d,hpd,hdt⟩ := exists_between D.pt
  have hd : d ∈ Ioo p t := ⟨hpd,hdt⟩
  have h := D.levels d hd
  obtain ⟨ac,bc⟩ := h.continuous
  have sub : Icc p t ⊆ Icc p d ∪ Icc d t := by
    intro x hx
    rcases le_total x d with h|h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2⟩
  have al : ContinuousOn (fun x => A x t) (Icc p d) :=
    fun x hx => (((D.branchA d hd).patch x hx).distances hx).1
  have bl : ContinuousOn (fun x => B x t) (Icc p d) :=
    fun x hx => (((D.branchB d hd).patch x hx).distances hx).1
  refine ⟨⟨D.peakAt,fun _ hx => D.sectionAt hx,fun h => (h rfl).elim⟩,
    (al.union_of_isClosed ac isClosed_Icc isClosed_Icc).mono sub,
    (bl.union_of_isClosed bc isClosed_Icc isClosed_Icc).mono sub,
    (D.branchA d hd).pos p (left_mem_Icc.mpr hpd.le),(D.branchB d hd).pos p (left_mem_Icc.mpr hpd.le),?_,?_⟩
  · exact fun x hx => ((D.levels x hx).first (x := x) ⟨le_rfl,hx.2⟩).1.height
  · intro x hx
    simpa only [sub_neg_eq_add] using ((D.levels x hx).first (x := x) ⟨le_rfl,hx.2⟩).2.height

theorem Data.variation (D : Data ε a b c p t u A B l r z) :
    Variation ε a b c (fun v => u v t) l r z A B (peak A) (peak B)
      (trace A t) (trace B t) t p := by
  obtain ⟨d,hpd,hdt⟩ := exists_between D.pt
  have hd : d ∈ Ioo p t := ⟨hpd,hdt⟩
  have h := D.levels d hd
  have H := h.upper
  have hdd : d ∈ Ico d t := ⟨le_rfl,hdt⟩
  have hA := (D.branchA d hd).panel (H.up d hdd)
  have hB := (D.branchB d hd).panel (H.vp d hdd)
  have a := extend_trace hd hA.c₀ (fun x hx => (hA.reg x hx).pos) H.py
    H.unit (fun _ hx => (mul_pos (H.ap _ hx) (H.up _ hx)).trans_eq (H.au _ hx).symm) H.au
  have b := extend_trace hd hB.c₀ (fun x hx => (hB.reg x hx).pos) H.pz
    (by rw [Function.comp_apply,← H.meet]; exact H.unit)
    (fun _ hx => (mul_pos (H.bp _ hx) (H.vp _ hx)).trans_eq (H.bv _ hx).symm) H.bv
  exact ⟨D.base,D.hp,D.pt,h.vanishA,h.vanishB,by simp [trace],a.1,b.1,a.2,b.2,
    fun x hx => ite_eq_right hx.2.ne,fun x hx => ite_eq_right hx.2.ne,
    fun x hx => ((D.levels x hx).first (x := x) ⟨le_rfl,hx.2⟩).1.variation,
    fun x hx => ((D.levels x hx).first (x := x) ⟨le_rfl,hx.2⟩).2.variation⟩

/-- A root of L in the eligible interval must lie beyond the middle turn. -/
theorem Data.cutoff (D : Data ε a b c p t u A B l r z)
    (hε : 0 < ε) (hpq : p < q) (hqd : q < d) (hde : d < e)
    (hq : P a b c (2*q) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0)
    (hpos : ∃ x ∈ Ioo p t, phi ε a b c p < phi ε a b c x)
    (hL : Flow.ratioLog (velocity A (peak A) p) (velocity B (peak B) p) t = 0) :
    phi ε a b c p < phi ε a b c d ∧ d < t :=
  D.variation.log_cutoff hε hpq hqd hde hq hd he hpos hL.le

/-- Construction of the comparison data at every later peak. -/
def Data.late (D : Data ε a b c p t u A B l r z)
    (hε : 0 < ε) (hpq : p < q) (hqd : q < d) (hde : d < e)
    (hq : P a b c (2*q) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0)
    (hmid : phi ε a b c p ≤ phi ε a b c d)
    (T : Profile.Turn ε a b c d e m) (hmt : m < t) :
    ArcData d m t (Flow.Z (velocity A (peak A) p) (velocity B (peak B) p) t)
      (deriv (Flow.ratioLog (velocity A (peak A) p) (velocity B (peak B) p)) t) := by
  have hdt := T.dm.trans hmt
  have h : d ∈ Ioo p t := ⟨hpq.trans hqd,hdt⟩
  obtain ⟨_,h₁,h₂⟩ := (D.variation.compact hdt).H012 hε D.hp hpq hqd hde hq hd he hmid
  have S := T.scalar_data (D.hp.trans_lt h.1) (k_zero hd) (k_zero he) hmt
  exact assemble_of_branches h.1 (D.branchA d h) (D.branchB d h) (D.levels d h) (k_zero hd) S h₁ h₂

/-- Before the minimum of k, the whole upper integral is nonpositive. -/
theorem Data.early (D : Data ε a b c p t u A B l r z)
    (hε : 0 < ε) (hpq : p < q) (hqd : q < d) (hde : d < e)
    (hq : P a b c (2*q) = 0) (hd : P a b c (2*d) = 0) (he : P a b c (2*e) = 0)
    (hmid : phi ε a b c p ≤ phi ε a b c d)
    (T : Profile.Turn ε a b c d e m) (hdt : d < t) (htm : t ≤ m) :
    deriv (Flow.ratioLog (velocity A (peak A) p) (velocity B (peak B) p)) t < 0 := by
  have h : d ∈ Ioo p t := ⟨hpq.trans hqd,hdt⟩
  have ha := D.branchA d h
  have hb := D.branchB d h
  have hl := D.levels d h
  have H := hl.upper
  have hdd : d ∈ Ico d t := ⟨le_rfl,hdt⟩
  obtain ⟨_,h₁,h₂⟩ := (D.variation.compact hdt).H012 hε D.hp hpq hqd hde hq hd he hmid
  obtain ⟨a',b'⟩ := hl.matching h.1 ha hb
  have O := Ordinate.of_chart H hl.charts (k_zero hd) a' b'
  have L := Lower.of_panels h.1 (ha.panel (H.up d hdd)) (hb.panel (H.vp d hdd)) h₁ h₂
  exact early_estimate L O H T (D.hp.trans_lt h.1) htm h₁


/-- Lower transport remains available when both low integrals are
negative. Its integrability follows independently of their signs. -/
theorem Data.lower (D : Data ε a b c p t u A B l r z) (h : d ∈ Ioo p t) :
    Lower p d t (fun x => A x t) (fun x => B x t)
      (fun x => peak A x t) (fun x => peak B x t)
      (k ε a b c) (velocity A (peak A)) (velocity B (peak B)) := by
  have H := (D.levels d h).upper
  have hdd : d ∈ Ico d t := ⟨le_rfl,h.2⟩
  have ha := (D.branchA d h).panel (H.up d hdd)
  have hb := (D.branchB d h).panel (H.vp d hdd)
  have hi := (D.variation.compact h.2).integrable D.hp h.1.le
  refine ⟨h.1,ha.reg,hb.reg,ha.traces.1.sub hb.traces.1,ha.traces.2.sub hb.traces.2,
    ?_,hi 2,?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · simpa only [C,C₁,pow_one] using hi 1
  · intro x hx
    exact Jet.of_laws (κ := k ε a b c x) (X := A) (W := peak A)
      (ha.smooth x hx) (ha.laws x hx)
  · intro x hx
    have hj := Jet.of_laws (κ := (-(k ε a b c)) x) (X := B) (W := peak B)
      (hb.smooth x hx) (hb.laws x hx)
    simp only [Pi.neg_apply,neg_neg,neg_mul,mul_neg] at hj
    exact hj

/-- Positive derivative after the last turn in the two-turn case. -/
theorem Data.two_turn (D : Data ε a b c p t u A B l r z)
    (hpq : p < q) (hqd : q < d) (hd : P a b c (2*d) = 0) (hdt : d < t)
    (h₁ : StrictMonoOn (phi ε a b c) (Icc p q))
    (h₂ : StrictAntiOn (phi ε a b c) (Icc q d))
    (h₃ : phi ε a b c d ≤ phi ε a b c p)
    (h₄ : ∀ x > d, 0 < deriv (k ε a b c) x) :
    0 < deriv (Flow.ratioLog (velocity A (peak A) p) (velocity B (peak B) p)) t := by
  have h : d ∈ Ioo p t := ⟨hpq.trans hqd,hdt⟩
  have hd₀ := D.hp.trans_lt h.1
  have L := D.lower h
  have hl := D.levels d h
  have H := hl.upper
  obtain ⟨a',b'⟩ := hl.matching h.1 (D.branchA d h) (D.branchB d h)
  have O := Ordinate.of_chart H hl.charts (k_zero hd) a' b'
  have hw : ContinuousOn (k₁ ε a b c) (Icc d t) :=
    fun _ hx => (k₁_derivative (hd₀.trans_le hx.1)).continuousAt.continuousWithinAt
  have hdw : ContinuousOn (k₂ ε a b c) (Icc d t) :=
    fun _ hx => (k₂_cont (hd₀.trans_le hx.1)).continuousWithinAt
  have hneg : (∫ x in p..d, k ε a b c x * C₁ (fun x => A x t) (fun x => B x t)
      (fun x => peak A x t) (fun x => peak B x t) x) < 0 := by
    simpa only [C,C₁,pow_one] using
      (D.variation.compact hdt).negative D.hp hpq hqd h₃ h₁ h₂ 1
  have hpos : 0 ≤ ∫ x in d..t, k₁ ε a b c x * (peak A x t + peak B x t) := by
    obtain ⟨hu,hv,_⟩ := H.integrable
    have hi := (hu.add hv).continuousOn_mul (g := k₁ ε a b c)
      (by rw [uIcc_of_le hdt.le]; exact hw)
    have hzero : IntervalIntegrable (fun _ => (0 : ℝ)) volume d t := intervalIntegrable_const
    have hle : (∫ _ in d..t, (0:ℝ)) ≤
        ∫ x in d..t, k₁ ε a b c x * (peak A x t + peak B x t) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hdt.le hzero hi ?_
      intro x hx
      have hx' : x ∈ Ico d t := ⟨hx.1.le,hx.2⟩
      have hk := h₄ x hx.1
      rw [(k_derivative (hd₀.trans hx.1)).deriv] at hk
      exact (mul_pos hk (add_pos (H.up x hx') (H.vp x hx'))).le
    simpa using hle
  rw [L.transport.2, (O.transport H hw hdw).2]
  exact sub_pos.mpr (hneg.trans_le hpos)

/-- The configurations with at most two turns need only the simple
positive crossing test at a zero of the logarithmic ratio. -/
theorem Data.few (D : Data ε a b c p t u A B l r z)
    (hf : Classification.Few ε a b c p)
    (hn : ∃ x ∈ Ioo p t, phi ε a b c x < phi ε a b c p)
    (hp : ∃ x ∈ Ioo p t, phi ε a b c p < phi ε a b c x)
    (hL : Flow.ratioLog (velocity A (peak A) p) (velocity B (peak B) p) t = 0) :
    0 < deriv (Flow.ratioLog (velocity A (peak A) p) (velocity B (peak B) p)) t := by
  have h0 := D.variation.log_integral.symm.trans hL
  rcases hf with h | ⟨q,hpq,_,h₁,h₂⟩ | ⟨q,d,hpq,hqd,_,hd,h₁,h₂,h₃,h₄⟩
  · obtain ⟨x,hx,hneg⟩ := hn
    exact ((h self_mem_Ici hx.1.le hx.1).not_ge hneg.le).elim
  · have h := D.base.down_up D.hp hpq h₁ (h₂.mono Icc_subset_Ici_self) hp
    exact (h.ne h0.symm).elim
  · have hdt : d < t := by
      by_contra! h
      exact (D.base.up_down D.hp hpq h₁ (h₂.mono (Icc_subset_Icc le_rfl h)) hn).ne h0
    exact D.two_turn hpq hqd hd hdt h₁ h₂ (below_base hpq hqd h₁ h₂ h₃ hn).le h₄


end
end Septic.ArcLink
end
