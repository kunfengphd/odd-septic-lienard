module
public import OrbitZero
public import NaturalDomain
public import Heights

@[expose] public section
/-!
# Multiple roots for the intrinsic return map

The small-count argument only uses the derivative of the logarithmic
ratio at its zeros. The order comparisons use the physical next hit,
including its domain of definition.
-/
open Set Filter
open scoped Topology
namespace Septic
open Physical Section
noncomputable section
variable {I J : Set ℝ} {A B P Q D L : ℝ → ℝ} {ε a b c d m x y z w : ℝ}

theorem Count.upward_zero (hi : J.OrdConnected) (hc : ContinuousOn L J)
    (hp : ∀ t ∈ J, L t = 0 → 0 < deriv L t) (r : Count.Two L J x y) : False := by
  rcases r.le.eq_or_lt with e|e
  · exact (hp x r.lo r.za).ne' (r.twice e)
  have right : ∀ᶠ t in 𝓝[>] x, 0 < L t := by
    have he := eventually_nhdsWithin_sign_eq_of_deriv_pos (hp x r.lo r.za) r.za
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with t ht (h : x < t)
    rw [← sign_eq_one_iff,ht,sign_eq_one_iff]
    exact sub_pos.mpr h
  obtain ⟨u,hu,hpu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT e)).and right).exists
  have hui := hi.out r.lo r.hi (Ioo_subset_Icc_self hu)
  have hs := hi.out hui r.hi
  have compact : IsCompact (Icc u y ∩ L ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset
    ((hc.mono hs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left
  obtain ⟨v,hv,hmin⟩ := compact.exists_isLeast ⟨y, ⟨hu.2.le,le_rfl⟩,r.zb⟩
  have ev : L v = 0 := hv.2
  have huv := hv.1.1.lt_of_ne (fun h => hpu.ne' (h ▸ ev))
  have left : ∀ᶠ t in 𝓝[<] v, L t < 0 := by
    have he := eventually_nhdsWithin_sign_eq_of_deriv_pos (hp v (hs hv.1) ev) ev
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with t ht (h : t < v)
    rw [← sign_eq_neg_one_iff,ht,sign_eq_neg_one_iff]
    exact sub_neg.mpr h
  obtain ⟨j,hj,hnj⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT huv)).and left).exists
  have hjy := hj.2.le.trans hv.1.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hj.1.le
    (hc.mono (Subset.trans (Icc_subset_Icc le_rfl hjy) hs))
    (show (0 : ℝ) ∈ Icc (L j) (L u) from ⟨hnj.le,hpu.le⟩)
  exact (ht.2.trans_lt hj.2).not_ge (hmin (show t ∈ Icc u y ∩ L ⁻¹' {0} from
    ⟨⟨ht.1,ht.2.trans hjy⟩,he⟩))

theorem two_of_upward (hi : J.OrdConnected) (ho : IsOpen J)
    (hc : ContinuousOn D J) (hp : ∀ t ∈ J, Flow.Regular P t)
    (hq : ∀ t ∈ J, Flow.Regular Q t)
    (key : ∀ t ∈ J, deriv D t = P t - Q t)
    (up : ∀ t ∈ J, Flow.ratioLog P Q t = 0 → 0 < deriv (Flow.ratioLog P Q) t)
    (r : Count.Three D J x y z) : False := by
  have hL : ∀ t ∈ J, DifferentiableAt ℝ (Flow.ratioLog P Q) t :=
    fun t ht => (Flow.ratioLog_derivative (hp t ht).first (hq t ht).first
      (hp t ht).pos.ne' (hq t ht).pos.ne').differentiableAt
  have hL' : ∀ t ∈ J, DifferentiableAt ℝ (deriv (Flow.ratioLog P Q)) t :=
    fun t ht => (Flow.ratioLog_second (hp t ht) (hq t ht)).differentiableAt
  have hexp : ∀ t ∈ J, deriv D t = Q t * (Real.exp (Flow.ratioLog P Q t) - 1) := by
    intro t ht
    rw [key t ht,Flow.ratioLog,Real.exp_log (div_pos (hp t ht).pos (hq t ht).pos)]
    have h0 := (hq t ht).pos.ne'
    field_simp
  have tr := Count.transfer_of_exp_identity ho (fun t ht => (hq t ht).pos.ne')
    (fun t ht => (hq t ht).first) (fun t ht => (hq t ht).second) hL hL' hexp
  exact Count.at_most_two_displacement hi hc (fun _ _ => Count.upward_zero hi
    (fun t ht => (hL t ht).continuousAt.continuousWithinAt) up) tr r

theorem Physical.Chart.next (H : Chart ε a b c I A B) (t : ℝ) (ht : t ∈ I) :
    nextHit ε a b c (A t) = B t :=
  (right_next.mp ((H.cover _ _).mpr ⟨t,ht,rfl,rfl⟩)).2

theorem Physical.Chart.start_eq (H : Chart ε a b c I A B) : starts ε a b c = A '' I := by
  ext s
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,ht,h,_⟩ := (H.cover _ _).mp hu
    exact ⟨t,ht,h⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨B t,(H.cover _ _).mpr ⟨t,ht,rfl,rfl⟩⟩

theorem Physical.Chart.domain_eq (H : Chart ε a b c I A B) :
    returnDomain ε a b c = domain A (nextHit ε a b c) I := by
  unfold returnDomain domain
  rw [H.start_eq]

theorem Physical.Chart.next_order (H : Chart ε a b c I A B)
    (hx : x ∈ I) (hz : A x ∈ returnZeros ε a b c) :
    ReturnMap.SameOrder (ReturnMap.displacement (nextHit ε a b c)) (A x) (gap A B) x := by
  have h := hz.1.2
  rw [H.start_eq,H.next x hx] at h
  exact ReturnMap.return_order_on H.isOpen H.interval H.upper.reg H.lower.reg H.upper.inc H.lower.inc
    H.next hx (H.upper.pos x hx) h hz.2 EventuallyEq.rfl

theorem Physical.Chart.pull_three (H : Chart ε a b c I A B)
    (h : Count.Three (ReturnMap.displacement (nextHit ε a b c)) (returnDomain ε a b c) x y z) :
    ∃ p q r, Count.Three (gap A B) I p q r := by
  have mono := H.upper.strict H.interval
  obtain ⟨p,hp,rfl⟩ := H.start_eq ▸ h.ab.lo.1
  obtain ⟨q,hq,rfl⟩ := H.start_eq ▸ h.bc.lo.1
  obtain ⟨r,hr,rfl⟩ := H.start_eq ▸ h.bc.hi.1
  have op := H.next_order hp ⟨h.ab.lo,h.ab.za⟩
  have oq := H.next_order hq ⟨h.bc.lo,h.bc.za⟩
  have or' := H.next_order hr ⟨h.bc.hi,h.bc.zb⟩
  have pq : Count.Two (gap A B) I p q :=
    ⟨hp,hq,(mono.le_iff_le hp hq).mp h.ab.le,op.zero.mp h.ab.za,oq.zero.mp h.bc.za,
      fun e => (op.one h.ab.za).mp (h.ab.twice (congrArg A e))⟩
  have qr : Count.Two (gap A B) I q r :=
    ⟨hq,hr,(mono.le_iff_le hq hr).mp h.bc.le,oq.zero.mp h.bc.za,or'.zero.mp h.bc.zb,
      fun e => (oq.one h.bc.za).mp (h.bc.twice (congrArg A e))⟩
  refine ⟨p,q,r,pq,qr,?_⟩
  intro e
  have e' := pq.le.antisymm (qr.le.trans e.ge)
  exact (op.two h.ab.za (h.ab.twice (congrArg A e'))).mp (h.thrice (congrArg A e))

def BoundTwo (ε a b c : ℝ) := ∀ x y z, ¬Count.Three
  (ReturnMap.displacement (nextHit ε a b c)) (returnDomain ε a b c) x y z

def BoundThree (ε a b c : ℝ) := ∀ w x y z, ¬Count.Four
  (ReturnMap.displacement (nextHit ε a b c)) (returnDomain ε a b c) w x y z

theorem BoundTwo.weaken (h : BoundTwo ε a b c) : BoundThree ε a b c :=
  fun _ _ _ _ p => h _ _ _ p.abc

theorem Axis.small_count (hε : 0 < ε) (h : ∀ t ∈ Axis.heights ε a b c, Axis.ExtendsAt ε a b c t)
    (up : ∀ t ∈ Axis.relevant ε a b c, Axis.logRatio ε a b c t = 0 →
      0 < deriv (Axis.logRatio ε a b c) t) : BoundTwo ε a b c := by
  have H := Axis.chart_of_extension h
  intro x y z r
  obtain ⟨p,q,s,f⟩ := H.pull_three r
  have ep := Axis.relevant_of_zero hε f.ab.lo f.ab.za
  have eq := Axis.relevant_of_zero hε f.bc.lo f.bc.za
  have es := Axis.relevant_of_zero hε f.bc.hi f.bc.zb
  have ff : Count.Three (gap (Axis.topEnd ε a b c) (Axis.botEnd ε a b c))
      (Axis.relevant ε a b c) p q s :=
    ⟨{f.ab with lo := ep,hi := eq},{f.bc with lo := eq,hi := es},f.thrice⟩
  exact two_of_upward (Axis.relevant_interval Axis.heights_connected) (Axis.relevant_open h)
    (fun _ ht => (gap_deriv H.upper H.lower ht.1).continuousAt.continuousWithinAt)
    (fun _ ht => H.upper.vel ht.1) (fun _ ht => H.lower.vel ht.1)
    (fun _ ht => (gap_deriv H.upper H.lower ht.1).deriv) up ff

theorem Axis.large_count (hε : 0 < ε) (h : ∀ t ∈ Axis.heights ε a b c, Axis.ExtendsAt ε a b c t)
    (cut : ∀ t ∈ Axis.relevant ε a b c, Axis.logRatio ε a b c t = 0 → d < t)
    (early : ∀ t ∈ Axis.relevant ε a b c, d < t → t ≤ m → deriv (Axis.logRatio ε a b c) t < 0)
    (arcs : ∀ t ∈ Axis.relevant ε a b c, m < t → ArcData d m t
      (Flow.Z (Axis.upperRate ε a b c) (Axis.lowerRate ε a b c) t) (deriv (Axis.logRatio ε a b c) t)) :
    BoundThree ε a b c := by
  have H := Axis.chart_of_extension h
  let E : Estimates (Axis.heights ε a b c) (Axis.relevant ε a b c)
      (Axis.topEnd ε a b c) (Axis.botEnd ε a b c) d m :=
    ⟨Axis.relevant_interval Axis.heights_connected,Axis.relevant_open h,inter_subset_left,
      fun _ ht => Axis.relevant_of_zero hε ht,cut,early,arcs⟩
  intro w x y z r
  rw [H.domain_eq] at r
  obtain ⟨_,_,_,_,roots⟩ := pull_back H.interval H.isOpen H.upper H.lower H.next r
  exact E.gap_bound H.upper H.lower roots

end
end Septic
end
