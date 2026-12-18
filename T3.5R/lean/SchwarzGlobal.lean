module

public import SchwarzIntegral
public import T2
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Appendix D4. The scalar profile is obtained directly from the positive-axis
jet. A section over each peak gives the two integral transport identities.
The Rolle argument counts repetitions by the successive derivatives. -/

open Set MeasureTheory Septic
open T35.SchwarzIntegral

noncomputable section
namespace T35.SchwarzGlobal

variable {k l l' : ℝ → ℝ} {d e m t : ℝ}

/-- A single minimum followed by convex growth beyond m. -/
structure Profile (d m e : ℝ) (k l l' : ℝ → ℝ) : Prop where
  dm : d < m
  me : m < e
  kd : k d = 0
  ke : k e = 0
  dl : ∀ x ≥ d, HasDerivAt l (l' x) x
  dk : ∀ x ≥ d, HasDerivAt k (l x) x
  cont : ∀ x ≥ d, ContinuousAt l' x
  zero : l m = 0
  left : ∀ x ∈ Ico d m, l x < 0
  right : ∀ x > m, 0 < l x
  convex : ∀ x ≥ m, 0 < l' x

theorem Profile.cut (G : Profile d m e k l l') (ht : m < t) :
    Cut d m (min t e) t (-k) l l' := by
  have hms : m < min t e := lt_min ht G.me
  have mo : StrictMonoOn k (Icc m e) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (G.dk x (G.dm.le.trans hx.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(G.dk x (G.dm.le.trans hx.1.le)).deriv]
    exact G.right x hx.1
  have he : k (min t e) ≤ k e :=
    mo.monotoneOn ⟨hms.le, min_le_right _ _⟩ (right_mem_Icc.mpr G.me.le) (min_le_right _ _)
  rw [G.ke] at he
  refine ⟨G.dm, hms, min_le_left _ _, ?_, ?_, neg_nonneg.mpr he, G.zero, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total t e with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (by rw [min_eq_right h, Pi.neg_apply, G.ke, neg_zero])
  · rw [Pi.neg_apply, G.kd, neg_zero]
  · exact fun x hx => (G.dk x hx.1).neg.continuousAt.continuousWithinAt
  · exact fun x hx => (G.dl x hx.1).continuousAt.continuousWithinAt
  · exact fun x hx => (G.cont x hx.1).continuousWithinAt
  · exact fun x hx => (G.dk x hx.1.le).neg
  · exact fun x hx => G.dl x hx.1.le
  · exact fun x hx => (G.left x ⟨hx.1.le, hx.2⟩).le
  · exact fun x hx => (G.right x hx.1).le
  · exact fun x hx => (G.convex x hx.1.le).le

open Shape

theorem profile_of_jet {F p q r : ℝ → ℝ} {ε a b c w : ℝ} (J : Jet F p q r)
    (hε : 0 < ε) (ha : 0 < a) (hab : a < b) (hbw : b < w) (hwc : w < c)
    (hFa : F a = 0) (hFb : F b = 0) (hFc : F c = 0) (hFw : F w < 0) :
    ∃ m, Profile (b/2) m (c/2) (Shape.k ε F) (k₁ ε F p) (k₂ ε F p q) := by
  obtain ⟨m, ⟨hm, hm'⟩, hz, hl, hr, hc⟩ := J.shape hε ha hab hbw hwc hFa hFb hFc hFw
  have hb : 0 < b / 2 := by linarith only [ha, hab]
  have eq (x : ℝ) (hx : b / 2 ≤ x) :
      deriv (Shape.k ε F) x = k₁ ε F p x := (J.dk (hb.trans_le hx)).deriv
  refine ⟨m, hm, hm', ?_, ?_, (fun x hx => J.dk₁ (hb.trans_le hx)),
    (fun x hx => J.dk (hb.trans_le hx)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Shape.k, mul_div_cancel₀ _ two_ne_zero, hFb, mul_zero, zero_div]
  · rw [Shape.k, mul_div_cancel₀ _ two_ne_zero, hFc, mul_zero, zero_div]
  · intro x hx
    have hp := mul_pos two_pos (hb.trans_le hx)
    have cp := ((J.dG₂ (2*x) hp).comp x ((hasDerivAt_id' x).const_mul (2 : ℝ))).continuousAt
    exact (continuousAt_const.mul cp).div ((sqrt_twice (hb.trans_le hx)).continuousAt.pow 5)
      (pow_ne_zero _ (Real.sqrt_pos.mpr hp).ne')
  · exact (eq m hm.le).symm.trans hz
  · intro x hx
    rw [← eq x hx.1]
    exact hl x hx
  · intro x hx
    rw [← eq x (hm.trans hx).le]
    exact hr x hx
  · intro x hx
    have h := hc x hx
    rw [(J.ddk ((hb.trans hm).trans_le hx)).deriv] at h
    exact h

/-- Traces P,Q over the height variable and the two transport formulas at a
fixed peak. D₁ and Z₀ are the actual slope and Schwarzian difference at the
axis. The positive low integrals are kept separate here. -/
structure Section (d t : ℝ) (k l l' : ℝ → ℝ) (D₁ Z₀ : ℝ) where
  P : ℝ → ℝ
  Q : ℝ → ℝ
  U : ℝ → ℝ
  V : ℝ → ℝ
  branch : Pair d t (-k) P Q U V
  H₁ : ℝ
  H₂ : ℝ
  h₁ : 0 < H₁
  h₂ : 0 < H₂
  slope : D₁ = (∫ x in d..t, l x * (U x + V x)) - H₁
  schwarz : Z₀ = 3 * H₂ + l d * density P Q U V d + ∫ x in d..t, l' x * density P Q U V x

theorem Section.early {D₁ Z₀ : ℝ} (S : Section d t k l l' D₁ Z₀)
    (G : Profile d m e k l l') (hdt : d < t) (ht : t ≤ m) : D₁ < 0 := by
  have hcl : ContinuousOn l (uIcc d t) := by
    rw [uIcc_of_le hdt.le]
    exact fun x hx => (G.dl x hx.1).continuousAt.continuousWithinAt
  have iu := (S.branch.a.integrable hdt.le).1
  have iv := (S.branch.b.integrable hdt.le).1
  have hn : 0 ≤ ∫ x in d..t, -(l x * (S.U x + S.V x)) := by
    apply SchwarzIntegral.nonneg hdt.le ((iu.add iv).continuousOn_mul hcl).neg
    intro x hx
    have h : x ∈ Ico d t := ⟨hx.1.le, hx.2⟩
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (G.left x ⟨h.1, h.2.trans_le ht⟩).le
      (add_nonneg (S.branch.a.speed x h) (S.branch.b.speed x h)))
  rw [intervalIntegral.integral_neg] at hn
  linarith only [hn, S.slope, S.h₁]

variable {I : Set ℝ} {X Y D : ℝ → ℝ}

/-- The functions X,Y denote the two positive axis velocities.
No comparison between the zeros of D' and of the ratio is assumed. -/
structure Axis (I : Set ℝ) (X Y D : ℝ → ℝ) (d : ℝ) : Prop where
  connected : I.OrdConnected
  domain : IsOpen I
  cx : ∀ t ∈ I, Flow.Regular X t
  cy : ∀ t ∈ I, Flow.Regular Y t
  diff : ∀ t ∈ I, HasDerivAt D (X t - Y t) t
  low : ∀ t ∈ I, t ≤ d → 0 < Flow.ratioLog X Y t

theorem Axis.transfer (A : Axis I X Y D d) :
    Count.Transfer D (Flow.ratioLog X Y) I := by
  apply Count.transfer_of_exp_identity (B := Y) A.domain (fun t ht => (A.cy t ht).pos.ne')
    (fun t ht => (A.cy t ht).first) (fun t ht => (A.cy t ht).second)
  · exact fun t ht => (Flow.ratioLog_derivative (A.cx t ht).first (A.cy t ht).first
      (A.cx t ht).pos.ne' (A.cy t ht).pos.ne').differentiableAt
  · exact fun t ht => (Flow.ratioLog_second (A.cx t ht) (A.cy t ht)).differentiableAt
  · intro t ht
    rw [(A.diff t ht).deriv, Flow.ratioLog,
      Real.exp_log (div_pos (A.cx t ht).pos (A.cy t ht).pos)]
    have h0 := (A.cy t ht).pos.ne'
    field_simp

/-- Every critical point of the logarithmic ratio above d is a strict
minimum with strictly positive second derivative. -/
theorem Axis.positive (A : Axis I X Y D d) (G : Profile d m e k l l')
    (S : ∀ t ∈ I, d < t →
      Section d t k l l' (deriv (Flow.ratioLog X Y) t) (Flow.Z X Y t))
    (t : ℝ) (ht : t ∈ I ∩ Ioi d) (hz : deriv (Flow.ratioLog X Y) t = 0) :
    0 < deriv (deriv (Flow.ratioLog X Y)) t := by
  let R := S t ht.1 ht.2
  rcases le_or_gt t m with he | he
  · exact ((R.early G ht.2 he).ne hz).elim
  exact R.branch.stationary (G.cut he) R.h₁ R.h₂ R.slope R.schwarz
    (Flow.schwarz_difference (A.cx t ht.1) (A.cy t ht.1)) hz

theorem Axis.no_four (A : Axis I X Y D d) (G : Profile d m e k l l')
    (S : ∀ t ∈ I, d < t →
      Section d t k l l' (deriv (Flow.ratioLog X Y) t) (Flow.Z X Y t))
    {a b c f : ℝ} (roots : Count.Four D I a b c f) : False := by
  apply Count.at_most_three (s := d) A.connected
    (fun t ht => (A.diff t ht).continuousAt.continuousWithinAt) _ _ _
    (A.positive G S) A.transfer roots
  · exact fun t ht => (Flow.ratioLog_derivative (A.cx t ht).first (A.cy t ht).first
      (A.cx t ht).pos.ne' (A.cy t ht).pos.ne').continuousAt.continuousWithinAt
  · exact fun t ht => (Flow.ratioLog_second (A.cx t ht.1)
      (A.cy t ht.1)).continuousAt.continuousWithinAt
  · intro t ht hz
    exact lt_of_not_ge (fun h => (A.low t ht h).ne' hz)

/- The derivative marks from Multiplicity.lean, restricted to the abstract
counting problem so that no fixed-degree return map is needed. Four marks
include every zero whose first three derivatives vanish. -/
def weight (f : ℝ → ℝ) (x : ℝ) : ℕ :=
  if f x = 0 then
    if deriv f x = 0 then
      if deriv (deriv f) x = 0 then
        if deriv (deriv (deriv f)) x = 0 then 4 else 3
      else 2
    else 1
  else 0

variable {f : ℝ → ℝ}

def marks (f : ℝ → ℝ) (I : Set ℝ) : Set (ℝ ×ₗ ℕ) :=
  {p | (ofLex p).1 ∈ I ∧ (ofLex p).2 < weight f (ofLex p).1}

open Septic.Count
variable {p q r s : ℝ ×ₗ ℕ}

theorem marked_root (hp : p ∈ marks f I) : f (ofLex p).1 = 0 := by
  by_contra h
  have h₁ := hp.2
  simp [weight,h] at h₁

theorem marked_pair (hp : p ∈ marks f I) (hq : q ∈ marks f I) (h : p < q) :
    Two f I (ofLex p).1 (ofLex q).1 := by
  obtain ⟨hl,hr⟩ := Prod.Lex.lt_iff'.mp h
  refine ⟨hp.1,hq.1,hl,marked_root hp,marked_root hq,?_⟩
  intro he
  have hn := hr he
  have hu := hq.2
  rw [he]
  by_contra ne
  rw [weight,ite_eq_left (marked_root hq),ite_eq_right ne] at hu
  omega

theorem marked_three (hp : p ∈ marks f I) (hq : q ∈ marks f I) (hr : r ∈ marks f I)
    (h : p < q) (k : q < r) : Three f I (ofLex p).1 (ofLex q).1 (ofLex r).1 := by
  have a := marked_pair hp hq h
  have b := marked_pair hq hr k
  refine ⟨a,b,?_⟩
  intro e
  have ea := a.le.antisymm (b.le.trans e.ge)
  have eb := ea.symm.trans e
  have ha := (Prod.Lex.lt_iff'.mp h).2 ea
  have hb := (Prod.Lex.lt_iff'.mp k).2 eb
  have hd := b.twice eb
  rw [eb] at hd
  have hu := hr.2
  rw [e]
  by_contra ne
  rw [weight,ite_eq_left b.zb,ite_eq_left hd,ite_eq_right ne] at hu
  omega

theorem marked_four (hp : p ∈ marks f I) (hq : q ∈ marks f I) (hr : r ∈ marks f I)
    (hs : s ∈ marks f I) (h : p < q) (k : q < r) (m : r < s) :
    Four f I (ofLex p).1 (ofLex q).1 (ofLex r).1 (ofLex s).1 := by
  have a := marked_three hp hq hr h k
  have b := marked_three hq hr hs k m
  refine ⟨a,b,?_⟩
  intro e
  have ea := a.ab.le.antisymm (b.ab.le.trans (b.bc.le.trans e.ge))
  have eb := b.ab.le.antisymm (b.bc.le.trans (e.ge.trans ea.le))
  have ec := (ea.trans eb).symm.trans e
  have ha := (Prod.Lex.lt_iff'.mp h).2 ea
  have hb := (Prod.Lex.lt_iff'.mp k).2 eb
  have hc := (Prod.Lex.lt_iff'.mp m).2 ec
  have hd := b.bc.twice ec
  have he := b.thrice (eb.trans ec)
  rw [ec] at hd
  rw [eb,ec] at he
  have hu := hs.2
  rw [e]
  by_contra ne
  rw [weight,ite_eq_left b.bc.zb,ite_eq_left hd,ite_eq_left he,ite_eq_right ne] at hu
  omega

theorem choose_marks {n : ℕ} (h : (n : ℕ∞) ≤ (marks f I).encard) :
    ∃ a : Fin n ↪o (ℝ ×ₗ ℕ), ∀ i, a i ∈ marks f I := by
  obtain ⟨s,hs,hc⟩ := Set.exists_subset_encard_eq h
  have hf := Set.finite_of_encard_le_coe hc.le
  rw [hf.encard_eq_coe_toFinset_card] at hc
  have hcard : hf.toFinset.card = n := by exact_mod_cast hc
  exact ⟨hf.toFinset.orderEmbOfFin hcard,
    fun i => hs (hf.mem_toFinset.mp (hf.toFinset.orderEmbOfFin_mem hcard i))⟩

/-- The global bound in the peak coordinate, including multiple zeros. -/
theorem Axis.total (A : Axis I X Y D d) (G : Profile d m e k l l')
    (S : ∀ t ∈ I, d < t →
      Section d t k l l' (deriv (Flow.ratioLog X Y) t) (Flow.Z X Y t)) :
    (marks D I).encard ≤ 3 := by
  by_contra! hn
  have h₄ : ((4 : ℕ) : ℕ∞) ≤ (marks D I).encard :=
    (show (3 : ℕ∞) + 1 ≤ (marks D I).encard from Order.add_one_le_of_lt hn)
  obtain ⟨u, hu⟩ := choose_marks h₄
  exact A.no_four G S (marked_four (hu 0) (hu 1) (hu 2) (hu 3)
    (u.strictMono (by decide)) (u.strictMono (by decide)) (u.strictMono (by decide)))

/-- In the three-crossing case the jet alone supplies the whole scalar
profile. The remaining inputs concern the axis and the transported arcs. -/
theorem total_of_jet {F p₀ q₀ r₀ : ℝ → ℝ} {ε a b c w : ℝ} (J : Jet F p₀ q₀ r₀)
    (hε : 0 < ε) (ha : 0 < a) (hab : a < b) (hbw : b < w) (hwc : w < c)
    (hFa : F a = 0) (hFb : F b = 0) (hFc : F c = 0) (hFw : F w < 0)
    (A : Axis I X Y D (b/2))
    (S : ∀ t ∈ I, b/2 < t →
      Section (b/2) t (Shape.k ε F) (k₁ ε F p₀) (k₂ ε F p₀ q₀)
        (deriv (Flow.ratioLog X Y) t) (Flow.Z X Y t)) :
    (marks D I).encard ≤ 3 := by
  obtain ⟨_, G⟩ := profile_of_jet J hε ha hab hbw hwc hFa hFb hFc hFw
  exact A.total G S

end T35.SchwarzGlobal

#print axioms T35.SchwarzGlobal.profile_of_jet
#print axioms T35.SchwarzGlobal.Axis.no_four
#print axioms T35.SchwarzGlobal.total_of_jet
