import DSweep

/-! Compact level sets away from zero parameter. The large-peak estimate
uses an energy circle with shifted ordinate, so no uniform expansion at
the singular endpoint is needed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Rotor.DGlobal
open OddOrbit

variable {μ : Model} {m : ℝ → Model} {t B c a : ℝ}

theorem peak_upper (h : live μ t) :
    force μ (Real.sqrt (2*t)) ≤ α μ t := by
  have e := h.excursion
  have hy := e.ordinate_anti.antitoneOn
    (left_mem_Icc.mpr (e.left.trans e.right).le) (show (0:ℝ) ∈ _ from ⟨e.left.le,e.right.le⟩)
    e.left.le
  exact (peak_ordinate e).symm.trans_le hy

theorem lower_bound (h : live μ t) (_hb : 0 ≤ B)
    (hf : ∀ x > 0, 0 ≤ force μ x + B) :
    β μ t ≤ Real.sqrt (2*t) + B := by
  have e := h.excursion
  let x := fun j => Xp μ j t
  let y := fun j => Yp μ j t
  have h₀ : 0 < x 0 := e.positive 0 ⟨e.left,e.right⟩
  have hy : -B ≤ y 0 := by
    change -B ≤ Yp μ 0 t
    rw [e.turn]
    linarith [hf _ h₀]
  have hu : Real.sqrt (2*t) = x 0 := by simp only [x,Xp,AnalyticFlow.state_zero,z0,AnalyticFlow.peak]
  rw [hu]
  change -y (R μ t) ≤ x 0 + B
  by_cases hq : -B ≤ y (R μ t)
  · linarith
  have sub : Icc 0 (R μ t) ⊆ Icc (L μ t) (R μ t) := Icc_subset_Icc e.left.le le_rfl
  obtain ⟨j,hj,he⟩ := intermediate_value_Icc' e.right.le
    (show ContinuousOn y (Icc 0 (R μ t)) from fun _ hs =>
      (e.ode _ (sub hs)).dy.continuousAt.continuousWithinAt)
    (show -B ∈ Icc (y (R μ t)) (y 0) from ⟨(not_le.mp hq).le,hy⟩)
  have hp (s) (hs : s ∈ Ioo j (R μ t)) : 0 < x s :=
    e.positive _ ⟨e.left.trans (hj.1.trans_lt hs.1),hs.2⟩
  have ha := energy_down (μ := μ) (x := x) (y := y) (k := B) (l := j) (r := R μ t)
    (fun s hs => h.ode ⟨(e.left.le.trans hj.1).trans hs.1,hs.2⟩)
    hp (fun s hs => hf _ (hp s hs))
  have H := ha (left_mem_Icc.mpr hj.2) (right_mem_Icc.mpr hj.2) hj.2
  have hx : x j ≤ x 0 := e.monotone_parts.2.antitoneOn (left_mem_Icc.mpr e.right.le) hj hj.1
  have hx' : 0 ≤ x j := (show x (R μ t) = 0 from e.finish).symm.trans_le
    (e.monotone_parts.2.antitoneOn hj (right_mem_Icc.mpr e.right.le) hj.2)
  dsimp only at H
  rw [he,show x (R μ t) = 0 from e.finish] at H
  nlinarith

theorem Sweep.loss_at (g : Sweep m) (hc : 0 < c) (h : low m (c,t)) :
    ∃ x ∈ Ioo 0 (Real.sqrt (2*t)), force (m c) x < 0 := by
  have hp : live (m c) t := h.1
  have he : E (m c) t ≤ 0 := h.2
  have G := hp.moving.family
  have hz := height_at_peak hp.excursion
  obtain ⟨d,hd,hf⟩ := g.start c hc
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min (show 0 < d^2 / 2 by positivity) hp.hits.1)
  obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp hw'
  have hp' : 0 < phi (m c) w :=
    hf _ ⟨Real.sqrt_pos.mpr (by positivity), (Real.sqrt_lt' hd).mpr (by linarith)⟩
  have hh : (Yp (m c) (L (m c) t) t)^2 / 2 - (Yp (m c) (R (m c) t) t)^2 / 2 ≤ 0 := by
    rw [← sub_div]; exact he
  obtain ⟨u,hu,hn⟩ := loss G.graph G.peak ⟨w,⟨hw,hw₂.trans_eq hz.symm⟩,hp'⟩ hh
  rw [hz] at hu
  exact ⟨_,⟨Real.sqrt_pos.mpr (mul_pos two_pos hu.1),
    Real.sqrt_lt_sqrt (mul_pos two_pos hu.1).le (mul_lt_mul_of_pos_left hu.2 two_pos)⟩,hn⟩

theorem Sweep.box (g : Sweep m) (ha : 0 < a) :
    ∃ P u v, 0 < u ∧ ∀ c t, a ≤ c → low m (c,t) → c ≤ P ∧ t ∈ Icc u v := by
  obtain ⟨P,_,hP⟩ := g.last
  obtain ⟨d,hd,hf⟩ := g.start a ha
  obtain ⟨B,hB,hb⟩ := g.floor
  obtain ⟨D,hD,hD'⟩ := g.far B
  refine ⟨P,d^2/2,D^2/2,by positivity,?_⟩
  intro c t hc h
  have ht : live (m c) t := h.1
  have he : E (m c) t ≤ 0 := h.2
  have hcp := ha.trans_le hc
  obtain ⟨x,hx,hn⟩ := g.loss_at hcp h
  refine ⟨le_of_not_gt (fun e => hn.not_ge ((hP _ hx.1).trans (g.inc _ _ e.le _ hx.1))),?_,?_⟩
  · have hh : d ≤ x := le_of_not_gt fun e => hn.not_ge
      ((hf x ⟨hx.1,e⟩).le.trans (g.inc _ _ hc x hx.1))
    have hsq := Real.sq_sqrt (mul_pos two_pos ht.hits.1).le
    nlinarith [hx.2,hh.trans hx.2.le]
  · by_contra! e
    have hu : D < Real.sqrt (2*t) := (Real.lt_sqrt_of_sq_lt (by linarith))
    have hlo := lower_bound ht hB (fun x hx =>
      (hb x hx).trans (add_le_add_left (g.inc _ _ hcp.le x hx) _))
    have HH : β (m c) t < α (m c) t :=
      hlo.trans_lt (((hD' _ hu.le).trans_le (g.inc _ _ hcp.le _ (hD.trans hu))).trans_le
        (peak_upper ht))
    have hy := ht.β_pos
    have hz : E (m c) t = (α (m c) t ^ 2 - β (m c) t ^ 2) / 2 := by
      unfold E OddAxis.D AnalyticFlow.energy α β
      rw [neg_sq]
    rw [hz] at he
    nlinarith

def band (m : ℝ → Model) (a : ℝ) := {p : ℝ × ℝ | a ≤ p.1 ∧ low m p}

theorem Sweep.compact (g : Sweep m) (ha : 0 < a) : IsCompact (band m a) := by
  obtain ⟨P,u,v,hu,h⟩ := g.box ha
  have he : band m a = (Icc a P ×ˢ Icc u v) ∩ {p | low m p} := by
    ext p
    exact ⟨fun hp => ⟨⟨⟨hp.1,(h _ _ hp.1 hp.2).1⟩,(h _ _ hp.1 hp.2).2⟩,hp.2⟩,
      fun hp => ⟨hp.1.1.1,hp.2⟩⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (g.closed_on (isClosed_Icc.prod isClosed_Icc)
      (fun p hp => ⟨ha.le.trans hp.1.1,hu.trans_le hp.2.1⟩)) inter_subset_left

end Rotor.DGlobal
end
