import CertReal

/-! The physical first turn and unique intervening crossing follow from
the real interval enclosures. No sign of the actual trajectory is assumed. -/
open Set
noncomputable section
namespace Rotor.Cert
open Rotor.Enclosure Fast

def cut (j : Nat) : ℝ := j / 64
def cell (j : Nat) := Icc (cut j) (cut (j+1))
def Summary.last (s : Summary) := s.count - 1

theorem cut_zero : cut 0 = 0 := by simp [cut]
theorem cut_strict : StrictMono cut := by
  intro i j h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num : (0:ℝ) < 64)
theorem cut_pos (j : Nat) (h : 0 < j) : 0 < cut j := cut_zero ▸ cut_strict h
theorem cut_nonneg (j : Nat) : 0 ≤ cut j := by unfold cut; positivity

theorem locate {t : ℝ} {n : Nat} (ht : t ∈ Ico 0 (cut n)) :
    ∃ i < n, t ∈ Ico (cut i) (cut (i+1)) := by
  induction n with
  | zero => rw [cut_zero] at ht; exact (ht.2.not_ge ht.1).elim
  | succ n ih =>
    rcases lt_or_ge t (cut n) with h|h
    · obtain ⟨i,hi,hm⟩ := ih ⟨ht.1,h⟩
      exact ⟨i,Nat.lt_succ_of_lt hi,hm⟩
    · exact ⟨n,Nat.lt_succ_self n,h,ht.2⟩

structure Covered (r : Record) (j : Nat) (x v : ℝ → ℝ) : Prop where
  x0 : r.x.covers (x (cut j))
  v0 : r.v.covers (v (cut j))
  x1 : r.x1.covers (x (cut (j+1)))
  v1 : r.v1.covers (v (cut (j+1)))
  tube : ∀ u ∈ cell j, r.xt.covers (x u) ∧ r.vt.covers (v u)

variable {s : Summary} {rs : List Nat} {x v : ℝ → ℝ} {j : Nat}

structure Enclosed (s : Summary) (rs : List Nat) (x v : ℝ → ℝ) : Prop where
  ode : Arc x v s.m.accel (cut s.count)
  rest : v 0 = 0
  cover : ∀ j < s.count, Covered (row rs j) j x v

theorem sub_cell (h : j < s.count) : cell j ⊆ Icc 0 (cut s.count) :=
  Icc_subset_Icc (cut_nonneg j) (cut_strict.monotone h)

theorem sub_interior (h : j < s.count) :
    Ioo (cut j) (cut (j+1)) ⊆ Ioo 0 (cut s.count) :=
  Ioo_subset_Ioo (cut_nonneg j) (cut_strict.monotone h)

theorem Enclosed.dv (h : Enclosed s rs x v) (tr : Trace s rs)
    (hj : j < s.count) (u : ℝ) (hu : u ∈ Ioo (cut j) (cut (j+1))) :
    (row rs j).accn.covers (deriv v u) := by
  obtain ⟨hx,hv⟩ := (h.cover j hj).tube u (Ioo_subset_Icc_self hu)
  rw [(h.ode.dv u (sub_interior hj hu)).deriv,← (tr.tube j hj).eq]
  exact acceleration _ hx hv

theorem Enclosed.inc (h : Enclosed s rs x v) (tr : Trace s rs)
    (hj : j < s.count) (ha : 0 < (row rs j).accn.lo) : StrictMonoOn v (cell j) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.ode.cv.mono (sub_cell hj))
  rw [interior_Icc]
  exact fun t ht => (h.dv tr hj t ht).pos ha

theorem Enclosed.dec (h : Enclosed s rs x v) (tr : Trace s rs)
    (hj : j < s.count) (ha : (row rs j).accn.hi < 0) : StrictAntiOn v (cell j) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (h.ode.cv.mono (sub_cell hj))
  rw [interior_Icc]
  exact fun t ht => (h.dv tr hj t ht).neg ha

theorem Enclosed.descent (h : Enclosed s rs x v) (tr : Trace s rs)
    (u : ℝ) (hu : u ∈ Ioo 0 (cut s.last)) : v u < 0 := by
  obtain ⟨i,hi,hm⟩ := locate (show u ∈ Ico 0 (cut s.last) from ⟨hu.1.le,hu.2⟩)
  have hj : i < s.count := lt_of_lt_of_le hi (Nat.sub_le _ _)
  have hl : cut i ≤ cut (i+1) := cut_strict.monotone (Nat.le_succ _)
  have tr' := tr.turns i hj
  have cov := h.cover i hj
  have hi' : u ∈ cell i := Ico_subset_Icc_self hm
  rcases Nat.eq_zero_or_pos i with he|he
  · have d := h.dec tr hj (tr'.initial he).1
    have a : cut i = 0 := he ▸ cut_zero
    have b := d (left_mem_Icc.mpr hl) hi' (a.trans_lt hu.1)
    exact b.trans_eq (by rw [a,h.rest])
  have hk : i+1 < s.count := by unfold Summary.last at hi; omega
  obtain ⟨hx,hy,ha⟩ := tr'.mid he hk
  rcases ha with z|z|z
  · exact ((cov.tube _ hi').2).neg z
  · exact ((h.dec tr hj z).antitoneOn (left_mem_Icc.mpr hl) hi' hm.1).trans_lt
      (cov.v0.neg hx)
  · exact ((h.inc tr hj z) hi' (right_mem_Icc.mpr hl) hm.2).trans (cov.v1.neg hy)

structure Events (s : Summary) (x v : ℝ → ℝ) (a b : ℝ) : Prop where
  axis : a ∈ Ioo (cut s.axle) (cut (s.axle+1))
  turn : b ∈ Ioo (cut s.last) (cut s.count)
  time : 0 < a ∧ a < b
  hit : x a = 0 ∧ v a < 0
  stop : v b = 0 ∧ x b < 0
  transversal : 0 < deriv v b
  first : ∀ t ∈ Ioo 0 b, v t < 0
  unique : ∀ t ∈ Icc 0 b, x t = 0 ↔ t = a
  speed : ∀ t ∈ Icc 0 b, |v t| < 3

theorem Enclosed.events (h : Enclosed s rs x v) (tr : Trace s rs) :
    ∃ a b, Events s x v a b := by
  obtain ⟨h₁,h₂⟩ := tr.axisIndex
  have hid : s.last + 1 = s.count := by unfold Summary.last;omega
  have hj : s.last < s.count := by omega
  have hb : s.axle < s.last := by omega
  have he : s.axle < s.count := by omega
  have dv := h.cover s.last hj
  have dx := h.cover s.axle he
  obtain ⟨hv,hv',hv''⟩ := (tr.turns _ hj).final (h₁.trans hb) hid
  have hu := dv.v0.neg hv
  have hw := dv.v1.pos hv'
  have H := h.inc tr hj hv''
  have ht := cut_strict (Nat.lt_succ_self s.last)
  obtain ⟨b,bt,bv⟩ := intermediate_value_Icc ht.le (h.ode.cv.mono (sub_cell hj))
    (show (0:ℝ) ∈ Icc (v (cut s.last)) (v (cut (s.last+1))) from ⟨hu.le,hw.le⟩)
  have bl := bt.1.lt_of_ne (fun e => hu.ne (by rw [e,bv]))
  have br := bt.2.lt_of_ne (fun e => hw.ne' (by rw [← e,bv]))
  have bm : b < cut s.count := by rwa [← hid]
  have hn (t : ℝ) (ht' : t ∈ Ioo 0 b) : v t < 0 := by
    rcases lt_or_ge t (cut s.last) with l|l
    · exact h.descent tr t ⟨ht'.1,l⟩
    exact (H ⟨l,ht'.2.le.trans bt.2⟩ bt ht'.2).trans_eq bv
  obtain ⟨hxp,hxn,_⟩ := (tr.axes _ he).atAxis rfl
  have hp := dx.x0.pos hxp
  have hq := dx.x1.neg hxn
  have ha := cut_strict (Nat.lt_succ_self s.axle)
  obtain ⟨a,at',ax⟩ := intermediate_value_Icc' ha.le (h.ode.cx.mono (sub_cell he))
    (show (0:ℝ) ∈ Icc (x (cut (s.axle+1))) (x (cut s.axle)) from ⟨hq.le,hp.le⟩)
  have al := at'.1.lt_of_ne (fun e => hp.ne' (by rw [e,ax]))
  have ar := at'.2.lt_of_ne (fun e => hq.ne (by rw [← e,ax]))
  have ap := (cut_pos _ h₁).trans al
  have ab := ar.trans ((cut_strict.monotone hb).trans_lt bl)
  have hm : StrictAntiOn x (Icc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (h.ode.cx.mono (Icc_subset_Icc_right bm.le))
    rw [interior_Icc]
    intro t ht'
    rw [(h.ode.dx t ⟨ht'.1,ht'.2.trans bm⟩).deriv]
    exact hn t ht'
  have xp := ((hm ⟨ap.le,ab.le⟩ ⟨(ap.trans ab).le,le_rfl⟩ ab).trans_eq ax)
  refine ⟨a,b,⟨al,ar⟩,⟨bl,bm⟩,⟨ap,ab⟩,⟨ax,hn _ ⟨ap,ab⟩⟩,⟨bv,xp⟩,
    (h.dv tr hj b ⟨bl,br⟩).pos hv'',hn,?_,?_⟩
  · intro t ht'
    exact ⟨fun hy => hm.injOn ht' ⟨ap.le,ab.le⟩ (hy.trans ax.symm),fun hy => hy ▸ ax⟩
  · intro t ht'
    obtain ⟨i,hi,hi'⟩ := locate (show t ∈ Ico 0 (cut s.count) from ⟨ht'.1,ht'.2.trans_lt bm⟩)
    exact ((h.cover i hi).tube _ (Ico_subset_Icc_self hi')).2.cap (tr.speed _ hi) tr.bound.2

theorem all_events : ∀ a ∈ Log.records, ∀ x v,
    Enclosed a.1 a.2 x v → ∃ u t, Events a.1 x v u t :=
  fun _ ha _ _ h => h.events (physical_rows.2.2 _ ha)

end Rotor.Cert
end
