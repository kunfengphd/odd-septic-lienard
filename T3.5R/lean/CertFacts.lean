import CertDecode
import CertAll

namespace Rotor.Cert.Fast

variable {s : Summary} {rs : List Nat} {j r : Nat} {p q : B}

theorem length_chain (hc : chain s rs j p q = true) : j + rs.length = s.count := by
  induction rs generalizing j p q with
  | nil => simpa only [chain,List.length_nil,Nat.add_zero,Nat.beq_eq] using hc
  | cons r rs ih =>
    simp only [chain,Bool.and_eq_true] at hc
    rw [List.length_cons,← ih hc.2]
    omega

theorem get_chain (hc : chain s rs j p q = true) (i : Nat) (hi : i < rs.length) :
    step s (j+i) rs[i] = true ∧
    eq (if i = 0 then p else interval rs[i-1] 6) (interval rs[i] 0) = true ∧
    eq (if i = 0 then q else interval rs[i-1] 7) (interval rs[i] 1) = true := by
  induction rs generalizing j p q i with
  | nil => simp at hi
  | cons r rs ih =>
    simp only [chain,Bool.and_eq_true] at hc
    cases i with
    | zero => exact ⟨hc.1.2,hc.1.1⟩
    | succ i =>
      have h := ih hc.2 i (by simpa using hi)
      rw [show j+i.succ=j.succ+i by omega]
      cases i <;> simpa using h

def row (rs : List Nat) (j : Nat) : Record := read rs[j]!

structure Axis (s : Summary) (j : Nat) (a : Record) : Prop where
  pre : j < s.axle → 0 < a.xt.lo
  atAxis : j = s.axle → 0 < a.x.lo ∧ a.x1.hi < 0 ∧ a.vt.hi < 0
  post : s.axle < j → a.xt.hi < 0

structure Turn (s : Summary) (j : Nat) (a : Record) : Prop where
  initial : j = 0 → a.accn.hi < 0 ∧ a.v1.hi < 0
  mid : 0 < j → j+1 < s.count → a.v.hi < 0 ∧ a.v1.hi < 0 ∧
    (a.vt.hi < 0 ∨ a.accn.hi < 0 ∨ 0 < a.accn.lo)
  final : 0 < j → j+1 = s.count → a.v.hi < 0 ∧ 0 < a.v1.lo ∧ 0 < a.accn.lo

theorem axis_ok (ha : axis s j r = true) : Axis s j (read r) := by
  unfold axis at ha
  simp only [Nat.ble_eq,Nat.beq_eq] at ha
  by_cases h : j < s.axle
  · rw [ite_eq_left (show j.succ ≤ s.axle from h)] at ha
    exact ⟨fun _ => pos_ok ha,fun e => False.elim (h.ne e),fun e => False.elim (h.not_ge e.le)⟩
  rw [ite_eq_right (show ¬ j.succ ≤ s.axle from h)] at ha
  split at ha
  · rename_i he
    simp only [Bool.and_eq_true] at ha
    exact ⟨fun h' => False.elim (h h'),fun _ =>
      ⟨pos_ok ha.1.1.1,neg_ok ha.1.1.2,neg_ok ha.1.2⟩,fun e => False.elim (e.ne he.symm)⟩
  · rename_i he
    exact ⟨fun h' => False.elim (h h'),fun e => False.elim (he e),fun _ => neg_ok ha⟩

theorem turn_ok (ht : stop s j r = true) : Turn s j (read r) := by
  unfold stop at ht
  simp only [Nat.beq_eq] at ht
  split at ht
  · rename_i he
    simp only [Bool.and_eq_true] at ht
    exact ⟨fun _ => ⟨neg_ok ht.1.2,neg_ok ht.2⟩,fun h _ => False.elim (h.ne' he),
      fun h _ => False.elim (h.ne' he)⟩
  rename_i he
  split at ht
  · rename_i hf
    simp only [Bool.and_eq_true] at ht
    exact ⟨fun h => False.elim (he h),fun _ h => False.elim (h.ne hf),fun _ _ =>
      ⟨neg_ok ht.1.1.1,pos_ok ht.1.1.2,pos_ok ht.1.2⟩⟩
  rename_i hf
  simp only [Bool.and_eq_true,Bool.or_eq_true] at ht
  refine ⟨fun h => False.elim (he h),fun _ _ => ⟨neg_ok ht.1.1,neg_ok ht.1.2,?_⟩,
    fun _ e => False.elim (hf e)⟩
  rcases ht.2 with (h|h)|h
  · exact Or.inl (neg_ok h)
  · exact Or.inr (Or.inl (neg_ok h))
  · exact Or.inr (Or.inr (pos_ok h))

structure Trace (s : Summary) (rs : List Nat) : Prop where
  count : rs.length = s.count
  axisIndex : 0 < s.axle ∧ s.axle + 1 < s.count
  bound : 0 < s.peak ∧ s.peak < 3*S
  grid : s.turn.hi * E8 < s.dst*S
  tube : ∀ j < s.count, Guard s.m (row rs j)
  axes : ∀ j < s.count, Axis s j (row rs j)
  turns : ∀ j < s.count, Turn s j (row rs j)
  speed : ∀ j < s.count, -s.peak ≤ (row rs j).vt.lo ∧ (row rs j).vt.hi ≤ s.peak
  links : ∀ j < s.count, 0 < j →
    (row rs (j-1)).x1 = (row rs j).x ∧ (row rs (j-1)).v1 = (row rs j).v

theorem trace (h : check s rs = true) : Trace s rs := by
  obtain ⟨hm,hc⟩ := (Bool.and_eq_true _ _).mp h
  have hl : rs.length = s.count := by simpa using length_chain hc
  simp only [Summary.meta,ordered,Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi,hi'⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hv⟩,_⟩,hg⟩,hp⟩,hb⟩,hk⟩ := hm
  have hp' := hp.trans_le (hv.trans hb)
  have hs (j : Nat) (hj : j < rs.length) := (get_chain hc j hj).1
  simp only [step,Bool.and_eq_true,Nat.zero_add] at hs
  refine ⟨hl,⟨hi,hi'⟩,⟨hp',hk⟩,hg,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [← hl] at hj
    rw [row,getElem!_pos rs j hj]
    exact guard_ok (hs j hj).2
  · intro j hj
    rw [← hl] at hj
    rw [row,getElem!_pos rs j hj]
    exact axis_ok (hs j hj).1.1.1.2
  · intro j hj
    rw [← hl] at hj
    rw [row,getElem!_pos rs j hj]
    exact turn_ok (hs j hj).1.1.2
  · intro j hj
    rw [← hl] at hj
    rw [row,getElem!_pos rs j hj]
    exact inside_ok (hs j hj).1.2 (by dsimp;omega)
  · intro j hj hj'
    rw [← hl] at hj
    have h₀ := (get_chain hc j hj).2
    simp only [ite_eq_right hj'.ne'] at h₀
    rw [row,row,getElem!_pos rs j hj,getElem!_pos rs (j-1) (show j - 1 < rs.length by omega)]
    exact ⟨same h₀.1,same h₀.2⟩

theorem physical_rows : Log.records.length = 76 ∧ Log.totalSteps Log.records = 15337 ∧
    ∀ a ∈ Log.records, Trace a.1 a.2 :=
  ⟨Log.all_checked.1,Log.all_checked.2.1,fun _ h => trace (Log.all_checked.2.2 _ h)⟩

end Rotor.Cert.Fast
