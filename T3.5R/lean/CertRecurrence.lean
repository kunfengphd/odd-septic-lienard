import CertJetBasic

namespace Rotor.Cert.Fast

def Agree (p q : Nat → B) (i : Nat) := ∀ j ≤ i, p j = q j
theorem cv_agree {i : Nat} {p q p' q' : Nat → B} (hp : Agree p p' i) (hq : Agree q q' i) :
    cv p q i = cv p' q' i := by
  have aux (k : Nat) (hk : k ≤ i+1) :
      sum (fun j => times (p j) (q (Nat.sub i j))) k =
      sum (fun j => times (p' j) (q' (Nat.sub i j))) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sum,sum,ih (by omega),hp k (by omega),hq (Nat.sub i k) (Nat.sub_le i k)]
  exact aux (i+1) le_rfl

theorem push_at (p : Nat → B) (i : Nat) (a : B) : push p i a i = a := by
  simp only [push,Nat.beq_eq,ite_true]
theorem push_lt {j i : Nat} (h : j < i) (p : Nat → B) (a : B) :
    push p i a j = p j := by
  simp only [push,Nat.beq_eq,ite_eq_right h.ne]

structure Law (m : Model) (t : Jet) (i : Nat) : Prop where
  z : t.z i = cv t.p t.p i
  g : t.g i = minus (cc m.a i) (times (t.z i) (enc (point (-7*S))))
  j : t.j i = minus (cc m.b i) (cv t.z t.g i)
  r : t.r i = times (enc (box 15 1000)) (minus (cc m.c i) (cv t.z t.j i))
  p : t.p (i+1) = divide (t.q i) i
  q : t.q (i+1) = divide (minus (minus (cc m.u i) (t.p i)) (cv t.r t.q i)) i

theorem current (m : Model) (t : Jet) (i : Nat) : Law m (advance m t i) i := by
  let b := advance m t i
  have P : Agree b.p t.p i := fun j hj => push_lt (Nat.lt_succ_of_le hj) _ _
  have Q : Agree b.q t.q i := fun j hj => push_lt (Nat.lt_succ_of_le hj) _ _
  change Law m b i
  constructor
  · rw [cv_agree P P]
    exact push_at _ _ _
  · exact push_at _ _ _
  · exact push_at _ _ _
  · exact push_at _ _ _
  · rw [Q _ le_rfl]
    exact push_at _ _ _
  · rw [P _ le_rfl,cv_agree (show Agree b.r b.r i from fun _ _ => rfl) Q]
    exact push_at _ _ _

theorem stay {m : Model} {t : Jet} {i n : Nat} (h : Law m t i) (hn : i < n) :
    Law m (advance m t n) i := by
  let b := advance m t n
  have P : Agree b.p t.p i :=
    fun j hj => push_lt (Nat.lt_succ_of_le (hj.trans hn.le)) _ _
  have Q : Agree b.q t.q i :=
    fun j hj => push_lt (Nat.lt_succ_of_le (hj.trans hn.le)) _ _
  have Z : Agree b.z t.z i := fun j hj => push_lt (lt_of_le_of_lt hj hn) _ _
  have G : Agree b.g t.g i := fun j hj => push_lt (lt_of_le_of_lt hj hn) _ _
  have J : Agree b.j t.j i := fun j hj => push_lt (lt_of_le_of_lt hj hn) _ _
  have R : Agree b.r t.r i := fun j hj => push_lt (lt_of_le_of_lt hj hn) _ _
  have Pi : b.p (i+1) = t.p (i+1) := push_lt (Nat.succ_lt_succ hn) _ _
  have Qi : b.q (i+1) = t.q (i+1) := push_lt (Nat.succ_lt_succ hn) _ _
  change Law m b i
  constructor
  · rw [Z _ le_rfl,cv_agree P P,h.z]
  · rw [G _ le_rfl,Z _ le_rfl,h.g]
  · rw [J _ le_rfl,cv_agree Z G,h.j]
  · rw [R _ le_rfl,cv_agree Z J,h.r]
  · rw [Pi,Q _ le_rfl,h.p]
  · rw [Qi,P _ le_rfl,cv_agree R Q,h.q]

theorem laws (m : Model) (x v : B) (n : Nat) :
    (jets m x v n).p 0 = x ∧ (jets m x v n).q 0 = v ∧ ∀ i < n, Law m (jets m x v n) i := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    rw [jets]
    refine ⟨?_,?_,?_⟩
    · simp only [advance,push,Nat.beq_eq,Nat.zero_ne_add_one,ite_false,ih.1]
    · simp only [advance,push,Nat.beq_eq,Nat.zero_ne_add_one,ite_false,ih.2.1]
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact stay (ih.2.2 i h) h
    · exact current _ _ _

theorem recurrence {x v : B} {a b : I} (hx : Encodes x a) (hv : Encodes v b)
    (m : Model) (n : Nat) :
    Taylor.Recurrence m a b n (jets m x v n).unpack := by
  let t := jets m x v n
  have hpq : t.OK := jets_ok hx.good hv.good m n
  obtain ⟨hp,hq,hz,hg,hj,hr⟩ := hpq
  have law : t.p 0 = x ∧ t.q 0 = v ∧ ∀ i < n, Law m t i := laws _ _ _ _
  have ec := enc_ok m.c (by cases m <;> decide +kernel)
  have eb := enc_ok m.b (by cases m <;> decide +kernel)
  have ea := enc_ok m.a (by cases m <;> decide +kernel)
  have eu := enc_ok m.u (by cases m <;> decide +kernel)
  have ee := enc_ok (box 15 1000) (by decide +kernel)
  have em := enc_ok (point (-7*S)) (by decide +kernel)
  change Taylor.Recurrence m a b n t.unpack
  constructor
  · exact (congrArg decode law.1).trans hx.eq
  · exact (congrArg decode law.2.1).trans hv.eq
  · intro i hi
    exact (congrArg decode (law.2.2 i hi).z).trans (cv_ok hp hp i).eq
  · intro i hi
    exact (congrArg decode (law.2.2 i hi).g).trans
      ((cc_ok ea i).minus ((Encodes.mk (hz i) rfl).times em)).eq
  · intro i hi
    exact (congrArg decode (law.2.2 i hi).j).trans ((cc_ok eb i).minus (cv_ok hz hg i)).eq
  · intro i hi
    exact (congrArg decode (law.2.2 i hi).r).trans
      (ee.times ((cc_ok ec i).minus (cv_ok hz hj i))).eq
  · intro i hi
    exact (congrArg decode (law.2.2 i hi).p).trans (divide_eq _ _)
  · intro i hi
    have h := ((cc_ok eu i).minus (Encodes.mk (hp i) rfl)).minus (cv_ok hr hq i)
    exact (congrArg decode (law.2.2 i hi).q).trans
      ((divide_eq _ _).trans (congrArg (fun d => div d ((i:Int)+1)) h.eq))

end Rotor.Cert.Fast
