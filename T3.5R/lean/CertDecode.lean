import CertSound

namespace Rotor.Cert.Fast

structure Encodes (u : B) (a : I) : Prop where
  good : Good u
  eq : decode u = a

variable {u v : B} {a b : I}

theorem Encodes.plus (hu : Encodes u a) (hv : Encodes v b) : Encodes (plus u v) (add a b) :=
  ⟨plus_good hu.good hv.good,by rw [plus_eq,hu.eq,hv.eq]⟩
theorem Encodes.minus (hu : Encodes u a) (hv : Encodes v b) : Encodes (minus u v) (sub a b) :=
  ⟨minus_good hu.good v,by rw [minus_eq u hv.good,hu.eq,hv.eq]⟩
theorem Encodes.times (hu : Encodes u a) (hv : Encodes v b) : Encodes (times u v) (mul a b) :=
  ⟨times_good hu.good hv.good,by rw [times_eq hu.good hv.good,hu.eq,hv.eq]⟩

theorem Encodes.strict (hu : Encodes u a) (hv : Encodes v b) (he : strict u v = true) :
    b.lo < a.lo ∧ a.hi < b.hi := by
  rw [← hu.eq,← hv.eq]
  simp only [Fast.strict,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,decode] at *
  omega

theorem Encodes.equal (hu : Encodes u a) (hv : Encodes v b) (he : equal u v = true) : a = b := by
  rw [← hu.eq,← hv.eq]
  simp only [Fast.equal,Bool.and_eq_true,Nat.beq_eq,Nat.add_eq,decode] at *
  congr 1 <;> omega

theorem enc_ok (a : I) (h : -2^223 ≤ a.lo ∧ a.lo ≤ 2^223 ∧ -2^223 ≤ a.hi ∧ a.hi ≤ 2^223) :
    Encodes (enc a) a := by
  have hd : Nat.mul den bias = 2^223 := by decide +kernel
  cases a
  dsimp only at h
  constructor
  · simp only [Good,enc,val,hd]
    omega
  · simp only [decode,enc,val,hd]
    congr 1 <;> omega

theorem field_ok (m : Model) (hu : Encodes u a) (hv : Encodes v b) :
    Encodes (field m u v) (acc m a b) := by
  have hx := hu.times hu
  have hm := enc_ok (point (-7*S)) (by decide +kernel)
  have hc := enc_ok m.c (by cases m <;> decide +kernel)
  have hb := enc_ok m.b (by cases m <;> decide +kernel)
  have ha := enc_ok m.a (by cases m <;> decide +kernel)
  have he := enc_ok (box 15 1000) (by decide +kernel)
  have hd := enc_ok m.u (by cases m <;> decide +kernel)
  exact (hd.minus hu).minus ((he.times (hc.minus (hx.times
    (hb.minus (hx.times (ha.minus (hx.times hm))))))).times hv)

theorem pair_ok (r i : Nat) : Encodes (interval r i) (pair r i) :=
  ⟨raw_good _ _,raw_eq _ _⟩

structure Guard (m : Model) (r : Record) : Prop where
  sx : r.X.lo < r.x.lo ∧ r.x.hi < r.X.hi
  sv : r.V.lo < r.v.lo ∧ r.v.hi < r.V.hi
  gx : r.X.lo < (add r.x (mul time r.V)).lo ∧ (add r.x (mul time r.V)).hi < r.X.hi
  gv : r.V.lo < (add r.v (mul time (acc m r.X r.V))).lo ∧
    (add r.v (mul time (acc m r.X r.V))).hi < r.V.hi
  eq : acc m r.xt r.vt = r.accn

theorem guard_ok {r : Nat} {m : Model} (h : guards m r = true) : Guard m (read r) := by
  simp only [guards,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨sx,sv⟩,gx⟩,gv⟩,he⟩ := h
  have ht := enc_ok time (by decide +kernel)
  exact ⟨(pair_ok r 0).strict (pair_ok r 2) sx,(pair_ok r 1).strict (pair_ok r 3) sv,
    ((pair_ok r 0).plus (ht.times (pair_ok r 3))).strict (pair_ok r 2) gx,
    ((pair_ok r 1).plus (ht.times (field_ok m (pair_ok r 2) (pair_ok r 3)))).strict
      (pair_ok r 3) gv,
    (field_ok m (pair_ok r 8) (pair_ok r 9)).equal (pair_ok r 10) he⟩

theorem neg_ok {r i : Nat} (h : neg (interval r i) = true) : (pair r i).hi < 0 := by
  rw [← raw_eq]
  have he : Nat.mul den bias = z := by decide +kernel
  simp only [neg,Nat.ble_eq,decode,interval,val,he] at *
  omega
theorem pos_ok {r i : Nat} (h : pos (interval r i) = true) : 0 < (pair r i).lo := by
  rw [← raw_eq]
  have he : Nat.mul den bias = z := by decide +kernel
  simp only [pos,Nat.ble_eq,decode,interval,val,he] at *
  omega

theorem inside_ok {r i : Nat} (h : inside (interval r i) (enc a) = true)
    (ha : 0 ≤ a.hi + 2^223) :
    a.lo ≤ (pair r i).lo ∧ (pair r i).hi ≤ a.hi := by
  rw [← raw_eq]
  have he : Nat.mul den bias = 2^223 := by decide +kernel
  simp only [inside,Nat.ble_eq,decode,interval,val,he,enc,Bool.and_eq_true] at *
  omega

theorem same {r i n j : Nat} (h : eq (interval r i) (interval n j) = true) :
    pair r i = pair n j := by
  rw [← raw_eq,← raw_eq]
  simp only [eq,Nat.beq_eq,decode,interval,val,Bool.and_eq_true] at *
  rw [h.1,h.2]

end Rotor.Cert.Fast
