import CertRecurrence
import TaylorRefineSpec

namespace Rotor.Cert.Fast

def polynomial (m : Model) (n : Nat) : Jet := jets m (interval n 0) (interval n 1) 14
def remainder (m : Model) (n : Nat) : Jet := jets m (interval n 2) (interval n 3) 15

theorem certify_ok {m : Model} {n : Nat} (h : certify m n = true) :
    Taylor.AtStep m (read n) (polynomial m n).unpack (remainder m n).unpack := by
  simp only [certify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hr,hs⟩,hx⟩,hv⟩,hx'⟩,hv'⟩ := h
  have ht := jets_ok (raw_good n 0) (raw_good n 1) m 14
  have hT := jets_ok (raw_good n 2) (raw_good n 3) m 15
  have hi := enc_ok (point H) (by decide +kernel)
  have hu := enc_ok time (by decide +kernel)
  exact ⟨recurrence (pair_ok n 0) (pair_ok n 1) m 14,
    recurrence (pair_ok n 2) (pair_ok n 3) m 15,
    (Encodes.mk (hT.1 15) rfl).equal (pair_ok n 4) hr,
    (Encodes.mk (hT.2.1 15) rfl).equal (pair_ok n 5) hs,
    (horner_ok ht.1 hi 14 (pair_ok n 4)).equal (pair_ok n 6) hx,
    (horner_ok ht.2.1 hi 14 (pair_ok n 5)).equal (pair_ok n 7) hv,
    (horner_ok ht.1 hu 14 (pair_ok n 4)).equal (pair_ok n 8) hx',
    (horner_ok ht.2.1 hu 14 (pair_ok n 5)).equal (pair_ok n 9) hv'⟩

theorem steps_ok {s : Summary} {rs : List Nat} (hc : check s rs = true)
    (h : rs.all (certify s.m) = true) : Taylor.Steps s rs := by
  intro i hi
  have he : i < rs.length := (trace hc).count.symm ▸ hi
  rw [row,getElem!_pos rs i he]
  exact (certify_ok (List.all_eq_true.mp h _ (List.getElem_mem he))).toStep

theorem Encodes.ltzero {a : B} {b : I} (he : Encodes a b) (h : ltzero a = true) :
    b.hi < 0 := by
  rw [← he.eq]
  simp only [Fast.ltzero,Nat.ble_eq,decode] at *
  omega
theorem Encodes.gtzero {a : B} {b : I} (he : Encodes a b) (h : gtzero a = true) :
    0 < b.lo := by
  rw [← he.eq]
  simp only [Fast.gtzero,Nat.ble_eq,decode] at *
  omega
theorem valid_ok {a : I} (h : valid a = true) :
    Encodes (enc a) a ∧ Encodes (enc (point a.lo)) (point a.lo) ∧
      Encodes (enc (point a.hi)) (point a.hi) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨enc_ok a (by omega),enc_ok _ (by unfold point;dsimp;omega),
    enc_ok _ (by unfold point;dsimp;omega)⟩

theorem refined_ok {s : Summary} {rs : List Nat} (h : refined s rs = true) :
    Taylor.Refines s rs := by
  simp only [refined,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,ha⟩,hb⟩ := h
  let a := rs[s.axle]!
  let b := rs[s.last]!
  have ht := jets_ok (raw_good a 0) (raw_good a 1) s.m 14
  have hy := jets_ok (raw_good b 0) (raw_good b 1) s.m 14
  simp only [axisRefine,Bool.and_eq_true] at ha
  simp only [stopRefine,Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨ha,ua⟩,al⟩,ar⟩,ax⟩ := ha
  obtain ⟨⟨⟨⟨hb,ub⟩,bl⟩,br⟩,bx⟩ := hb
  obtain ⟨wa,la,ra⟩ := valid_ok ha
  obtain ⟨wb,lb,rb⟩ := valid_ok hb
  exact ⟨_,_,_,_,certify_ok h₁,certify_ok h₂,
    (horner_ok ht.1 la 14 (pair_ok a 4)).gtzero al,
    (horner_ok ht.1 ra 14 (pair_ok a 4)).ltzero ar,
    (horner_ok ht.2.1 wa 14 (pair_ok a 5)).equal (valid_ok ua).1 ax,
    (horner_ok hy.2.1 lb 14 (pair_ok b 5)).ltzero bl,
    (horner_ok hy.2.1 rb 14 (pair_ok b 5)).gtzero br,
    (horner_ok hy.1 wb 14 (pair_ok b 4)).equal (valid_ok ub).1 bx⟩

end Rotor.Cert.Fast
