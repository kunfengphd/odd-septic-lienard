import TaylorStaticEq
import CertBlock01

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_lowerA_07_000 :
    ((r_lowerA_07.drop 0).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_004 :
    ((r_lowerA_07.drop 4).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_008 :
    ((r_lowerA_07.drop 8).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_012 :
    ((r_lowerA_07.drop 12).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_016 :
    ((r_lowerA_07.drop 16).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_020 :
    ((r_lowerA_07.drop 20).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_024 :
    ((r_lowerA_07.drop 24).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_028 :
    ((r_lowerA_07.drop 28).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_032 :
    ((r_lowerA_07.drop 32).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_036 :
    ((r_lowerA_07.drop 36).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_040 :
    ((r_lowerA_07.drop 40).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_044 :
    ((r_lowerA_07.drop 44).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_048 :
    ((r_lowerA_07.drop 48).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_052 :
    ((r_lowerA_07.drop 52).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_056 :
    ((r_lowerA_07.drop 56).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_060 :
    ((r_lowerA_07.drop 60).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_064 :
    ((r_lowerA_07.drop 64).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_068 :
    ((r_lowerA_07.drop 68).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_072 :
    ((r_lowerA_07.drop 72).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_076 :
    ((r_lowerA_07.drop 76).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_080 :
    ((r_lowerA_07.drop 80).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_084 :
    ((r_lowerA_07.drop 84).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_088 :
    ((r_lowerA_07.drop 88).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_092 :
    ((r_lowerA_07.drop 92).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_096 :
    ((r_lowerA_07.drop 96).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_100 :
    ((r_lowerA_07.drop 100).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_104 :
    ((r_lowerA_07.drop 104).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_108 :
    ((r_lowerA_07.drop 108).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_112 :
    ((r_lowerA_07.drop 112).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_116 :
    ((r_lowerA_07.drop 116).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_120 :
    ((r_lowerA_07.drop 120).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_124 :
    ((r_lowerA_07.drop 124).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_128 :
    ((r_lowerA_07.drop 128).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_132 :
    ((r_lowerA_07.drop 132).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_136 :
    ((r_lowerA_07.drop 136).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_140 :
    ((r_lowerA_07.drop 140).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_144 :
    ((r_lowerA_07.drop 144).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_148 :
    ((r_lowerA_07.drop 148).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_152 :
    ((r_lowerA_07.drop 152).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_156 :
    ((r_lowerA_07.drop 156).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_160 :
    ((r_lowerA_07.drop 160).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_164 :
    ((r_lowerA_07.drop 164).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_168 :
    ((r_lowerA_07.drop 168).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_172 :
    ((r_lowerA_07.drop 172).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_176 :
    ((r_lowerA_07.drop 176).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_180 :
    ((r_lowerA_07.drop 180).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_184 :
    ((r_lowerA_07.drop 184).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_188 :
    ((r_lowerA_07.drop 188).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_192 :
    ((r_lowerA_07.drop 192).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_196 :
    ((r_lowerA_07.drop 196).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel
theorem part_lowerA_07_200 :
    ((r_lowerA_07.drop 200).take 4).all (Taylor.Static.certify s_lowerA_07.m) = true := by
  decide +kernel

theorem path_lowerA_07 : r_lowerA_07.all (Fast.certify s_lowerA_07.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_lowerA_07.drop 0).all (Taylor.Static.certify s_lowerA_07.m) = true
  refine join part_lowerA_07_000 ?_
  refine join part_lowerA_07_004 ?_
  refine join part_lowerA_07_008 ?_
  refine join part_lowerA_07_012 ?_
  refine join part_lowerA_07_016 ?_
  refine join part_lowerA_07_020 ?_
  refine join part_lowerA_07_024 ?_
  refine join part_lowerA_07_028 ?_
  refine join part_lowerA_07_032 ?_
  refine join part_lowerA_07_036 ?_
  refine join part_lowerA_07_040 ?_
  refine join part_lowerA_07_044 ?_
  refine join part_lowerA_07_048 ?_
  refine join part_lowerA_07_052 ?_
  refine join part_lowerA_07_056 ?_
  refine join part_lowerA_07_060 ?_
  refine join part_lowerA_07_064 ?_
  refine join part_lowerA_07_068 ?_
  refine join part_lowerA_07_072 ?_
  refine join part_lowerA_07_076 ?_
  refine join part_lowerA_07_080 ?_
  refine join part_lowerA_07_084 ?_
  refine join part_lowerA_07_088 ?_
  refine join part_lowerA_07_092 ?_
  refine join part_lowerA_07_096 ?_
  refine join part_lowerA_07_100 ?_
  refine join part_lowerA_07_104 ?_
  refine join part_lowerA_07_108 ?_
  refine join part_lowerA_07_112 ?_
  refine join part_lowerA_07_116 ?_
  refine join part_lowerA_07_120 ?_
  refine join part_lowerA_07_124 ?_
  refine join part_lowerA_07_128 ?_
  refine join part_lowerA_07_132 ?_
  refine join part_lowerA_07_136 ?_
  refine join part_lowerA_07_140 ?_
  refine join part_lowerA_07_144 ?_
  refine join part_lowerA_07_148 ?_
  refine join part_lowerA_07_152 ?_
  refine join part_lowerA_07_156 ?_
  refine join part_lowerA_07_160 ?_
  refine join part_lowerA_07_164 ?_
  refine join part_lowerA_07_168 ?_
  refine join part_lowerA_07_172 ?_
  refine join part_lowerA_07_176 ?_
  refine join part_lowerA_07_180 ?_
  refine join part_lowerA_07_184 ?_
  refine join part_lowerA_07_188 ?_
  refine join part_lowerA_07_192 ?_
  refine join part_lowerA_07_196 ?_
  refine join part_lowerA_07_200 ?_
  decide +kernel

end Rotor.Cert.Log
