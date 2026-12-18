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

theorem part_lowerA_03_000 :
    ((r_lowerA_03.drop 0).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_004 :
    ((r_lowerA_03.drop 4).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_008 :
    ((r_lowerA_03.drop 8).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_012 :
    ((r_lowerA_03.drop 12).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_016 :
    ((r_lowerA_03.drop 16).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_020 :
    ((r_lowerA_03.drop 20).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_024 :
    ((r_lowerA_03.drop 24).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_028 :
    ((r_lowerA_03.drop 28).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_032 :
    ((r_lowerA_03.drop 32).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_036 :
    ((r_lowerA_03.drop 36).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_040 :
    ((r_lowerA_03.drop 40).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_044 :
    ((r_lowerA_03.drop 44).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_048 :
    ((r_lowerA_03.drop 48).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_052 :
    ((r_lowerA_03.drop 52).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_056 :
    ((r_lowerA_03.drop 56).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_060 :
    ((r_lowerA_03.drop 60).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_064 :
    ((r_lowerA_03.drop 64).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_068 :
    ((r_lowerA_03.drop 68).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_072 :
    ((r_lowerA_03.drop 72).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_076 :
    ((r_lowerA_03.drop 76).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_080 :
    ((r_lowerA_03.drop 80).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_084 :
    ((r_lowerA_03.drop 84).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_088 :
    ((r_lowerA_03.drop 88).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_092 :
    ((r_lowerA_03.drop 92).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_096 :
    ((r_lowerA_03.drop 96).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_100 :
    ((r_lowerA_03.drop 100).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_104 :
    ((r_lowerA_03.drop 104).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_108 :
    ((r_lowerA_03.drop 108).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_112 :
    ((r_lowerA_03.drop 112).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_116 :
    ((r_lowerA_03.drop 116).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_120 :
    ((r_lowerA_03.drop 120).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_124 :
    ((r_lowerA_03.drop 124).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_128 :
    ((r_lowerA_03.drop 128).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_132 :
    ((r_lowerA_03.drop 132).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_136 :
    ((r_lowerA_03.drop 136).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_140 :
    ((r_lowerA_03.drop 140).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_144 :
    ((r_lowerA_03.drop 144).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_148 :
    ((r_lowerA_03.drop 148).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_152 :
    ((r_lowerA_03.drop 152).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_156 :
    ((r_lowerA_03.drop 156).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_160 :
    ((r_lowerA_03.drop 160).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_164 :
    ((r_lowerA_03.drop 164).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_168 :
    ((r_lowerA_03.drop 168).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_172 :
    ((r_lowerA_03.drop 172).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_176 :
    ((r_lowerA_03.drop 176).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_180 :
    ((r_lowerA_03.drop 180).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_184 :
    ((r_lowerA_03.drop 184).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_188 :
    ((r_lowerA_03.drop 188).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_192 :
    ((r_lowerA_03.drop 192).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_196 :
    ((r_lowerA_03.drop 196).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel
theorem part_lowerA_03_200 :
    ((r_lowerA_03.drop 200).take 4).all (Taylor.Static.certify s_lowerA_03.m) = true := by
  decide +kernel

theorem path_lowerA_03 : r_lowerA_03.all (Fast.certify s_lowerA_03.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_lowerA_03.drop 0).all (Taylor.Static.certify s_lowerA_03.m) = true
  refine join part_lowerA_03_000 ?_
  refine join part_lowerA_03_004 ?_
  refine join part_lowerA_03_008 ?_
  refine join part_lowerA_03_012 ?_
  refine join part_lowerA_03_016 ?_
  refine join part_lowerA_03_020 ?_
  refine join part_lowerA_03_024 ?_
  refine join part_lowerA_03_028 ?_
  refine join part_lowerA_03_032 ?_
  refine join part_lowerA_03_036 ?_
  refine join part_lowerA_03_040 ?_
  refine join part_lowerA_03_044 ?_
  refine join part_lowerA_03_048 ?_
  refine join part_lowerA_03_052 ?_
  refine join part_lowerA_03_056 ?_
  refine join part_lowerA_03_060 ?_
  refine join part_lowerA_03_064 ?_
  refine join part_lowerA_03_068 ?_
  refine join part_lowerA_03_072 ?_
  refine join part_lowerA_03_076 ?_
  refine join part_lowerA_03_080 ?_
  refine join part_lowerA_03_084 ?_
  refine join part_lowerA_03_088 ?_
  refine join part_lowerA_03_092 ?_
  refine join part_lowerA_03_096 ?_
  refine join part_lowerA_03_100 ?_
  refine join part_lowerA_03_104 ?_
  refine join part_lowerA_03_108 ?_
  refine join part_lowerA_03_112 ?_
  refine join part_lowerA_03_116 ?_
  refine join part_lowerA_03_120 ?_
  refine join part_lowerA_03_124 ?_
  refine join part_lowerA_03_128 ?_
  refine join part_lowerA_03_132 ?_
  refine join part_lowerA_03_136 ?_
  refine join part_lowerA_03_140 ?_
  refine join part_lowerA_03_144 ?_
  refine join part_lowerA_03_148 ?_
  refine join part_lowerA_03_152 ?_
  refine join part_lowerA_03_156 ?_
  refine join part_lowerA_03_160 ?_
  refine join part_lowerA_03_164 ?_
  refine join part_lowerA_03_168 ?_
  refine join part_lowerA_03_172 ?_
  refine join part_lowerA_03_176 ?_
  refine join part_lowerA_03_180 ?_
  refine join part_lowerA_03_184 ?_
  refine join part_lowerA_03_188 ?_
  refine join part_lowerA_03_192 ?_
  refine join part_lowerA_03_196 ?_
  refine join part_lowerA_03_200 ?_
  decide +kernel

end Rotor.Cert.Log
