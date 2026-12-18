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

theorem part_lowerA_02_000 :
    ((r_lowerA_02.drop 0).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_004 :
    ((r_lowerA_02.drop 4).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_008 :
    ((r_lowerA_02.drop 8).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_012 :
    ((r_lowerA_02.drop 12).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_016 :
    ((r_lowerA_02.drop 16).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_020 :
    ((r_lowerA_02.drop 20).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_024 :
    ((r_lowerA_02.drop 24).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_028 :
    ((r_lowerA_02.drop 28).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_032 :
    ((r_lowerA_02.drop 32).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_036 :
    ((r_lowerA_02.drop 36).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_040 :
    ((r_lowerA_02.drop 40).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_044 :
    ((r_lowerA_02.drop 44).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_048 :
    ((r_lowerA_02.drop 48).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_052 :
    ((r_lowerA_02.drop 52).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_056 :
    ((r_lowerA_02.drop 56).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_060 :
    ((r_lowerA_02.drop 60).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_064 :
    ((r_lowerA_02.drop 64).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_068 :
    ((r_lowerA_02.drop 68).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_072 :
    ((r_lowerA_02.drop 72).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_076 :
    ((r_lowerA_02.drop 76).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_080 :
    ((r_lowerA_02.drop 80).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_084 :
    ((r_lowerA_02.drop 84).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_088 :
    ((r_lowerA_02.drop 88).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_092 :
    ((r_lowerA_02.drop 92).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_096 :
    ((r_lowerA_02.drop 96).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_100 :
    ((r_lowerA_02.drop 100).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_104 :
    ((r_lowerA_02.drop 104).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_108 :
    ((r_lowerA_02.drop 108).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_112 :
    ((r_lowerA_02.drop 112).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_116 :
    ((r_lowerA_02.drop 116).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_120 :
    ((r_lowerA_02.drop 120).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_124 :
    ((r_lowerA_02.drop 124).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_128 :
    ((r_lowerA_02.drop 128).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_132 :
    ((r_lowerA_02.drop 132).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_136 :
    ((r_lowerA_02.drop 136).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_140 :
    ((r_lowerA_02.drop 140).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_144 :
    ((r_lowerA_02.drop 144).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_148 :
    ((r_lowerA_02.drop 148).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_152 :
    ((r_lowerA_02.drop 152).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_156 :
    ((r_lowerA_02.drop 156).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_160 :
    ((r_lowerA_02.drop 160).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_164 :
    ((r_lowerA_02.drop 164).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_168 :
    ((r_lowerA_02.drop 168).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_172 :
    ((r_lowerA_02.drop 172).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_176 :
    ((r_lowerA_02.drop 176).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_180 :
    ((r_lowerA_02.drop 180).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_184 :
    ((r_lowerA_02.drop 184).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_188 :
    ((r_lowerA_02.drop 188).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_192 :
    ((r_lowerA_02.drop 192).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_196 :
    ((r_lowerA_02.drop 196).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel
theorem part_lowerA_02_200 :
    ((r_lowerA_02.drop 200).take 4).all (Taylor.Static.certify s_lowerA_02.m) = true := by
  decide +kernel

theorem path_lowerA_02 : r_lowerA_02.all (Fast.certify s_lowerA_02.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_lowerA_02.drop 0).all (Taylor.Static.certify s_lowerA_02.m) = true
  refine join part_lowerA_02_000 ?_
  refine join part_lowerA_02_004 ?_
  refine join part_lowerA_02_008 ?_
  refine join part_lowerA_02_012 ?_
  refine join part_lowerA_02_016 ?_
  refine join part_lowerA_02_020 ?_
  refine join part_lowerA_02_024 ?_
  refine join part_lowerA_02_028 ?_
  refine join part_lowerA_02_032 ?_
  refine join part_lowerA_02_036 ?_
  refine join part_lowerA_02_040 ?_
  refine join part_lowerA_02_044 ?_
  refine join part_lowerA_02_048 ?_
  refine join part_lowerA_02_052 ?_
  refine join part_lowerA_02_056 ?_
  refine join part_lowerA_02_060 ?_
  refine join part_lowerA_02_064 ?_
  refine join part_lowerA_02_068 ?_
  refine join part_lowerA_02_072 ?_
  refine join part_lowerA_02_076 ?_
  refine join part_lowerA_02_080 ?_
  refine join part_lowerA_02_084 ?_
  refine join part_lowerA_02_088 ?_
  refine join part_lowerA_02_092 ?_
  refine join part_lowerA_02_096 ?_
  refine join part_lowerA_02_100 ?_
  refine join part_lowerA_02_104 ?_
  refine join part_lowerA_02_108 ?_
  refine join part_lowerA_02_112 ?_
  refine join part_lowerA_02_116 ?_
  refine join part_lowerA_02_120 ?_
  refine join part_lowerA_02_124 ?_
  refine join part_lowerA_02_128 ?_
  refine join part_lowerA_02_132 ?_
  refine join part_lowerA_02_136 ?_
  refine join part_lowerA_02_140 ?_
  refine join part_lowerA_02_144 ?_
  refine join part_lowerA_02_148 ?_
  refine join part_lowerA_02_152 ?_
  refine join part_lowerA_02_156 ?_
  refine join part_lowerA_02_160 ?_
  refine join part_lowerA_02_164 ?_
  refine join part_lowerA_02_168 ?_
  refine join part_lowerA_02_172 ?_
  refine join part_lowerA_02_176 ?_
  refine join part_lowerA_02_180 ?_
  refine join part_lowerA_02_184 ?_
  refine join part_lowerA_02_188 ?_
  refine join part_lowerA_02_192 ?_
  refine join part_lowerA_02_196 ?_
  refine join part_lowerA_02_200 ?_
  decide +kernel

end Rotor.Cert.Log
