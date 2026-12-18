import TaylorStaticEq
import CertBlock08

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallB_09_000 :
    ((r_smallB_09.drop 0).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_004 :
    ((r_smallB_09.drop 4).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_008 :
    ((r_smallB_09.drop 8).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_012 :
    ((r_smallB_09.drop 12).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_016 :
    ((r_smallB_09.drop 16).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_020 :
    ((r_smallB_09.drop 20).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_024 :
    ((r_smallB_09.drop 24).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_028 :
    ((r_smallB_09.drop 28).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_032 :
    ((r_smallB_09.drop 32).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_036 :
    ((r_smallB_09.drop 36).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_040 :
    ((r_smallB_09.drop 40).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_044 :
    ((r_smallB_09.drop 44).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_048 :
    ((r_smallB_09.drop 48).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_052 :
    ((r_smallB_09.drop 52).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_056 :
    ((r_smallB_09.drop 56).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_060 :
    ((r_smallB_09.drop 60).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_064 :
    ((r_smallB_09.drop 64).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_068 :
    ((r_smallB_09.drop 68).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_072 :
    ((r_smallB_09.drop 72).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_076 :
    ((r_smallB_09.drop 76).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_080 :
    ((r_smallB_09.drop 80).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_084 :
    ((r_smallB_09.drop 84).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_088 :
    ((r_smallB_09.drop 88).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_092 :
    ((r_smallB_09.drop 92).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_096 :
    ((r_smallB_09.drop 96).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_100 :
    ((r_smallB_09.drop 100).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_104 :
    ((r_smallB_09.drop 104).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_108 :
    ((r_smallB_09.drop 108).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_112 :
    ((r_smallB_09.drop 112).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_116 :
    ((r_smallB_09.drop 116).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_120 :
    ((r_smallB_09.drop 120).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_124 :
    ((r_smallB_09.drop 124).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_128 :
    ((r_smallB_09.drop 128).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_132 :
    ((r_smallB_09.drop 132).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_136 :
    ((r_smallB_09.drop 136).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_140 :
    ((r_smallB_09.drop 140).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_144 :
    ((r_smallB_09.drop 144).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_148 :
    ((r_smallB_09.drop 148).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_152 :
    ((r_smallB_09.drop 152).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_156 :
    ((r_smallB_09.drop 156).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_160 :
    ((r_smallB_09.drop 160).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_164 :
    ((r_smallB_09.drop 164).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_168 :
    ((r_smallB_09.drop 168).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_172 :
    ((r_smallB_09.drop 172).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_176 :
    ((r_smallB_09.drop 176).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_180 :
    ((r_smallB_09.drop 180).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_184 :
    ((r_smallB_09.drop 184).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_188 :
    ((r_smallB_09.drop 188).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_192 :
    ((r_smallB_09.drop 192).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_196 :
    ((r_smallB_09.drop 196).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel
theorem part_smallB_09_200 :
    ((r_smallB_09.drop 200).take 4).all (Taylor.Static.certify s_smallB_09.m) = true := by
  decide +kernel

theorem path_smallB_09 : r_smallB_09.all (Fast.certify s_smallB_09.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallB_09.drop 0).all (Taylor.Static.certify s_smallB_09.m) = true
  refine join part_smallB_09_000 ?_
  refine join part_smallB_09_004 ?_
  refine join part_smallB_09_008 ?_
  refine join part_smallB_09_012 ?_
  refine join part_smallB_09_016 ?_
  refine join part_smallB_09_020 ?_
  refine join part_smallB_09_024 ?_
  refine join part_smallB_09_028 ?_
  refine join part_smallB_09_032 ?_
  refine join part_smallB_09_036 ?_
  refine join part_smallB_09_040 ?_
  refine join part_smallB_09_044 ?_
  refine join part_smallB_09_048 ?_
  refine join part_smallB_09_052 ?_
  refine join part_smallB_09_056 ?_
  refine join part_smallB_09_060 ?_
  refine join part_smallB_09_064 ?_
  refine join part_smallB_09_068 ?_
  refine join part_smallB_09_072 ?_
  refine join part_smallB_09_076 ?_
  refine join part_smallB_09_080 ?_
  refine join part_smallB_09_084 ?_
  refine join part_smallB_09_088 ?_
  refine join part_smallB_09_092 ?_
  refine join part_smallB_09_096 ?_
  refine join part_smallB_09_100 ?_
  refine join part_smallB_09_104 ?_
  refine join part_smallB_09_108 ?_
  refine join part_smallB_09_112 ?_
  refine join part_smallB_09_116 ?_
  refine join part_smallB_09_120 ?_
  refine join part_smallB_09_124 ?_
  refine join part_smallB_09_128 ?_
  refine join part_smallB_09_132 ?_
  refine join part_smallB_09_136 ?_
  refine join part_smallB_09_140 ?_
  refine join part_smallB_09_144 ?_
  refine join part_smallB_09_148 ?_
  refine join part_smallB_09_152 ?_
  refine join part_smallB_09_156 ?_
  refine join part_smallB_09_160 ?_
  refine join part_smallB_09_164 ?_
  refine join part_smallB_09_168 ?_
  refine join part_smallB_09_172 ?_
  refine join part_smallB_09_176 ?_
  refine join part_smallB_09_180 ?_
  refine join part_smallB_09_184 ?_
  refine join part_smallB_09_188 ?_
  refine join part_smallB_09_192 ?_
  refine join part_smallB_09_196 ?_
  refine join part_smallB_09_200 ?_
  decide +kernel

end Rotor.Cert.Log
