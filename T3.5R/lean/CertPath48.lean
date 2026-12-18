import TaylorStaticEq
import CertBlock06

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallA_32_000 :
    ((r_smallA_32.drop 0).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_004 :
    ((r_smallA_32.drop 4).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_008 :
    ((r_smallA_32.drop 8).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_012 :
    ((r_smallA_32.drop 12).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_016 :
    ((r_smallA_32.drop 16).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_020 :
    ((r_smallA_32.drop 20).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_024 :
    ((r_smallA_32.drop 24).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_028 :
    ((r_smallA_32.drop 28).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_032 :
    ((r_smallA_32.drop 32).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_036 :
    ((r_smallA_32.drop 36).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_040 :
    ((r_smallA_32.drop 40).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_044 :
    ((r_smallA_32.drop 44).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_048 :
    ((r_smallA_32.drop 48).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_052 :
    ((r_smallA_32.drop 52).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_056 :
    ((r_smallA_32.drop 56).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_060 :
    ((r_smallA_32.drop 60).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_064 :
    ((r_smallA_32.drop 64).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_068 :
    ((r_smallA_32.drop 68).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_072 :
    ((r_smallA_32.drop 72).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_076 :
    ((r_smallA_32.drop 76).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_080 :
    ((r_smallA_32.drop 80).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_084 :
    ((r_smallA_32.drop 84).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_088 :
    ((r_smallA_32.drop 88).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_092 :
    ((r_smallA_32.drop 92).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_096 :
    ((r_smallA_32.drop 96).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_100 :
    ((r_smallA_32.drop 100).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_104 :
    ((r_smallA_32.drop 104).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_108 :
    ((r_smallA_32.drop 108).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_112 :
    ((r_smallA_32.drop 112).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_116 :
    ((r_smallA_32.drop 116).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_120 :
    ((r_smallA_32.drop 120).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_124 :
    ((r_smallA_32.drop 124).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_128 :
    ((r_smallA_32.drop 128).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_132 :
    ((r_smallA_32.drop 132).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_136 :
    ((r_smallA_32.drop 136).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_140 :
    ((r_smallA_32.drop 140).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_144 :
    ((r_smallA_32.drop 144).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_148 :
    ((r_smallA_32.drop 148).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_152 :
    ((r_smallA_32.drop 152).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_156 :
    ((r_smallA_32.drop 156).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_160 :
    ((r_smallA_32.drop 160).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_164 :
    ((r_smallA_32.drop 164).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_168 :
    ((r_smallA_32.drop 168).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_172 :
    ((r_smallA_32.drop 172).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_176 :
    ((r_smallA_32.drop 176).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_180 :
    ((r_smallA_32.drop 180).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_184 :
    ((r_smallA_32.drop 184).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_188 :
    ((r_smallA_32.drop 188).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_192 :
    ((r_smallA_32.drop 192).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_196 :
    ((r_smallA_32.drop 196).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel
theorem part_smallA_32_200 :
    ((r_smallA_32.drop 200).take 4).all (Taylor.Static.certify s_smallA_32.m) = true := by
  decide +kernel

theorem path_smallA_32 : r_smallA_32.all (Fast.certify s_smallA_32.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_32.drop 0).all (Taylor.Static.certify s_smallA_32.m) = true
  refine join part_smallA_32_000 ?_
  refine join part_smallA_32_004 ?_
  refine join part_smallA_32_008 ?_
  refine join part_smallA_32_012 ?_
  refine join part_smallA_32_016 ?_
  refine join part_smallA_32_020 ?_
  refine join part_smallA_32_024 ?_
  refine join part_smallA_32_028 ?_
  refine join part_smallA_32_032 ?_
  refine join part_smallA_32_036 ?_
  refine join part_smallA_32_040 ?_
  refine join part_smallA_32_044 ?_
  refine join part_smallA_32_048 ?_
  refine join part_smallA_32_052 ?_
  refine join part_smallA_32_056 ?_
  refine join part_smallA_32_060 ?_
  refine join part_smallA_32_064 ?_
  refine join part_smallA_32_068 ?_
  refine join part_smallA_32_072 ?_
  refine join part_smallA_32_076 ?_
  refine join part_smallA_32_080 ?_
  refine join part_smallA_32_084 ?_
  refine join part_smallA_32_088 ?_
  refine join part_smallA_32_092 ?_
  refine join part_smallA_32_096 ?_
  refine join part_smallA_32_100 ?_
  refine join part_smallA_32_104 ?_
  refine join part_smallA_32_108 ?_
  refine join part_smallA_32_112 ?_
  refine join part_smallA_32_116 ?_
  refine join part_smallA_32_120 ?_
  refine join part_smallA_32_124 ?_
  refine join part_smallA_32_128 ?_
  refine join part_smallA_32_132 ?_
  refine join part_smallA_32_136 ?_
  refine join part_smallA_32_140 ?_
  refine join part_smallA_32_144 ?_
  refine join part_smallA_32_148 ?_
  refine join part_smallA_32_152 ?_
  refine join part_smallA_32_156 ?_
  refine join part_smallA_32_160 ?_
  refine join part_smallA_32_164 ?_
  refine join part_smallA_32_168 ?_
  refine join part_smallA_32_172 ?_
  refine join part_smallA_32_176 ?_
  refine join part_smallA_32_180 ?_
  refine join part_smallA_32_184 ?_
  refine join part_smallA_32_188 ?_
  refine join part_smallA_32_192 ?_
  refine join part_smallA_32_196 ?_
  refine join part_smallA_32_200 ?_
  decide +kernel

end Rotor.Cert.Log
