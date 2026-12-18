import TaylorStaticEq
import CertBlock10

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallB_24_000 :
    ((r_smallB_24.drop 0).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_004 :
    ((r_smallB_24.drop 4).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_008 :
    ((r_smallB_24.drop 8).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_012 :
    ((r_smallB_24.drop 12).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_016 :
    ((r_smallB_24.drop 16).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_020 :
    ((r_smallB_24.drop 20).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_024 :
    ((r_smallB_24.drop 24).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_028 :
    ((r_smallB_24.drop 28).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_032 :
    ((r_smallB_24.drop 32).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_036 :
    ((r_smallB_24.drop 36).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_040 :
    ((r_smallB_24.drop 40).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_044 :
    ((r_smallB_24.drop 44).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_048 :
    ((r_smallB_24.drop 48).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_052 :
    ((r_smallB_24.drop 52).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_056 :
    ((r_smallB_24.drop 56).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_060 :
    ((r_smallB_24.drop 60).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_064 :
    ((r_smallB_24.drop 64).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_068 :
    ((r_smallB_24.drop 68).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_072 :
    ((r_smallB_24.drop 72).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_076 :
    ((r_smallB_24.drop 76).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_080 :
    ((r_smallB_24.drop 80).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_084 :
    ((r_smallB_24.drop 84).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_088 :
    ((r_smallB_24.drop 88).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_092 :
    ((r_smallB_24.drop 92).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_096 :
    ((r_smallB_24.drop 96).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_100 :
    ((r_smallB_24.drop 100).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_104 :
    ((r_smallB_24.drop 104).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_108 :
    ((r_smallB_24.drop 108).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_112 :
    ((r_smallB_24.drop 112).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_116 :
    ((r_smallB_24.drop 116).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_120 :
    ((r_smallB_24.drop 120).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_124 :
    ((r_smallB_24.drop 124).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_128 :
    ((r_smallB_24.drop 128).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_132 :
    ((r_smallB_24.drop 132).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_136 :
    ((r_smallB_24.drop 136).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_140 :
    ((r_smallB_24.drop 140).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_144 :
    ((r_smallB_24.drop 144).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_148 :
    ((r_smallB_24.drop 148).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_152 :
    ((r_smallB_24.drop 152).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_156 :
    ((r_smallB_24.drop 156).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_160 :
    ((r_smallB_24.drop 160).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_164 :
    ((r_smallB_24.drop 164).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_168 :
    ((r_smallB_24.drop 168).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_172 :
    ((r_smallB_24.drop 172).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_176 :
    ((r_smallB_24.drop 176).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_180 :
    ((r_smallB_24.drop 180).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_184 :
    ((r_smallB_24.drop 184).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_188 :
    ((r_smallB_24.drop 188).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_192 :
    ((r_smallB_24.drop 192).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_196 :
    ((r_smallB_24.drop 196).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel
theorem part_smallB_24_200 :
    ((r_smallB_24.drop 200).take 4).all (Taylor.Static.certify s_smallB_24.m) = true := by
  decide +kernel

theorem path_smallB_24 : r_smallB_24.all (Fast.certify s_smallB_24.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallB_24.drop 0).all (Taylor.Static.certify s_smallB_24.m) = true
  refine join part_smallB_24_000 ?_
  refine join part_smallB_24_004 ?_
  refine join part_smallB_24_008 ?_
  refine join part_smallB_24_012 ?_
  refine join part_smallB_24_016 ?_
  refine join part_smallB_24_020 ?_
  refine join part_smallB_24_024 ?_
  refine join part_smallB_24_028 ?_
  refine join part_smallB_24_032 ?_
  refine join part_smallB_24_036 ?_
  refine join part_smallB_24_040 ?_
  refine join part_smallB_24_044 ?_
  refine join part_smallB_24_048 ?_
  refine join part_smallB_24_052 ?_
  refine join part_smallB_24_056 ?_
  refine join part_smallB_24_060 ?_
  refine join part_smallB_24_064 ?_
  refine join part_smallB_24_068 ?_
  refine join part_smallB_24_072 ?_
  refine join part_smallB_24_076 ?_
  refine join part_smallB_24_080 ?_
  refine join part_smallB_24_084 ?_
  refine join part_smallB_24_088 ?_
  refine join part_smallB_24_092 ?_
  refine join part_smallB_24_096 ?_
  refine join part_smallB_24_100 ?_
  refine join part_smallB_24_104 ?_
  refine join part_smallB_24_108 ?_
  refine join part_smallB_24_112 ?_
  refine join part_smallB_24_116 ?_
  refine join part_smallB_24_120 ?_
  refine join part_smallB_24_124 ?_
  refine join part_smallB_24_128 ?_
  refine join part_smallB_24_132 ?_
  refine join part_smallB_24_136 ?_
  refine join part_smallB_24_140 ?_
  refine join part_smallB_24_144 ?_
  refine join part_smallB_24_148 ?_
  refine join part_smallB_24_152 ?_
  refine join part_smallB_24_156 ?_
  refine join part_smallB_24_160 ?_
  refine join part_smallB_24_164 ?_
  refine join part_smallB_24_168 ?_
  refine join part_smallB_24_172 ?_
  refine join part_smallB_24_176 ?_
  refine join part_smallB_24_180 ?_
  refine join part_smallB_24_184 ?_
  refine join part_smallB_24_188 ?_
  refine join part_smallB_24_192 ?_
  refine join part_smallB_24_196 ?_
  refine join part_smallB_24_200 ?_
  decide +kernel

end Rotor.Cert.Log
