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

theorem part_smallA_25_000 :
    ((r_smallA_25.drop 0).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_004 :
    ((r_smallA_25.drop 4).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_008 :
    ((r_smallA_25.drop 8).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_012 :
    ((r_smallA_25.drop 12).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_016 :
    ((r_smallA_25.drop 16).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_020 :
    ((r_smallA_25.drop 20).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_024 :
    ((r_smallA_25.drop 24).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_028 :
    ((r_smallA_25.drop 28).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_032 :
    ((r_smallA_25.drop 32).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_036 :
    ((r_smallA_25.drop 36).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_040 :
    ((r_smallA_25.drop 40).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_044 :
    ((r_smallA_25.drop 44).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_048 :
    ((r_smallA_25.drop 48).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_052 :
    ((r_smallA_25.drop 52).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_056 :
    ((r_smallA_25.drop 56).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_060 :
    ((r_smallA_25.drop 60).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_064 :
    ((r_smallA_25.drop 64).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_068 :
    ((r_smallA_25.drop 68).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_072 :
    ((r_smallA_25.drop 72).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_076 :
    ((r_smallA_25.drop 76).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_080 :
    ((r_smallA_25.drop 80).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_084 :
    ((r_smallA_25.drop 84).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_088 :
    ((r_smallA_25.drop 88).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_092 :
    ((r_smallA_25.drop 92).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_096 :
    ((r_smallA_25.drop 96).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_100 :
    ((r_smallA_25.drop 100).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_104 :
    ((r_smallA_25.drop 104).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_108 :
    ((r_smallA_25.drop 108).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_112 :
    ((r_smallA_25.drop 112).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_116 :
    ((r_smallA_25.drop 116).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_120 :
    ((r_smallA_25.drop 120).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_124 :
    ((r_smallA_25.drop 124).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_128 :
    ((r_smallA_25.drop 128).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_132 :
    ((r_smallA_25.drop 132).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_136 :
    ((r_smallA_25.drop 136).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_140 :
    ((r_smallA_25.drop 140).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_144 :
    ((r_smallA_25.drop 144).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_148 :
    ((r_smallA_25.drop 148).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_152 :
    ((r_smallA_25.drop 152).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_156 :
    ((r_smallA_25.drop 156).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_160 :
    ((r_smallA_25.drop 160).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_164 :
    ((r_smallA_25.drop 164).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_168 :
    ((r_smallA_25.drop 168).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_172 :
    ((r_smallA_25.drop 172).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_176 :
    ((r_smallA_25.drop 176).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_180 :
    ((r_smallA_25.drop 180).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_184 :
    ((r_smallA_25.drop 184).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_188 :
    ((r_smallA_25.drop 188).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_192 :
    ((r_smallA_25.drop 192).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_196 :
    ((r_smallA_25.drop 196).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel
theorem part_smallA_25_200 :
    ((r_smallA_25.drop 200).take 4).all (Taylor.Static.certify s_smallA_25.m) = true := by
  decide +kernel

theorem path_smallA_25 : r_smallA_25.all (Fast.certify s_smallA_25.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_25.drop 0).all (Taylor.Static.certify s_smallA_25.m) = true
  refine join part_smallA_25_000 ?_
  refine join part_smallA_25_004 ?_
  refine join part_smallA_25_008 ?_
  refine join part_smallA_25_012 ?_
  refine join part_smallA_25_016 ?_
  refine join part_smallA_25_020 ?_
  refine join part_smallA_25_024 ?_
  refine join part_smallA_25_028 ?_
  refine join part_smallA_25_032 ?_
  refine join part_smallA_25_036 ?_
  refine join part_smallA_25_040 ?_
  refine join part_smallA_25_044 ?_
  refine join part_smallA_25_048 ?_
  refine join part_smallA_25_052 ?_
  refine join part_smallA_25_056 ?_
  refine join part_smallA_25_060 ?_
  refine join part_smallA_25_064 ?_
  refine join part_smallA_25_068 ?_
  refine join part_smallA_25_072 ?_
  refine join part_smallA_25_076 ?_
  refine join part_smallA_25_080 ?_
  refine join part_smallA_25_084 ?_
  refine join part_smallA_25_088 ?_
  refine join part_smallA_25_092 ?_
  refine join part_smallA_25_096 ?_
  refine join part_smallA_25_100 ?_
  refine join part_smallA_25_104 ?_
  refine join part_smallA_25_108 ?_
  refine join part_smallA_25_112 ?_
  refine join part_smallA_25_116 ?_
  refine join part_smallA_25_120 ?_
  refine join part_smallA_25_124 ?_
  refine join part_smallA_25_128 ?_
  refine join part_smallA_25_132 ?_
  refine join part_smallA_25_136 ?_
  refine join part_smallA_25_140 ?_
  refine join part_smallA_25_144 ?_
  refine join part_smallA_25_148 ?_
  refine join part_smallA_25_152 ?_
  refine join part_smallA_25_156 ?_
  refine join part_smallA_25_160 ?_
  refine join part_smallA_25_164 ?_
  refine join part_smallA_25_168 ?_
  refine join part_smallA_25_172 ?_
  refine join part_smallA_25_176 ?_
  refine join part_smallA_25_180 ?_
  refine join part_smallA_25_184 ?_
  refine join part_smallA_25_188 ?_
  refine join part_smallA_25_192 ?_
  refine join part_smallA_25_196 ?_
  refine join part_smallA_25_200 ?_
  decide +kernel

end Rotor.Cert.Log
