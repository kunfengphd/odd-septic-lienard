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

theorem part_smallA_31_000 :
    ((r_smallA_31.drop 0).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_004 :
    ((r_smallA_31.drop 4).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_008 :
    ((r_smallA_31.drop 8).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_012 :
    ((r_smallA_31.drop 12).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_016 :
    ((r_smallA_31.drop 16).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_020 :
    ((r_smallA_31.drop 20).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_024 :
    ((r_smallA_31.drop 24).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_028 :
    ((r_smallA_31.drop 28).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_032 :
    ((r_smallA_31.drop 32).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_036 :
    ((r_smallA_31.drop 36).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_040 :
    ((r_smallA_31.drop 40).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_044 :
    ((r_smallA_31.drop 44).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_048 :
    ((r_smallA_31.drop 48).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_052 :
    ((r_smallA_31.drop 52).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_056 :
    ((r_smallA_31.drop 56).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_060 :
    ((r_smallA_31.drop 60).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_064 :
    ((r_smallA_31.drop 64).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_068 :
    ((r_smallA_31.drop 68).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_072 :
    ((r_smallA_31.drop 72).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_076 :
    ((r_smallA_31.drop 76).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_080 :
    ((r_smallA_31.drop 80).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_084 :
    ((r_smallA_31.drop 84).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_088 :
    ((r_smallA_31.drop 88).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_092 :
    ((r_smallA_31.drop 92).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_096 :
    ((r_smallA_31.drop 96).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_100 :
    ((r_smallA_31.drop 100).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_104 :
    ((r_smallA_31.drop 104).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_108 :
    ((r_smallA_31.drop 108).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_112 :
    ((r_smallA_31.drop 112).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_116 :
    ((r_smallA_31.drop 116).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_120 :
    ((r_smallA_31.drop 120).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_124 :
    ((r_smallA_31.drop 124).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_128 :
    ((r_smallA_31.drop 128).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_132 :
    ((r_smallA_31.drop 132).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_136 :
    ((r_smallA_31.drop 136).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_140 :
    ((r_smallA_31.drop 140).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_144 :
    ((r_smallA_31.drop 144).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_148 :
    ((r_smallA_31.drop 148).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_152 :
    ((r_smallA_31.drop 152).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_156 :
    ((r_smallA_31.drop 156).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_160 :
    ((r_smallA_31.drop 160).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_164 :
    ((r_smallA_31.drop 164).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_168 :
    ((r_smallA_31.drop 168).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_172 :
    ((r_smallA_31.drop 172).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_176 :
    ((r_smallA_31.drop 176).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_180 :
    ((r_smallA_31.drop 180).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_184 :
    ((r_smallA_31.drop 184).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_188 :
    ((r_smallA_31.drop 188).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_192 :
    ((r_smallA_31.drop 192).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_196 :
    ((r_smallA_31.drop 196).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel
theorem part_smallA_31_200 :
    ((r_smallA_31.drop 200).take 4).all (Taylor.Static.certify s_smallA_31.m) = true := by
  decide +kernel

theorem path_smallA_31 : r_smallA_31.all (Fast.certify s_smallA_31.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_31.drop 0).all (Taylor.Static.certify s_smallA_31.m) = true
  refine join part_smallA_31_000 ?_
  refine join part_smallA_31_004 ?_
  refine join part_smallA_31_008 ?_
  refine join part_smallA_31_012 ?_
  refine join part_smallA_31_016 ?_
  refine join part_smallA_31_020 ?_
  refine join part_smallA_31_024 ?_
  refine join part_smallA_31_028 ?_
  refine join part_smallA_31_032 ?_
  refine join part_smallA_31_036 ?_
  refine join part_smallA_31_040 ?_
  refine join part_smallA_31_044 ?_
  refine join part_smallA_31_048 ?_
  refine join part_smallA_31_052 ?_
  refine join part_smallA_31_056 ?_
  refine join part_smallA_31_060 ?_
  refine join part_smallA_31_064 ?_
  refine join part_smallA_31_068 ?_
  refine join part_smallA_31_072 ?_
  refine join part_smallA_31_076 ?_
  refine join part_smallA_31_080 ?_
  refine join part_smallA_31_084 ?_
  refine join part_smallA_31_088 ?_
  refine join part_smallA_31_092 ?_
  refine join part_smallA_31_096 ?_
  refine join part_smallA_31_100 ?_
  refine join part_smallA_31_104 ?_
  refine join part_smallA_31_108 ?_
  refine join part_smallA_31_112 ?_
  refine join part_smallA_31_116 ?_
  refine join part_smallA_31_120 ?_
  refine join part_smallA_31_124 ?_
  refine join part_smallA_31_128 ?_
  refine join part_smallA_31_132 ?_
  refine join part_smallA_31_136 ?_
  refine join part_smallA_31_140 ?_
  refine join part_smallA_31_144 ?_
  refine join part_smallA_31_148 ?_
  refine join part_smallA_31_152 ?_
  refine join part_smallA_31_156 ?_
  refine join part_smallA_31_160 ?_
  refine join part_smallA_31_164 ?_
  refine join part_smallA_31_168 ?_
  refine join part_smallA_31_172 ?_
  refine join part_smallA_31_176 ?_
  refine join part_smallA_31_180 ?_
  refine join part_smallA_31_184 ?_
  refine join part_smallA_31_188 ?_
  refine join part_smallA_31_192 ?_
  refine join part_smallA_31_196 ?_
  refine join part_smallA_31_200 ?_
  decide +kernel

end Rotor.Cert.Log
