import TaylorStaticEq
import CertBlock04

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallA_15_000 :
    ((r_smallA_15.drop 0).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_004 :
    ((r_smallA_15.drop 4).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_008 :
    ((r_smallA_15.drop 8).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_012 :
    ((r_smallA_15.drop 12).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_016 :
    ((r_smallA_15.drop 16).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_020 :
    ((r_smallA_15.drop 20).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_024 :
    ((r_smallA_15.drop 24).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_028 :
    ((r_smallA_15.drop 28).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_032 :
    ((r_smallA_15.drop 32).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_036 :
    ((r_smallA_15.drop 36).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_040 :
    ((r_smallA_15.drop 40).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_044 :
    ((r_smallA_15.drop 44).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_048 :
    ((r_smallA_15.drop 48).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_052 :
    ((r_smallA_15.drop 52).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_056 :
    ((r_smallA_15.drop 56).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_060 :
    ((r_smallA_15.drop 60).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_064 :
    ((r_smallA_15.drop 64).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_068 :
    ((r_smallA_15.drop 68).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_072 :
    ((r_smallA_15.drop 72).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_076 :
    ((r_smallA_15.drop 76).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_080 :
    ((r_smallA_15.drop 80).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_084 :
    ((r_smallA_15.drop 84).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_088 :
    ((r_smallA_15.drop 88).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_092 :
    ((r_smallA_15.drop 92).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_096 :
    ((r_smallA_15.drop 96).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_100 :
    ((r_smallA_15.drop 100).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_104 :
    ((r_smallA_15.drop 104).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_108 :
    ((r_smallA_15.drop 108).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_112 :
    ((r_smallA_15.drop 112).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_116 :
    ((r_smallA_15.drop 116).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_120 :
    ((r_smallA_15.drop 120).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_124 :
    ((r_smallA_15.drop 124).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_128 :
    ((r_smallA_15.drop 128).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_132 :
    ((r_smallA_15.drop 132).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_136 :
    ((r_smallA_15.drop 136).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_140 :
    ((r_smallA_15.drop 140).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_144 :
    ((r_smallA_15.drop 144).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_148 :
    ((r_smallA_15.drop 148).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_152 :
    ((r_smallA_15.drop 152).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_156 :
    ((r_smallA_15.drop 156).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_160 :
    ((r_smallA_15.drop 160).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_164 :
    ((r_smallA_15.drop 164).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_168 :
    ((r_smallA_15.drop 168).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_172 :
    ((r_smallA_15.drop 172).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_176 :
    ((r_smallA_15.drop 176).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_180 :
    ((r_smallA_15.drop 180).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_184 :
    ((r_smallA_15.drop 184).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_188 :
    ((r_smallA_15.drop 188).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_192 :
    ((r_smallA_15.drop 192).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_196 :
    ((r_smallA_15.drop 196).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel
theorem part_smallA_15_200 :
    ((r_smallA_15.drop 200).take 4).all (Taylor.Static.certify s_smallA_15.m) = true := by
  decide +kernel

theorem path_smallA_15 : r_smallA_15.all (Fast.certify s_smallA_15.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_15.drop 0).all (Taylor.Static.certify s_smallA_15.m) = true
  refine join part_smallA_15_000 ?_
  refine join part_smallA_15_004 ?_
  refine join part_smallA_15_008 ?_
  refine join part_smallA_15_012 ?_
  refine join part_smallA_15_016 ?_
  refine join part_smallA_15_020 ?_
  refine join part_smallA_15_024 ?_
  refine join part_smallA_15_028 ?_
  refine join part_smallA_15_032 ?_
  refine join part_smallA_15_036 ?_
  refine join part_smallA_15_040 ?_
  refine join part_smallA_15_044 ?_
  refine join part_smallA_15_048 ?_
  refine join part_smallA_15_052 ?_
  refine join part_smallA_15_056 ?_
  refine join part_smallA_15_060 ?_
  refine join part_smallA_15_064 ?_
  refine join part_smallA_15_068 ?_
  refine join part_smallA_15_072 ?_
  refine join part_smallA_15_076 ?_
  refine join part_smallA_15_080 ?_
  refine join part_smallA_15_084 ?_
  refine join part_smallA_15_088 ?_
  refine join part_smallA_15_092 ?_
  refine join part_smallA_15_096 ?_
  refine join part_smallA_15_100 ?_
  refine join part_smallA_15_104 ?_
  refine join part_smallA_15_108 ?_
  refine join part_smallA_15_112 ?_
  refine join part_smallA_15_116 ?_
  refine join part_smallA_15_120 ?_
  refine join part_smallA_15_124 ?_
  refine join part_smallA_15_128 ?_
  refine join part_smallA_15_132 ?_
  refine join part_smallA_15_136 ?_
  refine join part_smallA_15_140 ?_
  refine join part_smallA_15_144 ?_
  refine join part_smallA_15_148 ?_
  refine join part_smallA_15_152 ?_
  refine join part_smallA_15_156 ?_
  refine join part_smallA_15_160 ?_
  refine join part_smallA_15_164 ?_
  refine join part_smallA_15_168 ?_
  refine join part_smallA_15_172 ?_
  refine join part_smallA_15_176 ?_
  refine join part_smallA_15_180 ?_
  refine join part_smallA_15_184 ?_
  refine join part_smallA_15_188 ?_
  refine join part_smallA_15_192 ?_
  refine join part_smallA_15_196 ?_
  refine join part_smallA_15_200 ?_
  decide +kernel

end Rotor.Cert.Log
