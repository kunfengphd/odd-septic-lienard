import TaylorStaticEq
import CertBlock07

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallA_33_000 :
    ((r_smallA_33.drop 0).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_004 :
    ((r_smallA_33.drop 4).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_008 :
    ((r_smallA_33.drop 8).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_012 :
    ((r_smallA_33.drop 12).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_016 :
    ((r_smallA_33.drop 16).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_020 :
    ((r_smallA_33.drop 20).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_024 :
    ((r_smallA_33.drop 24).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_028 :
    ((r_smallA_33.drop 28).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_032 :
    ((r_smallA_33.drop 32).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_036 :
    ((r_smallA_33.drop 36).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_040 :
    ((r_smallA_33.drop 40).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_044 :
    ((r_smallA_33.drop 44).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_048 :
    ((r_smallA_33.drop 48).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_052 :
    ((r_smallA_33.drop 52).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_056 :
    ((r_smallA_33.drop 56).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_060 :
    ((r_smallA_33.drop 60).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_064 :
    ((r_smallA_33.drop 64).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_068 :
    ((r_smallA_33.drop 68).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_072 :
    ((r_smallA_33.drop 72).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_076 :
    ((r_smallA_33.drop 76).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_080 :
    ((r_smallA_33.drop 80).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_084 :
    ((r_smallA_33.drop 84).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_088 :
    ((r_smallA_33.drop 88).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_092 :
    ((r_smallA_33.drop 92).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_096 :
    ((r_smallA_33.drop 96).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_100 :
    ((r_smallA_33.drop 100).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_104 :
    ((r_smallA_33.drop 104).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_108 :
    ((r_smallA_33.drop 108).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_112 :
    ((r_smallA_33.drop 112).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_116 :
    ((r_smallA_33.drop 116).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_120 :
    ((r_smallA_33.drop 120).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_124 :
    ((r_smallA_33.drop 124).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_128 :
    ((r_smallA_33.drop 128).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_132 :
    ((r_smallA_33.drop 132).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_136 :
    ((r_smallA_33.drop 136).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_140 :
    ((r_smallA_33.drop 140).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_144 :
    ((r_smallA_33.drop 144).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_148 :
    ((r_smallA_33.drop 148).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_152 :
    ((r_smallA_33.drop 152).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_156 :
    ((r_smallA_33.drop 156).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_160 :
    ((r_smallA_33.drop 160).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_164 :
    ((r_smallA_33.drop 164).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_168 :
    ((r_smallA_33.drop 168).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_172 :
    ((r_smallA_33.drop 172).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_176 :
    ((r_smallA_33.drop 176).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_180 :
    ((r_smallA_33.drop 180).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_184 :
    ((r_smallA_33.drop 184).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_188 :
    ((r_smallA_33.drop 188).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_192 :
    ((r_smallA_33.drop 192).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_196 :
    ((r_smallA_33.drop 196).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel
theorem part_smallA_33_200 :
    ((r_smallA_33.drop 200).take 4).all (Taylor.Static.certify s_smallA_33.m) = true := by
  decide +kernel

theorem path_smallA_33 : r_smallA_33.all (Fast.certify s_smallA_33.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_33.drop 0).all (Taylor.Static.certify s_smallA_33.m) = true
  refine join part_smallA_33_000 ?_
  refine join part_smallA_33_004 ?_
  refine join part_smallA_33_008 ?_
  refine join part_smallA_33_012 ?_
  refine join part_smallA_33_016 ?_
  refine join part_smallA_33_020 ?_
  refine join part_smallA_33_024 ?_
  refine join part_smallA_33_028 ?_
  refine join part_smallA_33_032 ?_
  refine join part_smallA_33_036 ?_
  refine join part_smallA_33_040 ?_
  refine join part_smallA_33_044 ?_
  refine join part_smallA_33_048 ?_
  refine join part_smallA_33_052 ?_
  refine join part_smallA_33_056 ?_
  refine join part_smallA_33_060 ?_
  refine join part_smallA_33_064 ?_
  refine join part_smallA_33_068 ?_
  refine join part_smallA_33_072 ?_
  refine join part_smallA_33_076 ?_
  refine join part_smallA_33_080 ?_
  refine join part_smallA_33_084 ?_
  refine join part_smallA_33_088 ?_
  refine join part_smallA_33_092 ?_
  refine join part_smallA_33_096 ?_
  refine join part_smallA_33_100 ?_
  refine join part_smallA_33_104 ?_
  refine join part_smallA_33_108 ?_
  refine join part_smallA_33_112 ?_
  refine join part_smallA_33_116 ?_
  refine join part_smallA_33_120 ?_
  refine join part_smallA_33_124 ?_
  refine join part_smallA_33_128 ?_
  refine join part_smallA_33_132 ?_
  refine join part_smallA_33_136 ?_
  refine join part_smallA_33_140 ?_
  refine join part_smallA_33_144 ?_
  refine join part_smallA_33_148 ?_
  refine join part_smallA_33_152 ?_
  refine join part_smallA_33_156 ?_
  refine join part_smallA_33_160 ?_
  refine join part_smallA_33_164 ?_
  refine join part_smallA_33_168 ?_
  refine join part_smallA_33_172 ?_
  refine join part_smallA_33_176 ?_
  refine join part_smallA_33_180 ?_
  refine join part_smallA_33_184 ?_
  refine join part_smallA_33_188 ?_
  refine join part_smallA_33_192 ?_
  refine join part_smallA_33_196 ?_
  refine join part_smallA_33_200 ?_
  decide +kernel

end Rotor.Cert.Log
