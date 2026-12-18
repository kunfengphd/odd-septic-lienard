import TaylorStaticEq
import CertBlock03

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallA_06_000 :
    ((r_smallA_06.drop 0).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_004 :
    ((r_smallA_06.drop 4).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_008 :
    ((r_smallA_06.drop 8).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_012 :
    ((r_smallA_06.drop 12).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_016 :
    ((r_smallA_06.drop 16).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_020 :
    ((r_smallA_06.drop 20).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_024 :
    ((r_smallA_06.drop 24).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_028 :
    ((r_smallA_06.drop 28).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_032 :
    ((r_smallA_06.drop 32).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_036 :
    ((r_smallA_06.drop 36).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_040 :
    ((r_smallA_06.drop 40).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_044 :
    ((r_smallA_06.drop 44).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_048 :
    ((r_smallA_06.drop 48).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_052 :
    ((r_smallA_06.drop 52).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_056 :
    ((r_smallA_06.drop 56).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_060 :
    ((r_smallA_06.drop 60).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_064 :
    ((r_smallA_06.drop 64).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_068 :
    ((r_smallA_06.drop 68).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_072 :
    ((r_smallA_06.drop 72).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_076 :
    ((r_smallA_06.drop 76).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_080 :
    ((r_smallA_06.drop 80).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_084 :
    ((r_smallA_06.drop 84).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_088 :
    ((r_smallA_06.drop 88).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_092 :
    ((r_smallA_06.drop 92).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_096 :
    ((r_smallA_06.drop 96).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_100 :
    ((r_smallA_06.drop 100).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_104 :
    ((r_smallA_06.drop 104).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_108 :
    ((r_smallA_06.drop 108).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_112 :
    ((r_smallA_06.drop 112).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_116 :
    ((r_smallA_06.drop 116).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_120 :
    ((r_smallA_06.drop 120).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_124 :
    ((r_smallA_06.drop 124).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_128 :
    ((r_smallA_06.drop 128).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_132 :
    ((r_smallA_06.drop 132).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_136 :
    ((r_smallA_06.drop 136).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_140 :
    ((r_smallA_06.drop 140).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_144 :
    ((r_smallA_06.drop 144).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_148 :
    ((r_smallA_06.drop 148).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_152 :
    ((r_smallA_06.drop 152).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_156 :
    ((r_smallA_06.drop 156).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_160 :
    ((r_smallA_06.drop 160).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_164 :
    ((r_smallA_06.drop 164).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_168 :
    ((r_smallA_06.drop 168).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_172 :
    ((r_smallA_06.drop 172).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_176 :
    ((r_smallA_06.drop 176).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_180 :
    ((r_smallA_06.drop 180).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_184 :
    ((r_smallA_06.drop 184).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_188 :
    ((r_smallA_06.drop 188).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_192 :
    ((r_smallA_06.drop 192).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_196 :
    ((r_smallA_06.drop 196).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel
theorem part_smallA_06_200 :
    ((r_smallA_06.drop 200).take 4).all (Taylor.Static.certify s_smallA_06.m) = true := by
  decide +kernel

theorem path_smallA_06 : r_smallA_06.all (Fast.certify s_smallA_06.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_06.drop 0).all (Taylor.Static.certify s_smallA_06.m) = true
  refine join part_smallA_06_000 ?_
  refine join part_smallA_06_004 ?_
  refine join part_smallA_06_008 ?_
  refine join part_smallA_06_012 ?_
  refine join part_smallA_06_016 ?_
  refine join part_smallA_06_020 ?_
  refine join part_smallA_06_024 ?_
  refine join part_smallA_06_028 ?_
  refine join part_smallA_06_032 ?_
  refine join part_smallA_06_036 ?_
  refine join part_smallA_06_040 ?_
  refine join part_smallA_06_044 ?_
  refine join part_smallA_06_048 ?_
  refine join part_smallA_06_052 ?_
  refine join part_smallA_06_056 ?_
  refine join part_smallA_06_060 ?_
  refine join part_smallA_06_064 ?_
  refine join part_smallA_06_068 ?_
  refine join part_smallA_06_072 ?_
  refine join part_smallA_06_076 ?_
  refine join part_smallA_06_080 ?_
  refine join part_smallA_06_084 ?_
  refine join part_smallA_06_088 ?_
  refine join part_smallA_06_092 ?_
  refine join part_smallA_06_096 ?_
  refine join part_smallA_06_100 ?_
  refine join part_smallA_06_104 ?_
  refine join part_smallA_06_108 ?_
  refine join part_smallA_06_112 ?_
  refine join part_smallA_06_116 ?_
  refine join part_smallA_06_120 ?_
  refine join part_smallA_06_124 ?_
  refine join part_smallA_06_128 ?_
  refine join part_smallA_06_132 ?_
  refine join part_smallA_06_136 ?_
  refine join part_smallA_06_140 ?_
  refine join part_smallA_06_144 ?_
  refine join part_smallA_06_148 ?_
  refine join part_smallA_06_152 ?_
  refine join part_smallA_06_156 ?_
  refine join part_smallA_06_160 ?_
  refine join part_smallA_06_164 ?_
  refine join part_smallA_06_168 ?_
  refine join part_smallA_06_172 ?_
  refine join part_smallA_06_176 ?_
  refine join part_smallA_06_180 ?_
  refine join part_smallA_06_184 ?_
  refine join part_smallA_06_188 ?_
  refine join part_smallA_06_192 ?_
  refine join part_smallA_06_196 ?_
  refine join part_smallA_06_200 ?_
  decide +kernel

end Rotor.Cert.Log
