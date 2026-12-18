import TaylorStaticEq
import CertBlock02

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_lowerA_13_000 :
    ((r_lowerA_13.drop 0).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_004 :
    ((r_lowerA_13.drop 4).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_008 :
    ((r_lowerA_13.drop 8).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_012 :
    ((r_lowerA_13.drop 12).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_016 :
    ((r_lowerA_13.drop 16).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_020 :
    ((r_lowerA_13.drop 20).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_024 :
    ((r_lowerA_13.drop 24).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_028 :
    ((r_lowerA_13.drop 28).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_032 :
    ((r_lowerA_13.drop 32).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_036 :
    ((r_lowerA_13.drop 36).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_040 :
    ((r_lowerA_13.drop 40).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_044 :
    ((r_lowerA_13.drop 44).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_048 :
    ((r_lowerA_13.drop 48).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_052 :
    ((r_lowerA_13.drop 52).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_056 :
    ((r_lowerA_13.drop 56).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_060 :
    ((r_lowerA_13.drop 60).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_064 :
    ((r_lowerA_13.drop 64).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_068 :
    ((r_lowerA_13.drop 68).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_072 :
    ((r_lowerA_13.drop 72).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_076 :
    ((r_lowerA_13.drop 76).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_080 :
    ((r_lowerA_13.drop 80).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_084 :
    ((r_lowerA_13.drop 84).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_088 :
    ((r_lowerA_13.drop 88).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_092 :
    ((r_lowerA_13.drop 92).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_096 :
    ((r_lowerA_13.drop 96).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_100 :
    ((r_lowerA_13.drop 100).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_104 :
    ((r_lowerA_13.drop 104).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_108 :
    ((r_lowerA_13.drop 108).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_112 :
    ((r_lowerA_13.drop 112).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_116 :
    ((r_lowerA_13.drop 116).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_120 :
    ((r_lowerA_13.drop 120).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_124 :
    ((r_lowerA_13.drop 124).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_128 :
    ((r_lowerA_13.drop 128).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_132 :
    ((r_lowerA_13.drop 132).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_136 :
    ((r_lowerA_13.drop 136).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_140 :
    ((r_lowerA_13.drop 140).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_144 :
    ((r_lowerA_13.drop 144).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_148 :
    ((r_lowerA_13.drop 148).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_152 :
    ((r_lowerA_13.drop 152).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_156 :
    ((r_lowerA_13.drop 156).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_160 :
    ((r_lowerA_13.drop 160).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_164 :
    ((r_lowerA_13.drop 164).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_168 :
    ((r_lowerA_13.drop 168).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_172 :
    ((r_lowerA_13.drop 172).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_176 :
    ((r_lowerA_13.drop 176).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_180 :
    ((r_lowerA_13.drop 180).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_184 :
    ((r_lowerA_13.drop 184).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_188 :
    ((r_lowerA_13.drop 188).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_192 :
    ((r_lowerA_13.drop 192).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_196 :
    ((r_lowerA_13.drop 196).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel
theorem part_lowerA_13_200 :
    ((r_lowerA_13.drop 200).take 4).all (Taylor.Static.certify s_lowerA_13.m) = true := by
  decide +kernel

theorem path_lowerA_13 : r_lowerA_13.all (Fast.certify s_lowerA_13.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_lowerA_13.drop 0).all (Taylor.Static.certify s_lowerA_13.m) = true
  refine join part_lowerA_13_000 ?_
  refine join part_lowerA_13_004 ?_
  refine join part_lowerA_13_008 ?_
  refine join part_lowerA_13_012 ?_
  refine join part_lowerA_13_016 ?_
  refine join part_lowerA_13_020 ?_
  refine join part_lowerA_13_024 ?_
  refine join part_lowerA_13_028 ?_
  refine join part_lowerA_13_032 ?_
  refine join part_lowerA_13_036 ?_
  refine join part_lowerA_13_040 ?_
  refine join part_lowerA_13_044 ?_
  refine join part_lowerA_13_048 ?_
  refine join part_lowerA_13_052 ?_
  refine join part_lowerA_13_056 ?_
  refine join part_lowerA_13_060 ?_
  refine join part_lowerA_13_064 ?_
  refine join part_lowerA_13_068 ?_
  refine join part_lowerA_13_072 ?_
  refine join part_lowerA_13_076 ?_
  refine join part_lowerA_13_080 ?_
  refine join part_lowerA_13_084 ?_
  refine join part_lowerA_13_088 ?_
  refine join part_lowerA_13_092 ?_
  refine join part_lowerA_13_096 ?_
  refine join part_lowerA_13_100 ?_
  refine join part_lowerA_13_104 ?_
  refine join part_lowerA_13_108 ?_
  refine join part_lowerA_13_112 ?_
  refine join part_lowerA_13_116 ?_
  refine join part_lowerA_13_120 ?_
  refine join part_lowerA_13_124 ?_
  refine join part_lowerA_13_128 ?_
  refine join part_lowerA_13_132 ?_
  refine join part_lowerA_13_136 ?_
  refine join part_lowerA_13_140 ?_
  refine join part_lowerA_13_144 ?_
  refine join part_lowerA_13_148 ?_
  refine join part_lowerA_13_152 ?_
  refine join part_lowerA_13_156 ?_
  refine join part_lowerA_13_160 ?_
  refine join part_lowerA_13_164 ?_
  refine join part_lowerA_13_168 ?_
  refine join part_lowerA_13_172 ?_
  refine join part_lowerA_13_176 ?_
  refine join part_lowerA_13_180 ?_
  refine join part_lowerA_13_184 ?_
  refine join part_lowerA_13_188 ?_
  refine join part_lowerA_13_192 ?_
  refine join part_lowerA_13_196 ?_
  refine join part_lowerA_13_200 ?_
  decide +kernel

end Rotor.Cert.Log
