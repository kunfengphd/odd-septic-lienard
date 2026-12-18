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

theorem part_lowerA_14_000 :
    ((r_lowerA_14.drop 0).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_004 :
    ((r_lowerA_14.drop 4).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_008 :
    ((r_lowerA_14.drop 8).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_012 :
    ((r_lowerA_14.drop 12).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_016 :
    ((r_lowerA_14.drop 16).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_020 :
    ((r_lowerA_14.drop 20).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_024 :
    ((r_lowerA_14.drop 24).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_028 :
    ((r_lowerA_14.drop 28).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_032 :
    ((r_lowerA_14.drop 32).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_036 :
    ((r_lowerA_14.drop 36).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_040 :
    ((r_lowerA_14.drop 40).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_044 :
    ((r_lowerA_14.drop 44).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_048 :
    ((r_lowerA_14.drop 48).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_052 :
    ((r_lowerA_14.drop 52).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_056 :
    ((r_lowerA_14.drop 56).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_060 :
    ((r_lowerA_14.drop 60).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_064 :
    ((r_lowerA_14.drop 64).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_068 :
    ((r_lowerA_14.drop 68).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_072 :
    ((r_lowerA_14.drop 72).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_076 :
    ((r_lowerA_14.drop 76).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_080 :
    ((r_lowerA_14.drop 80).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_084 :
    ((r_lowerA_14.drop 84).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_088 :
    ((r_lowerA_14.drop 88).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_092 :
    ((r_lowerA_14.drop 92).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_096 :
    ((r_lowerA_14.drop 96).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_100 :
    ((r_lowerA_14.drop 100).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_104 :
    ((r_lowerA_14.drop 104).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_108 :
    ((r_lowerA_14.drop 108).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_112 :
    ((r_lowerA_14.drop 112).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_116 :
    ((r_lowerA_14.drop 116).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_120 :
    ((r_lowerA_14.drop 120).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_124 :
    ((r_lowerA_14.drop 124).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_128 :
    ((r_lowerA_14.drop 128).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_132 :
    ((r_lowerA_14.drop 132).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_136 :
    ((r_lowerA_14.drop 136).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_140 :
    ((r_lowerA_14.drop 140).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_144 :
    ((r_lowerA_14.drop 144).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_148 :
    ((r_lowerA_14.drop 148).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_152 :
    ((r_lowerA_14.drop 152).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_156 :
    ((r_lowerA_14.drop 156).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_160 :
    ((r_lowerA_14.drop 160).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_164 :
    ((r_lowerA_14.drop 164).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_168 :
    ((r_lowerA_14.drop 168).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_172 :
    ((r_lowerA_14.drop 172).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_176 :
    ((r_lowerA_14.drop 176).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_180 :
    ((r_lowerA_14.drop 180).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_184 :
    ((r_lowerA_14.drop 184).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_188 :
    ((r_lowerA_14.drop 188).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_192 :
    ((r_lowerA_14.drop 192).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_196 :
    ((r_lowerA_14.drop 196).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel
theorem part_lowerA_14_200 :
    ((r_lowerA_14.drop 200).take 4).all (Taylor.Static.certify s_lowerA_14.m) = true := by
  decide +kernel

theorem path_lowerA_14 : r_lowerA_14.all (Fast.certify s_lowerA_14.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_lowerA_14.drop 0).all (Taylor.Static.certify s_lowerA_14.m) = true
  refine join part_lowerA_14_000 ?_
  refine join part_lowerA_14_004 ?_
  refine join part_lowerA_14_008 ?_
  refine join part_lowerA_14_012 ?_
  refine join part_lowerA_14_016 ?_
  refine join part_lowerA_14_020 ?_
  refine join part_lowerA_14_024 ?_
  refine join part_lowerA_14_028 ?_
  refine join part_lowerA_14_032 ?_
  refine join part_lowerA_14_036 ?_
  refine join part_lowerA_14_040 ?_
  refine join part_lowerA_14_044 ?_
  refine join part_lowerA_14_048 ?_
  refine join part_lowerA_14_052 ?_
  refine join part_lowerA_14_056 ?_
  refine join part_lowerA_14_060 ?_
  refine join part_lowerA_14_064 ?_
  refine join part_lowerA_14_068 ?_
  refine join part_lowerA_14_072 ?_
  refine join part_lowerA_14_076 ?_
  refine join part_lowerA_14_080 ?_
  refine join part_lowerA_14_084 ?_
  refine join part_lowerA_14_088 ?_
  refine join part_lowerA_14_092 ?_
  refine join part_lowerA_14_096 ?_
  refine join part_lowerA_14_100 ?_
  refine join part_lowerA_14_104 ?_
  refine join part_lowerA_14_108 ?_
  refine join part_lowerA_14_112 ?_
  refine join part_lowerA_14_116 ?_
  refine join part_lowerA_14_120 ?_
  refine join part_lowerA_14_124 ?_
  refine join part_lowerA_14_128 ?_
  refine join part_lowerA_14_132 ?_
  refine join part_lowerA_14_136 ?_
  refine join part_lowerA_14_140 ?_
  refine join part_lowerA_14_144 ?_
  refine join part_lowerA_14_148 ?_
  refine join part_lowerA_14_152 ?_
  refine join part_lowerA_14_156 ?_
  refine join part_lowerA_14_160 ?_
  refine join part_lowerA_14_164 ?_
  refine join part_lowerA_14_168 ?_
  refine join part_lowerA_14_172 ?_
  refine join part_lowerA_14_176 ?_
  refine join part_lowerA_14_180 ?_
  refine join part_lowerA_14_184 ?_
  refine join part_lowerA_14_188 ?_
  refine join part_lowerA_14_192 ?_
  refine join part_lowerA_14_196 ?_
  refine join part_lowerA_14_200 ?_
  decide +kernel

end Rotor.Cert.Log
