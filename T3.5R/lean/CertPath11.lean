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

theorem part_lowerA_10_000 :
    ((r_lowerA_10.drop 0).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_004 :
    ((r_lowerA_10.drop 4).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_008 :
    ((r_lowerA_10.drop 8).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_012 :
    ((r_lowerA_10.drop 12).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_016 :
    ((r_lowerA_10.drop 16).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_020 :
    ((r_lowerA_10.drop 20).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_024 :
    ((r_lowerA_10.drop 24).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_028 :
    ((r_lowerA_10.drop 28).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_032 :
    ((r_lowerA_10.drop 32).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_036 :
    ((r_lowerA_10.drop 36).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_040 :
    ((r_lowerA_10.drop 40).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_044 :
    ((r_lowerA_10.drop 44).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_048 :
    ((r_lowerA_10.drop 48).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_052 :
    ((r_lowerA_10.drop 52).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_056 :
    ((r_lowerA_10.drop 56).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_060 :
    ((r_lowerA_10.drop 60).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_064 :
    ((r_lowerA_10.drop 64).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_068 :
    ((r_lowerA_10.drop 68).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_072 :
    ((r_lowerA_10.drop 72).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_076 :
    ((r_lowerA_10.drop 76).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_080 :
    ((r_lowerA_10.drop 80).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_084 :
    ((r_lowerA_10.drop 84).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_088 :
    ((r_lowerA_10.drop 88).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_092 :
    ((r_lowerA_10.drop 92).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_096 :
    ((r_lowerA_10.drop 96).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_100 :
    ((r_lowerA_10.drop 100).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_104 :
    ((r_lowerA_10.drop 104).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_108 :
    ((r_lowerA_10.drop 108).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_112 :
    ((r_lowerA_10.drop 112).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_116 :
    ((r_lowerA_10.drop 116).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_120 :
    ((r_lowerA_10.drop 120).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_124 :
    ((r_lowerA_10.drop 124).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_128 :
    ((r_lowerA_10.drop 128).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_132 :
    ((r_lowerA_10.drop 132).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_136 :
    ((r_lowerA_10.drop 136).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_140 :
    ((r_lowerA_10.drop 140).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_144 :
    ((r_lowerA_10.drop 144).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_148 :
    ((r_lowerA_10.drop 148).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_152 :
    ((r_lowerA_10.drop 152).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_156 :
    ((r_lowerA_10.drop 156).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_160 :
    ((r_lowerA_10.drop 160).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_164 :
    ((r_lowerA_10.drop 164).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_168 :
    ((r_lowerA_10.drop 168).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_172 :
    ((r_lowerA_10.drop 172).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_176 :
    ((r_lowerA_10.drop 176).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_180 :
    ((r_lowerA_10.drop 180).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_184 :
    ((r_lowerA_10.drop 184).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_188 :
    ((r_lowerA_10.drop 188).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_192 :
    ((r_lowerA_10.drop 192).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_196 :
    ((r_lowerA_10.drop 196).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel
theorem part_lowerA_10_200 :
    ((r_lowerA_10.drop 200).take 4).all (Taylor.Static.certify s_lowerA_10.m) = true := by
  decide +kernel

theorem path_lowerA_10 : r_lowerA_10.all (Fast.certify s_lowerA_10.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_lowerA_10.drop 0).all (Taylor.Static.certify s_lowerA_10.m) = true
  refine join part_lowerA_10_000 ?_
  refine join part_lowerA_10_004 ?_
  refine join part_lowerA_10_008 ?_
  refine join part_lowerA_10_012 ?_
  refine join part_lowerA_10_016 ?_
  refine join part_lowerA_10_020 ?_
  refine join part_lowerA_10_024 ?_
  refine join part_lowerA_10_028 ?_
  refine join part_lowerA_10_032 ?_
  refine join part_lowerA_10_036 ?_
  refine join part_lowerA_10_040 ?_
  refine join part_lowerA_10_044 ?_
  refine join part_lowerA_10_048 ?_
  refine join part_lowerA_10_052 ?_
  refine join part_lowerA_10_056 ?_
  refine join part_lowerA_10_060 ?_
  refine join part_lowerA_10_064 ?_
  refine join part_lowerA_10_068 ?_
  refine join part_lowerA_10_072 ?_
  refine join part_lowerA_10_076 ?_
  refine join part_lowerA_10_080 ?_
  refine join part_lowerA_10_084 ?_
  refine join part_lowerA_10_088 ?_
  refine join part_lowerA_10_092 ?_
  refine join part_lowerA_10_096 ?_
  refine join part_lowerA_10_100 ?_
  refine join part_lowerA_10_104 ?_
  refine join part_lowerA_10_108 ?_
  refine join part_lowerA_10_112 ?_
  refine join part_lowerA_10_116 ?_
  refine join part_lowerA_10_120 ?_
  refine join part_lowerA_10_124 ?_
  refine join part_lowerA_10_128 ?_
  refine join part_lowerA_10_132 ?_
  refine join part_lowerA_10_136 ?_
  refine join part_lowerA_10_140 ?_
  refine join part_lowerA_10_144 ?_
  refine join part_lowerA_10_148 ?_
  refine join part_lowerA_10_152 ?_
  refine join part_lowerA_10_156 ?_
  refine join part_lowerA_10_160 ?_
  refine join part_lowerA_10_164 ?_
  refine join part_lowerA_10_168 ?_
  refine join part_lowerA_10_172 ?_
  refine join part_lowerA_10_176 ?_
  refine join part_lowerA_10_180 ?_
  refine join part_lowerA_10_184 ?_
  refine join part_lowerA_10_188 ?_
  refine join part_lowerA_10_192 ?_
  refine join part_lowerA_10_196 ?_
  refine join part_lowerA_10_200 ?_
  decide +kernel

end Rotor.Cert.Log
