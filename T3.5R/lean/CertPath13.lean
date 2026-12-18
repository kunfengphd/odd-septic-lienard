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

theorem part_lowerA_12_000 :
    ((r_lowerA_12.drop 0).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_004 :
    ((r_lowerA_12.drop 4).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_008 :
    ((r_lowerA_12.drop 8).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_012 :
    ((r_lowerA_12.drop 12).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_016 :
    ((r_lowerA_12.drop 16).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_020 :
    ((r_lowerA_12.drop 20).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_024 :
    ((r_lowerA_12.drop 24).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_028 :
    ((r_lowerA_12.drop 28).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_032 :
    ((r_lowerA_12.drop 32).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_036 :
    ((r_lowerA_12.drop 36).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_040 :
    ((r_lowerA_12.drop 40).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_044 :
    ((r_lowerA_12.drop 44).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_048 :
    ((r_lowerA_12.drop 48).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_052 :
    ((r_lowerA_12.drop 52).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_056 :
    ((r_lowerA_12.drop 56).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_060 :
    ((r_lowerA_12.drop 60).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_064 :
    ((r_lowerA_12.drop 64).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_068 :
    ((r_lowerA_12.drop 68).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_072 :
    ((r_lowerA_12.drop 72).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_076 :
    ((r_lowerA_12.drop 76).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_080 :
    ((r_lowerA_12.drop 80).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_084 :
    ((r_lowerA_12.drop 84).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_088 :
    ((r_lowerA_12.drop 88).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_092 :
    ((r_lowerA_12.drop 92).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_096 :
    ((r_lowerA_12.drop 96).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_100 :
    ((r_lowerA_12.drop 100).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_104 :
    ((r_lowerA_12.drop 104).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_108 :
    ((r_lowerA_12.drop 108).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_112 :
    ((r_lowerA_12.drop 112).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_116 :
    ((r_lowerA_12.drop 116).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_120 :
    ((r_lowerA_12.drop 120).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_124 :
    ((r_lowerA_12.drop 124).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_128 :
    ((r_lowerA_12.drop 128).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_132 :
    ((r_lowerA_12.drop 132).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_136 :
    ((r_lowerA_12.drop 136).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_140 :
    ((r_lowerA_12.drop 140).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_144 :
    ((r_lowerA_12.drop 144).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_148 :
    ((r_lowerA_12.drop 148).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_152 :
    ((r_lowerA_12.drop 152).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_156 :
    ((r_lowerA_12.drop 156).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_160 :
    ((r_lowerA_12.drop 160).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_164 :
    ((r_lowerA_12.drop 164).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_168 :
    ((r_lowerA_12.drop 168).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_172 :
    ((r_lowerA_12.drop 172).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_176 :
    ((r_lowerA_12.drop 176).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_180 :
    ((r_lowerA_12.drop 180).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_184 :
    ((r_lowerA_12.drop 184).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_188 :
    ((r_lowerA_12.drop 188).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_192 :
    ((r_lowerA_12.drop 192).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_196 :
    ((r_lowerA_12.drop 196).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel
theorem part_lowerA_12_200 :
    ((r_lowerA_12.drop 200).take 4).all (Taylor.Static.certify s_lowerA_12.m) = true := by
  decide +kernel

theorem path_lowerA_12 : r_lowerA_12.all (Fast.certify s_lowerA_12.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_lowerA_12.drop 0).all (Taylor.Static.certify s_lowerA_12.m) = true
  refine join part_lowerA_12_000 ?_
  refine join part_lowerA_12_004 ?_
  refine join part_lowerA_12_008 ?_
  refine join part_lowerA_12_012 ?_
  refine join part_lowerA_12_016 ?_
  refine join part_lowerA_12_020 ?_
  refine join part_lowerA_12_024 ?_
  refine join part_lowerA_12_028 ?_
  refine join part_lowerA_12_032 ?_
  refine join part_lowerA_12_036 ?_
  refine join part_lowerA_12_040 ?_
  refine join part_lowerA_12_044 ?_
  refine join part_lowerA_12_048 ?_
  refine join part_lowerA_12_052 ?_
  refine join part_lowerA_12_056 ?_
  refine join part_lowerA_12_060 ?_
  refine join part_lowerA_12_064 ?_
  refine join part_lowerA_12_068 ?_
  refine join part_lowerA_12_072 ?_
  refine join part_lowerA_12_076 ?_
  refine join part_lowerA_12_080 ?_
  refine join part_lowerA_12_084 ?_
  refine join part_lowerA_12_088 ?_
  refine join part_lowerA_12_092 ?_
  refine join part_lowerA_12_096 ?_
  refine join part_lowerA_12_100 ?_
  refine join part_lowerA_12_104 ?_
  refine join part_lowerA_12_108 ?_
  refine join part_lowerA_12_112 ?_
  refine join part_lowerA_12_116 ?_
  refine join part_lowerA_12_120 ?_
  refine join part_lowerA_12_124 ?_
  refine join part_lowerA_12_128 ?_
  refine join part_lowerA_12_132 ?_
  refine join part_lowerA_12_136 ?_
  refine join part_lowerA_12_140 ?_
  refine join part_lowerA_12_144 ?_
  refine join part_lowerA_12_148 ?_
  refine join part_lowerA_12_152 ?_
  refine join part_lowerA_12_156 ?_
  refine join part_lowerA_12_160 ?_
  refine join part_lowerA_12_164 ?_
  refine join part_lowerA_12_168 ?_
  refine join part_lowerA_12_172 ?_
  refine join part_lowerA_12_176 ?_
  refine join part_lowerA_12_180 ?_
  refine join part_lowerA_12_184 ?_
  refine join part_lowerA_12_188 ?_
  refine join part_lowerA_12_192 ?_
  refine join part_lowerA_12_196 ?_
  refine join part_lowerA_12_200 ?_
  decide +kernel

end Rotor.Cert.Log
