import TaylorStaticEq
import CertBlock09

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallB_20_000 :
    ((r_smallB_20.drop 0).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_004 :
    ((r_smallB_20.drop 4).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_008 :
    ((r_smallB_20.drop 8).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_012 :
    ((r_smallB_20.drop 12).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_016 :
    ((r_smallB_20.drop 16).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_020 :
    ((r_smallB_20.drop 20).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_024 :
    ((r_smallB_20.drop 24).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_028 :
    ((r_smallB_20.drop 28).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_032 :
    ((r_smallB_20.drop 32).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_036 :
    ((r_smallB_20.drop 36).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_040 :
    ((r_smallB_20.drop 40).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_044 :
    ((r_smallB_20.drop 44).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_048 :
    ((r_smallB_20.drop 48).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_052 :
    ((r_smallB_20.drop 52).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_056 :
    ((r_smallB_20.drop 56).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_060 :
    ((r_smallB_20.drop 60).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_064 :
    ((r_smallB_20.drop 64).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_068 :
    ((r_smallB_20.drop 68).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_072 :
    ((r_smallB_20.drop 72).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_076 :
    ((r_smallB_20.drop 76).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_080 :
    ((r_smallB_20.drop 80).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_084 :
    ((r_smallB_20.drop 84).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_088 :
    ((r_smallB_20.drop 88).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_092 :
    ((r_smallB_20.drop 92).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_096 :
    ((r_smallB_20.drop 96).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_100 :
    ((r_smallB_20.drop 100).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_104 :
    ((r_smallB_20.drop 104).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_108 :
    ((r_smallB_20.drop 108).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_112 :
    ((r_smallB_20.drop 112).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_116 :
    ((r_smallB_20.drop 116).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_120 :
    ((r_smallB_20.drop 120).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_124 :
    ((r_smallB_20.drop 124).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_128 :
    ((r_smallB_20.drop 128).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_132 :
    ((r_smallB_20.drop 132).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_136 :
    ((r_smallB_20.drop 136).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_140 :
    ((r_smallB_20.drop 140).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_144 :
    ((r_smallB_20.drop 144).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_148 :
    ((r_smallB_20.drop 148).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_152 :
    ((r_smallB_20.drop 152).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_156 :
    ((r_smallB_20.drop 156).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_160 :
    ((r_smallB_20.drop 160).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_164 :
    ((r_smallB_20.drop 164).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_168 :
    ((r_smallB_20.drop 168).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_172 :
    ((r_smallB_20.drop 172).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_176 :
    ((r_smallB_20.drop 176).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_180 :
    ((r_smallB_20.drop 180).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_184 :
    ((r_smallB_20.drop 184).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_188 :
    ((r_smallB_20.drop 188).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_192 :
    ((r_smallB_20.drop 192).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_196 :
    ((r_smallB_20.drop 196).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel
theorem part_smallB_20_200 :
    ((r_smallB_20.drop 200).take 4).all (Taylor.Static.certify s_smallB_20.m) = true := by
  decide +kernel

theorem path_smallB_20 : r_smallB_20.all (Fast.certify s_smallB_20.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallB_20.drop 0).all (Taylor.Static.certify s_smallB_20.m) = true
  refine join part_smallB_20_000 ?_
  refine join part_smallB_20_004 ?_
  refine join part_smallB_20_008 ?_
  refine join part_smallB_20_012 ?_
  refine join part_smallB_20_016 ?_
  refine join part_smallB_20_020 ?_
  refine join part_smallB_20_024 ?_
  refine join part_smallB_20_028 ?_
  refine join part_smallB_20_032 ?_
  refine join part_smallB_20_036 ?_
  refine join part_smallB_20_040 ?_
  refine join part_smallB_20_044 ?_
  refine join part_smallB_20_048 ?_
  refine join part_smallB_20_052 ?_
  refine join part_smallB_20_056 ?_
  refine join part_smallB_20_060 ?_
  refine join part_smallB_20_064 ?_
  refine join part_smallB_20_068 ?_
  refine join part_smallB_20_072 ?_
  refine join part_smallB_20_076 ?_
  refine join part_smallB_20_080 ?_
  refine join part_smallB_20_084 ?_
  refine join part_smallB_20_088 ?_
  refine join part_smallB_20_092 ?_
  refine join part_smallB_20_096 ?_
  refine join part_smallB_20_100 ?_
  refine join part_smallB_20_104 ?_
  refine join part_smallB_20_108 ?_
  refine join part_smallB_20_112 ?_
  refine join part_smallB_20_116 ?_
  refine join part_smallB_20_120 ?_
  refine join part_smallB_20_124 ?_
  refine join part_smallB_20_128 ?_
  refine join part_smallB_20_132 ?_
  refine join part_smallB_20_136 ?_
  refine join part_smallB_20_140 ?_
  refine join part_smallB_20_144 ?_
  refine join part_smallB_20_148 ?_
  refine join part_smallB_20_152 ?_
  refine join part_smallB_20_156 ?_
  refine join part_smallB_20_160 ?_
  refine join part_smallB_20_164 ?_
  refine join part_smallB_20_168 ?_
  refine join part_smallB_20_172 ?_
  refine join part_smallB_20_176 ?_
  refine join part_smallB_20_180 ?_
  refine join part_smallB_20_184 ?_
  refine join part_smallB_20_188 ?_
  refine join part_smallB_20_192 ?_
  refine join part_smallB_20_196 ?_
  refine join part_smallB_20_200 ?_
  decide +kernel

end Rotor.Cert.Log
