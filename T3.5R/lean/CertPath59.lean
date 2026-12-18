import TaylorStaticEq
import CertBlock08

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallB_08_000 :
    ((r_smallB_08.drop 0).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_004 :
    ((r_smallB_08.drop 4).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_008 :
    ((r_smallB_08.drop 8).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_012 :
    ((r_smallB_08.drop 12).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_016 :
    ((r_smallB_08.drop 16).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_020 :
    ((r_smallB_08.drop 20).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_024 :
    ((r_smallB_08.drop 24).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_028 :
    ((r_smallB_08.drop 28).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_032 :
    ((r_smallB_08.drop 32).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_036 :
    ((r_smallB_08.drop 36).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_040 :
    ((r_smallB_08.drop 40).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_044 :
    ((r_smallB_08.drop 44).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_048 :
    ((r_smallB_08.drop 48).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_052 :
    ((r_smallB_08.drop 52).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_056 :
    ((r_smallB_08.drop 56).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_060 :
    ((r_smallB_08.drop 60).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_064 :
    ((r_smallB_08.drop 64).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_068 :
    ((r_smallB_08.drop 68).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_072 :
    ((r_smallB_08.drop 72).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_076 :
    ((r_smallB_08.drop 76).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_080 :
    ((r_smallB_08.drop 80).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_084 :
    ((r_smallB_08.drop 84).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_088 :
    ((r_smallB_08.drop 88).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_092 :
    ((r_smallB_08.drop 92).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_096 :
    ((r_smallB_08.drop 96).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_100 :
    ((r_smallB_08.drop 100).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_104 :
    ((r_smallB_08.drop 104).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_108 :
    ((r_smallB_08.drop 108).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_112 :
    ((r_smallB_08.drop 112).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_116 :
    ((r_smallB_08.drop 116).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_120 :
    ((r_smallB_08.drop 120).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_124 :
    ((r_smallB_08.drop 124).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_128 :
    ((r_smallB_08.drop 128).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_132 :
    ((r_smallB_08.drop 132).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_136 :
    ((r_smallB_08.drop 136).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_140 :
    ((r_smallB_08.drop 140).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_144 :
    ((r_smallB_08.drop 144).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_148 :
    ((r_smallB_08.drop 148).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_152 :
    ((r_smallB_08.drop 152).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_156 :
    ((r_smallB_08.drop 156).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_160 :
    ((r_smallB_08.drop 160).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_164 :
    ((r_smallB_08.drop 164).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_168 :
    ((r_smallB_08.drop 168).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_172 :
    ((r_smallB_08.drop 172).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_176 :
    ((r_smallB_08.drop 176).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_180 :
    ((r_smallB_08.drop 180).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_184 :
    ((r_smallB_08.drop 184).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_188 :
    ((r_smallB_08.drop 188).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_192 :
    ((r_smallB_08.drop 192).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_196 :
    ((r_smallB_08.drop 196).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel
theorem part_smallB_08_200 :
    ((r_smallB_08.drop 200).take 4).all (Taylor.Static.certify s_smallB_08.m) = true := by
  decide +kernel

theorem path_smallB_08 : r_smallB_08.all (Fast.certify s_smallB_08.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallB_08.drop 0).all (Taylor.Static.certify s_smallB_08.m) = true
  refine join part_smallB_08_000 ?_
  refine join part_smallB_08_004 ?_
  refine join part_smallB_08_008 ?_
  refine join part_smallB_08_012 ?_
  refine join part_smallB_08_016 ?_
  refine join part_smallB_08_020 ?_
  refine join part_smallB_08_024 ?_
  refine join part_smallB_08_028 ?_
  refine join part_smallB_08_032 ?_
  refine join part_smallB_08_036 ?_
  refine join part_smallB_08_040 ?_
  refine join part_smallB_08_044 ?_
  refine join part_smallB_08_048 ?_
  refine join part_smallB_08_052 ?_
  refine join part_smallB_08_056 ?_
  refine join part_smallB_08_060 ?_
  refine join part_smallB_08_064 ?_
  refine join part_smallB_08_068 ?_
  refine join part_smallB_08_072 ?_
  refine join part_smallB_08_076 ?_
  refine join part_smallB_08_080 ?_
  refine join part_smallB_08_084 ?_
  refine join part_smallB_08_088 ?_
  refine join part_smallB_08_092 ?_
  refine join part_smallB_08_096 ?_
  refine join part_smallB_08_100 ?_
  refine join part_smallB_08_104 ?_
  refine join part_smallB_08_108 ?_
  refine join part_smallB_08_112 ?_
  refine join part_smallB_08_116 ?_
  refine join part_smallB_08_120 ?_
  refine join part_smallB_08_124 ?_
  refine join part_smallB_08_128 ?_
  refine join part_smallB_08_132 ?_
  refine join part_smallB_08_136 ?_
  refine join part_smallB_08_140 ?_
  refine join part_smallB_08_144 ?_
  refine join part_smallB_08_148 ?_
  refine join part_smallB_08_152 ?_
  refine join part_smallB_08_156 ?_
  refine join part_smallB_08_160 ?_
  refine join part_smallB_08_164 ?_
  refine join part_smallB_08_168 ?_
  refine join part_smallB_08_172 ?_
  refine join part_smallB_08_176 ?_
  refine join part_smallB_08_180 ?_
  refine join part_smallB_08_184 ?_
  refine join part_smallB_08_188 ?_
  refine join part_smallB_08_192 ?_
  refine join part_smallB_08_196 ?_
  refine join part_smallB_08_200 ?_
  decide +kernel

end Rotor.Cert.Log
