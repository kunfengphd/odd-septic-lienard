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

theorem part_smallB_05_000 :
    ((r_smallB_05.drop 0).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_004 :
    ((r_smallB_05.drop 4).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_008 :
    ((r_smallB_05.drop 8).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_012 :
    ((r_smallB_05.drop 12).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_016 :
    ((r_smallB_05.drop 16).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_020 :
    ((r_smallB_05.drop 20).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_024 :
    ((r_smallB_05.drop 24).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_028 :
    ((r_smallB_05.drop 28).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_032 :
    ((r_smallB_05.drop 32).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_036 :
    ((r_smallB_05.drop 36).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_040 :
    ((r_smallB_05.drop 40).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_044 :
    ((r_smallB_05.drop 44).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_048 :
    ((r_smallB_05.drop 48).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_052 :
    ((r_smallB_05.drop 52).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_056 :
    ((r_smallB_05.drop 56).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_060 :
    ((r_smallB_05.drop 60).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_064 :
    ((r_smallB_05.drop 64).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_068 :
    ((r_smallB_05.drop 68).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_072 :
    ((r_smallB_05.drop 72).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_076 :
    ((r_smallB_05.drop 76).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_080 :
    ((r_smallB_05.drop 80).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_084 :
    ((r_smallB_05.drop 84).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_088 :
    ((r_smallB_05.drop 88).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_092 :
    ((r_smallB_05.drop 92).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_096 :
    ((r_smallB_05.drop 96).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_100 :
    ((r_smallB_05.drop 100).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_104 :
    ((r_smallB_05.drop 104).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_108 :
    ((r_smallB_05.drop 108).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_112 :
    ((r_smallB_05.drop 112).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_116 :
    ((r_smallB_05.drop 116).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_120 :
    ((r_smallB_05.drop 120).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_124 :
    ((r_smallB_05.drop 124).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_128 :
    ((r_smallB_05.drop 128).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_132 :
    ((r_smallB_05.drop 132).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_136 :
    ((r_smallB_05.drop 136).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_140 :
    ((r_smallB_05.drop 140).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_144 :
    ((r_smallB_05.drop 144).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_148 :
    ((r_smallB_05.drop 148).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_152 :
    ((r_smallB_05.drop 152).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_156 :
    ((r_smallB_05.drop 156).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_160 :
    ((r_smallB_05.drop 160).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_164 :
    ((r_smallB_05.drop 164).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_168 :
    ((r_smallB_05.drop 168).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_172 :
    ((r_smallB_05.drop 172).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_176 :
    ((r_smallB_05.drop 176).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_180 :
    ((r_smallB_05.drop 180).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_184 :
    ((r_smallB_05.drop 184).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_188 :
    ((r_smallB_05.drop 188).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_192 :
    ((r_smallB_05.drop 192).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_196 :
    ((r_smallB_05.drop 196).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel
theorem part_smallB_05_200 :
    ((r_smallB_05.drop 200).take 4).all (Taylor.Static.certify s_smallB_05.m) = true := by
  decide +kernel

theorem path_smallB_05 : r_smallB_05.all (Fast.certify s_smallB_05.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallB_05.drop 0).all (Taylor.Static.certify s_smallB_05.m) = true
  refine join part_smallB_05_000 ?_
  refine join part_smallB_05_004 ?_
  refine join part_smallB_05_008 ?_
  refine join part_smallB_05_012 ?_
  refine join part_smallB_05_016 ?_
  refine join part_smallB_05_020 ?_
  refine join part_smallB_05_024 ?_
  refine join part_smallB_05_028 ?_
  refine join part_smallB_05_032 ?_
  refine join part_smallB_05_036 ?_
  refine join part_smallB_05_040 ?_
  refine join part_smallB_05_044 ?_
  refine join part_smallB_05_048 ?_
  refine join part_smallB_05_052 ?_
  refine join part_smallB_05_056 ?_
  refine join part_smallB_05_060 ?_
  refine join part_smallB_05_064 ?_
  refine join part_smallB_05_068 ?_
  refine join part_smallB_05_072 ?_
  refine join part_smallB_05_076 ?_
  refine join part_smallB_05_080 ?_
  refine join part_smallB_05_084 ?_
  refine join part_smallB_05_088 ?_
  refine join part_smallB_05_092 ?_
  refine join part_smallB_05_096 ?_
  refine join part_smallB_05_100 ?_
  refine join part_smallB_05_104 ?_
  refine join part_smallB_05_108 ?_
  refine join part_smallB_05_112 ?_
  refine join part_smallB_05_116 ?_
  refine join part_smallB_05_120 ?_
  refine join part_smallB_05_124 ?_
  refine join part_smallB_05_128 ?_
  refine join part_smallB_05_132 ?_
  refine join part_smallB_05_136 ?_
  refine join part_smallB_05_140 ?_
  refine join part_smallB_05_144 ?_
  refine join part_smallB_05_148 ?_
  refine join part_smallB_05_152 ?_
  refine join part_smallB_05_156 ?_
  refine join part_smallB_05_160 ?_
  refine join part_smallB_05_164 ?_
  refine join part_smallB_05_168 ?_
  refine join part_smallB_05_172 ?_
  refine join part_smallB_05_176 ?_
  refine join part_smallB_05_180 ?_
  refine join part_smallB_05_184 ?_
  refine join part_smallB_05_188 ?_
  refine join part_smallB_05_192 ?_
  refine join part_smallB_05_196 ?_
  refine join part_smallB_05_200 ?_
  decide +kernel

end Rotor.Cert.Log
