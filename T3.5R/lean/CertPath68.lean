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

theorem part_smallB_17_000 :
    ((r_smallB_17.drop 0).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_004 :
    ((r_smallB_17.drop 4).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_008 :
    ((r_smallB_17.drop 8).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_012 :
    ((r_smallB_17.drop 12).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_016 :
    ((r_smallB_17.drop 16).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_020 :
    ((r_smallB_17.drop 20).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_024 :
    ((r_smallB_17.drop 24).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_028 :
    ((r_smallB_17.drop 28).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_032 :
    ((r_smallB_17.drop 32).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_036 :
    ((r_smallB_17.drop 36).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_040 :
    ((r_smallB_17.drop 40).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_044 :
    ((r_smallB_17.drop 44).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_048 :
    ((r_smallB_17.drop 48).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_052 :
    ((r_smallB_17.drop 52).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_056 :
    ((r_smallB_17.drop 56).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_060 :
    ((r_smallB_17.drop 60).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_064 :
    ((r_smallB_17.drop 64).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_068 :
    ((r_smallB_17.drop 68).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_072 :
    ((r_smallB_17.drop 72).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_076 :
    ((r_smallB_17.drop 76).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_080 :
    ((r_smallB_17.drop 80).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_084 :
    ((r_smallB_17.drop 84).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_088 :
    ((r_smallB_17.drop 88).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_092 :
    ((r_smallB_17.drop 92).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_096 :
    ((r_smallB_17.drop 96).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_100 :
    ((r_smallB_17.drop 100).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_104 :
    ((r_smallB_17.drop 104).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_108 :
    ((r_smallB_17.drop 108).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_112 :
    ((r_smallB_17.drop 112).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_116 :
    ((r_smallB_17.drop 116).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_120 :
    ((r_smallB_17.drop 120).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_124 :
    ((r_smallB_17.drop 124).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_128 :
    ((r_smallB_17.drop 128).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_132 :
    ((r_smallB_17.drop 132).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_136 :
    ((r_smallB_17.drop 136).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_140 :
    ((r_smallB_17.drop 140).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_144 :
    ((r_smallB_17.drop 144).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_148 :
    ((r_smallB_17.drop 148).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_152 :
    ((r_smallB_17.drop 152).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_156 :
    ((r_smallB_17.drop 156).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_160 :
    ((r_smallB_17.drop 160).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_164 :
    ((r_smallB_17.drop 164).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_168 :
    ((r_smallB_17.drop 168).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_172 :
    ((r_smallB_17.drop 172).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_176 :
    ((r_smallB_17.drop 176).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_180 :
    ((r_smallB_17.drop 180).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_184 :
    ((r_smallB_17.drop 184).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_188 :
    ((r_smallB_17.drop 188).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_192 :
    ((r_smallB_17.drop 192).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_196 :
    ((r_smallB_17.drop 196).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel
theorem part_smallB_17_200 :
    ((r_smallB_17.drop 200).take 4).all (Taylor.Static.certify s_smallB_17.m) = true := by
  decide +kernel

theorem path_smallB_17 : r_smallB_17.all (Fast.certify s_smallB_17.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallB_17.drop 0).all (Taylor.Static.certify s_smallB_17.m) = true
  refine join part_smallB_17_000 ?_
  refine join part_smallB_17_004 ?_
  refine join part_smallB_17_008 ?_
  refine join part_smallB_17_012 ?_
  refine join part_smallB_17_016 ?_
  refine join part_smallB_17_020 ?_
  refine join part_smallB_17_024 ?_
  refine join part_smallB_17_028 ?_
  refine join part_smallB_17_032 ?_
  refine join part_smallB_17_036 ?_
  refine join part_smallB_17_040 ?_
  refine join part_smallB_17_044 ?_
  refine join part_smallB_17_048 ?_
  refine join part_smallB_17_052 ?_
  refine join part_smallB_17_056 ?_
  refine join part_smallB_17_060 ?_
  refine join part_smallB_17_064 ?_
  refine join part_smallB_17_068 ?_
  refine join part_smallB_17_072 ?_
  refine join part_smallB_17_076 ?_
  refine join part_smallB_17_080 ?_
  refine join part_smallB_17_084 ?_
  refine join part_smallB_17_088 ?_
  refine join part_smallB_17_092 ?_
  refine join part_smallB_17_096 ?_
  refine join part_smallB_17_100 ?_
  refine join part_smallB_17_104 ?_
  refine join part_smallB_17_108 ?_
  refine join part_smallB_17_112 ?_
  refine join part_smallB_17_116 ?_
  refine join part_smallB_17_120 ?_
  refine join part_smallB_17_124 ?_
  refine join part_smallB_17_128 ?_
  refine join part_smallB_17_132 ?_
  refine join part_smallB_17_136 ?_
  refine join part_smallB_17_140 ?_
  refine join part_smallB_17_144 ?_
  refine join part_smallB_17_148 ?_
  refine join part_smallB_17_152 ?_
  refine join part_smallB_17_156 ?_
  refine join part_smallB_17_160 ?_
  refine join part_smallB_17_164 ?_
  refine join part_smallB_17_168 ?_
  refine join part_smallB_17_172 ?_
  refine join part_smallB_17_176 ?_
  refine join part_smallB_17_180 ?_
  refine join part_smallB_17_184 ?_
  refine join part_smallB_17_188 ?_
  refine join part_smallB_17_192 ?_
  refine join part_smallB_17_196 ?_
  refine join part_smallB_17_200 ?_
  decide +kernel

end Rotor.Cert.Log
