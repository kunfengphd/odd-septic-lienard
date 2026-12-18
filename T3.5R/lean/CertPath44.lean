import TaylorStaticEq
import CertBlock06

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallA_28_000 :
    ((r_smallA_28.drop 0).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_004 :
    ((r_smallA_28.drop 4).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_008 :
    ((r_smallA_28.drop 8).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_012 :
    ((r_smallA_28.drop 12).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_016 :
    ((r_smallA_28.drop 16).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_020 :
    ((r_smallA_28.drop 20).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_024 :
    ((r_smallA_28.drop 24).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_028 :
    ((r_smallA_28.drop 28).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_032 :
    ((r_smallA_28.drop 32).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_036 :
    ((r_smallA_28.drop 36).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_040 :
    ((r_smallA_28.drop 40).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_044 :
    ((r_smallA_28.drop 44).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_048 :
    ((r_smallA_28.drop 48).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_052 :
    ((r_smallA_28.drop 52).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_056 :
    ((r_smallA_28.drop 56).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_060 :
    ((r_smallA_28.drop 60).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_064 :
    ((r_smallA_28.drop 64).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_068 :
    ((r_smallA_28.drop 68).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_072 :
    ((r_smallA_28.drop 72).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_076 :
    ((r_smallA_28.drop 76).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_080 :
    ((r_smallA_28.drop 80).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_084 :
    ((r_smallA_28.drop 84).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_088 :
    ((r_smallA_28.drop 88).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_092 :
    ((r_smallA_28.drop 92).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_096 :
    ((r_smallA_28.drop 96).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_100 :
    ((r_smallA_28.drop 100).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_104 :
    ((r_smallA_28.drop 104).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_108 :
    ((r_smallA_28.drop 108).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_112 :
    ((r_smallA_28.drop 112).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_116 :
    ((r_smallA_28.drop 116).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_120 :
    ((r_smallA_28.drop 120).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_124 :
    ((r_smallA_28.drop 124).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_128 :
    ((r_smallA_28.drop 128).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_132 :
    ((r_smallA_28.drop 132).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_136 :
    ((r_smallA_28.drop 136).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_140 :
    ((r_smallA_28.drop 140).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_144 :
    ((r_smallA_28.drop 144).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_148 :
    ((r_smallA_28.drop 148).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_152 :
    ((r_smallA_28.drop 152).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_156 :
    ((r_smallA_28.drop 156).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_160 :
    ((r_smallA_28.drop 160).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_164 :
    ((r_smallA_28.drop 164).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_168 :
    ((r_smallA_28.drop 168).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_172 :
    ((r_smallA_28.drop 172).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_176 :
    ((r_smallA_28.drop 176).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_180 :
    ((r_smallA_28.drop 180).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_184 :
    ((r_smallA_28.drop 184).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_188 :
    ((r_smallA_28.drop 188).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_192 :
    ((r_smallA_28.drop 192).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_196 :
    ((r_smallA_28.drop 196).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel
theorem part_smallA_28_200 :
    ((r_smallA_28.drop 200).take 4).all (Taylor.Static.certify s_smallA_28.m) = true := by
  decide +kernel

theorem path_smallA_28 : r_smallA_28.all (Fast.certify s_smallA_28.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_28.drop 0).all (Taylor.Static.certify s_smallA_28.m) = true
  refine join part_smallA_28_000 ?_
  refine join part_smallA_28_004 ?_
  refine join part_smallA_28_008 ?_
  refine join part_smallA_28_012 ?_
  refine join part_smallA_28_016 ?_
  refine join part_smallA_28_020 ?_
  refine join part_smallA_28_024 ?_
  refine join part_smallA_28_028 ?_
  refine join part_smallA_28_032 ?_
  refine join part_smallA_28_036 ?_
  refine join part_smallA_28_040 ?_
  refine join part_smallA_28_044 ?_
  refine join part_smallA_28_048 ?_
  refine join part_smallA_28_052 ?_
  refine join part_smallA_28_056 ?_
  refine join part_smallA_28_060 ?_
  refine join part_smallA_28_064 ?_
  refine join part_smallA_28_068 ?_
  refine join part_smallA_28_072 ?_
  refine join part_smallA_28_076 ?_
  refine join part_smallA_28_080 ?_
  refine join part_smallA_28_084 ?_
  refine join part_smallA_28_088 ?_
  refine join part_smallA_28_092 ?_
  refine join part_smallA_28_096 ?_
  refine join part_smallA_28_100 ?_
  refine join part_smallA_28_104 ?_
  refine join part_smallA_28_108 ?_
  refine join part_smallA_28_112 ?_
  refine join part_smallA_28_116 ?_
  refine join part_smallA_28_120 ?_
  refine join part_smallA_28_124 ?_
  refine join part_smallA_28_128 ?_
  refine join part_smallA_28_132 ?_
  refine join part_smallA_28_136 ?_
  refine join part_smallA_28_140 ?_
  refine join part_smallA_28_144 ?_
  refine join part_smallA_28_148 ?_
  refine join part_smallA_28_152 ?_
  refine join part_smallA_28_156 ?_
  refine join part_smallA_28_160 ?_
  refine join part_smallA_28_164 ?_
  refine join part_smallA_28_168 ?_
  refine join part_smallA_28_172 ?_
  refine join part_smallA_28_176 ?_
  refine join part_smallA_28_180 ?_
  refine join part_smallA_28_184 ?_
  refine join part_smallA_28_188 ?_
  refine join part_smallA_28_192 ?_
  refine join part_smallA_28_196 ?_
  refine join part_smallA_28_200 ?_
  decide +kernel

end Rotor.Cert.Log
