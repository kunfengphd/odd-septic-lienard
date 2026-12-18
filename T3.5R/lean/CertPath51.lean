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

theorem part_smallA_35_000 :
    ((r_smallA_35.drop 0).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_004 :
    ((r_smallA_35.drop 4).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_008 :
    ((r_smallA_35.drop 8).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_012 :
    ((r_smallA_35.drop 12).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_016 :
    ((r_smallA_35.drop 16).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_020 :
    ((r_smallA_35.drop 20).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_024 :
    ((r_smallA_35.drop 24).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_028 :
    ((r_smallA_35.drop 28).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_032 :
    ((r_smallA_35.drop 32).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_036 :
    ((r_smallA_35.drop 36).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_040 :
    ((r_smallA_35.drop 40).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_044 :
    ((r_smallA_35.drop 44).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_048 :
    ((r_smallA_35.drop 48).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_052 :
    ((r_smallA_35.drop 52).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_056 :
    ((r_smallA_35.drop 56).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_060 :
    ((r_smallA_35.drop 60).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_064 :
    ((r_smallA_35.drop 64).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_068 :
    ((r_smallA_35.drop 68).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_072 :
    ((r_smallA_35.drop 72).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_076 :
    ((r_smallA_35.drop 76).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_080 :
    ((r_smallA_35.drop 80).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_084 :
    ((r_smallA_35.drop 84).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_088 :
    ((r_smallA_35.drop 88).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_092 :
    ((r_smallA_35.drop 92).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_096 :
    ((r_smallA_35.drop 96).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_100 :
    ((r_smallA_35.drop 100).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_104 :
    ((r_smallA_35.drop 104).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_108 :
    ((r_smallA_35.drop 108).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_112 :
    ((r_smallA_35.drop 112).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_116 :
    ((r_smallA_35.drop 116).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_120 :
    ((r_smallA_35.drop 120).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_124 :
    ((r_smallA_35.drop 124).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_128 :
    ((r_smallA_35.drop 128).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_132 :
    ((r_smallA_35.drop 132).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_136 :
    ((r_smallA_35.drop 136).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_140 :
    ((r_smallA_35.drop 140).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_144 :
    ((r_smallA_35.drop 144).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_148 :
    ((r_smallA_35.drop 148).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_152 :
    ((r_smallA_35.drop 152).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_156 :
    ((r_smallA_35.drop 156).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_160 :
    ((r_smallA_35.drop 160).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_164 :
    ((r_smallA_35.drop 164).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_168 :
    ((r_smallA_35.drop 168).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_172 :
    ((r_smallA_35.drop 172).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_176 :
    ((r_smallA_35.drop 176).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_180 :
    ((r_smallA_35.drop 180).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_184 :
    ((r_smallA_35.drop 184).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_188 :
    ((r_smallA_35.drop 188).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_192 :
    ((r_smallA_35.drop 192).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_196 :
    ((r_smallA_35.drop 196).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel
theorem part_smallA_35_200 :
    ((r_smallA_35.drop 200).take 4).all (Taylor.Static.certify s_smallA_35.m) = true := by
  decide +kernel

theorem path_smallA_35 : r_smallA_35.all (Fast.certify s_smallA_35.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_35.drop 0).all (Taylor.Static.certify s_smallA_35.m) = true
  refine join part_smallA_35_000 ?_
  refine join part_smallA_35_004 ?_
  refine join part_smallA_35_008 ?_
  refine join part_smallA_35_012 ?_
  refine join part_smallA_35_016 ?_
  refine join part_smallA_35_020 ?_
  refine join part_smallA_35_024 ?_
  refine join part_smallA_35_028 ?_
  refine join part_smallA_35_032 ?_
  refine join part_smallA_35_036 ?_
  refine join part_smallA_35_040 ?_
  refine join part_smallA_35_044 ?_
  refine join part_smallA_35_048 ?_
  refine join part_smallA_35_052 ?_
  refine join part_smallA_35_056 ?_
  refine join part_smallA_35_060 ?_
  refine join part_smallA_35_064 ?_
  refine join part_smallA_35_068 ?_
  refine join part_smallA_35_072 ?_
  refine join part_smallA_35_076 ?_
  refine join part_smallA_35_080 ?_
  refine join part_smallA_35_084 ?_
  refine join part_smallA_35_088 ?_
  refine join part_smallA_35_092 ?_
  refine join part_smallA_35_096 ?_
  refine join part_smallA_35_100 ?_
  refine join part_smallA_35_104 ?_
  refine join part_smallA_35_108 ?_
  refine join part_smallA_35_112 ?_
  refine join part_smallA_35_116 ?_
  refine join part_smallA_35_120 ?_
  refine join part_smallA_35_124 ?_
  refine join part_smallA_35_128 ?_
  refine join part_smallA_35_132 ?_
  refine join part_smallA_35_136 ?_
  refine join part_smallA_35_140 ?_
  refine join part_smallA_35_144 ?_
  refine join part_smallA_35_148 ?_
  refine join part_smallA_35_152 ?_
  refine join part_smallA_35_156 ?_
  refine join part_smallA_35_160 ?_
  refine join part_smallA_35_164 ?_
  refine join part_smallA_35_168 ?_
  refine join part_smallA_35_172 ?_
  refine join part_smallA_35_176 ?_
  refine join part_smallA_35_180 ?_
  refine join part_smallA_35_184 ?_
  refine join part_smallA_35_188 ?_
  refine join part_smallA_35_192 ?_
  refine join part_smallA_35_196 ?_
  refine join part_smallA_35_200 ?_
  decide +kernel

end Rotor.Cert.Log
