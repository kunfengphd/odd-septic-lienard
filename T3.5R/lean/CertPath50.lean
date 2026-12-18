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

theorem part_smallA_34_000 :
    ((r_smallA_34.drop 0).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_004 :
    ((r_smallA_34.drop 4).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_008 :
    ((r_smallA_34.drop 8).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_012 :
    ((r_smallA_34.drop 12).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_016 :
    ((r_smallA_34.drop 16).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_020 :
    ((r_smallA_34.drop 20).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_024 :
    ((r_smallA_34.drop 24).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_028 :
    ((r_smallA_34.drop 28).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_032 :
    ((r_smallA_34.drop 32).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_036 :
    ((r_smallA_34.drop 36).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_040 :
    ((r_smallA_34.drop 40).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_044 :
    ((r_smallA_34.drop 44).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_048 :
    ((r_smallA_34.drop 48).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_052 :
    ((r_smallA_34.drop 52).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_056 :
    ((r_smallA_34.drop 56).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_060 :
    ((r_smallA_34.drop 60).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_064 :
    ((r_smallA_34.drop 64).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_068 :
    ((r_smallA_34.drop 68).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_072 :
    ((r_smallA_34.drop 72).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_076 :
    ((r_smallA_34.drop 76).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_080 :
    ((r_smallA_34.drop 80).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_084 :
    ((r_smallA_34.drop 84).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_088 :
    ((r_smallA_34.drop 88).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_092 :
    ((r_smallA_34.drop 92).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_096 :
    ((r_smallA_34.drop 96).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_100 :
    ((r_smallA_34.drop 100).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_104 :
    ((r_smallA_34.drop 104).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_108 :
    ((r_smallA_34.drop 108).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_112 :
    ((r_smallA_34.drop 112).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_116 :
    ((r_smallA_34.drop 116).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_120 :
    ((r_smallA_34.drop 120).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_124 :
    ((r_smallA_34.drop 124).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_128 :
    ((r_smallA_34.drop 128).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_132 :
    ((r_smallA_34.drop 132).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_136 :
    ((r_smallA_34.drop 136).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_140 :
    ((r_smallA_34.drop 140).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_144 :
    ((r_smallA_34.drop 144).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_148 :
    ((r_smallA_34.drop 148).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_152 :
    ((r_smallA_34.drop 152).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_156 :
    ((r_smallA_34.drop 156).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_160 :
    ((r_smallA_34.drop 160).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_164 :
    ((r_smallA_34.drop 164).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_168 :
    ((r_smallA_34.drop 168).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_172 :
    ((r_smallA_34.drop 172).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_176 :
    ((r_smallA_34.drop 176).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_180 :
    ((r_smallA_34.drop 180).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_184 :
    ((r_smallA_34.drop 184).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_188 :
    ((r_smallA_34.drop 188).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_192 :
    ((r_smallA_34.drop 192).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_196 :
    ((r_smallA_34.drop 196).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel
theorem part_smallA_34_200 :
    ((r_smallA_34.drop 200).take 4).all (Taylor.Static.certify s_smallA_34.m) = true := by
  decide +kernel

theorem path_smallA_34 : r_smallA_34.all (Fast.certify s_smallA_34.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_34.drop 0).all (Taylor.Static.certify s_smallA_34.m) = true
  refine join part_smallA_34_000 ?_
  refine join part_smallA_34_004 ?_
  refine join part_smallA_34_008 ?_
  refine join part_smallA_34_012 ?_
  refine join part_smallA_34_016 ?_
  refine join part_smallA_34_020 ?_
  refine join part_smallA_34_024 ?_
  refine join part_smallA_34_028 ?_
  refine join part_smallA_34_032 ?_
  refine join part_smallA_34_036 ?_
  refine join part_smallA_34_040 ?_
  refine join part_smallA_34_044 ?_
  refine join part_smallA_34_048 ?_
  refine join part_smallA_34_052 ?_
  refine join part_smallA_34_056 ?_
  refine join part_smallA_34_060 ?_
  refine join part_smallA_34_064 ?_
  refine join part_smallA_34_068 ?_
  refine join part_smallA_34_072 ?_
  refine join part_smallA_34_076 ?_
  refine join part_smallA_34_080 ?_
  refine join part_smallA_34_084 ?_
  refine join part_smallA_34_088 ?_
  refine join part_smallA_34_092 ?_
  refine join part_smallA_34_096 ?_
  refine join part_smallA_34_100 ?_
  refine join part_smallA_34_104 ?_
  refine join part_smallA_34_108 ?_
  refine join part_smallA_34_112 ?_
  refine join part_smallA_34_116 ?_
  refine join part_smallA_34_120 ?_
  refine join part_smallA_34_124 ?_
  refine join part_smallA_34_128 ?_
  refine join part_smallA_34_132 ?_
  refine join part_smallA_34_136 ?_
  refine join part_smallA_34_140 ?_
  refine join part_smallA_34_144 ?_
  refine join part_smallA_34_148 ?_
  refine join part_smallA_34_152 ?_
  refine join part_smallA_34_156 ?_
  refine join part_smallA_34_160 ?_
  refine join part_smallA_34_164 ?_
  refine join part_smallA_34_168 ?_
  refine join part_smallA_34_172 ?_
  refine join part_smallA_34_176 ?_
  refine join part_smallA_34_180 ?_
  refine join part_smallA_34_184 ?_
  refine join part_smallA_34_188 ?_
  refine join part_smallA_34_192 ?_
  refine join part_smallA_34_196 ?_
  refine join part_smallA_34_200 ?_
  decide +kernel

end Rotor.Cert.Log
