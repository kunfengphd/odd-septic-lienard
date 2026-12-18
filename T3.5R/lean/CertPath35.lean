import TaylorStaticEq
import CertBlock05

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 4).all f = true)
    (t : (l.drop (k+4)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 4 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallA_19_000 :
    ((r_smallA_19.drop 0).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_004 :
    ((r_smallA_19.drop 4).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_008 :
    ((r_smallA_19.drop 8).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_012 :
    ((r_smallA_19.drop 12).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_016 :
    ((r_smallA_19.drop 16).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_020 :
    ((r_smallA_19.drop 20).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_024 :
    ((r_smallA_19.drop 24).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_028 :
    ((r_smallA_19.drop 28).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_032 :
    ((r_smallA_19.drop 32).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_036 :
    ((r_smallA_19.drop 36).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_040 :
    ((r_smallA_19.drop 40).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_044 :
    ((r_smallA_19.drop 44).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_048 :
    ((r_smallA_19.drop 48).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_052 :
    ((r_smallA_19.drop 52).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_056 :
    ((r_smallA_19.drop 56).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_060 :
    ((r_smallA_19.drop 60).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_064 :
    ((r_smallA_19.drop 64).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_068 :
    ((r_smallA_19.drop 68).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_072 :
    ((r_smallA_19.drop 72).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_076 :
    ((r_smallA_19.drop 76).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_080 :
    ((r_smallA_19.drop 80).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_084 :
    ((r_smallA_19.drop 84).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_088 :
    ((r_smallA_19.drop 88).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_092 :
    ((r_smallA_19.drop 92).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_096 :
    ((r_smallA_19.drop 96).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_100 :
    ((r_smallA_19.drop 100).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_104 :
    ((r_smallA_19.drop 104).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_108 :
    ((r_smallA_19.drop 108).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_112 :
    ((r_smallA_19.drop 112).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_116 :
    ((r_smallA_19.drop 116).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_120 :
    ((r_smallA_19.drop 120).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_124 :
    ((r_smallA_19.drop 124).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_128 :
    ((r_smallA_19.drop 128).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_132 :
    ((r_smallA_19.drop 132).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_136 :
    ((r_smallA_19.drop 136).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_140 :
    ((r_smallA_19.drop 140).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_144 :
    ((r_smallA_19.drop 144).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_148 :
    ((r_smallA_19.drop 148).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_152 :
    ((r_smallA_19.drop 152).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_156 :
    ((r_smallA_19.drop 156).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_160 :
    ((r_smallA_19.drop 160).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_164 :
    ((r_smallA_19.drop 164).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_168 :
    ((r_smallA_19.drop 168).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_172 :
    ((r_smallA_19.drop 172).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_176 :
    ((r_smallA_19.drop 176).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_180 :
    ((r_smallA_19.drop 180).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_184 :
    ((r_smallA_19.drop 184).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_188 :
    ((r_smallA_19.drop 188).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_192 :
    ((r_smallA_19.drop 192).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_196 :
    ((r_smallA_19.drop 196).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel
theorem part_smallA_19_200 :
    ((r_smallA_19.drop 200).take 4).all (Taylor.Static.certify s_smallA_19.m) = true := by
  decide +kernel

theorem path_smallA_19 : r_smallA_19.all (Fast.certify s_smallA_19.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_19.drop 0).all (Taylor.Static.certify s_smallA_19.m) = true
  refine join part_smallA_19_000 ?_
  refine join part_smallA_19_004 ?_
  refine join part_smallA_19_008 ?_
  refine join part_smallA_19_012 ?_
  refine join part_smallA_19_016 ?_
  refine join part_smallA_19_020 ?_
  refine join part_smallA_19_024 ?_
  refine join part_smallA_19_028 ?_
  refine join part_smallA_19_032 ?_
  refine join part_smallA_19_036 ?_
  refine join part_smallA_19_040 ?_
  refine join part_smallA_19_044 ?_
  refine join part_smallA_19_048 ?_
  refine join part_smallA_19_052 ?_
  refine join part_smallA_19_056 ?_
  refine join part_smallA_19_060 ?_
  refine join part_smallA_19_064 ?_
  refine join part_smallA_19_068 ?_
  refine join part_smallA_19_072 ?_
  refine join part_smallA_19_076 ?_
  refine join part_smallA_19_080 ?_
  refine join part_smallA_19_084 ?_
  refine join part_smallA_19_088 ?_
  refine join part_smallA_19_092 ?_
  refine join part_smallA_19_096 ?_
  refine join part_smallA_19_100 ?_
  refine join part_smallA_19_104 ?_
  refine join part_smallA_19_108 ?_
  refine join part_smallA_19_112 ?_
  refine join part_smallA_19_116 ?_
  refine join part_smallA_19_120 ?_
  refine join part_smallA_19_124 ?_
  refine join part_smallA_19_128 ?_
  refine join part_smallA_19_132 ?_
  refine join part_smallA_19_136 ?_
  refine join part_smallA_19_140 ?_
  refine join part_smallA_19_144 ?_
  refine join part_smallA_19_148 ?_
  refine join part_smallA_19_152 ?_
  refine join part_smallA_19_156 ?_
  refine join part_smallA_19_160 ?_
  refine join part_smallA_19_164 ?_
  refine join part_smallA_19_168 ?_
  refine join part_smallA_19_172 ?_
  refine join part_smallA_19_176 ?_
  refine join part_smallA_19_180 ?_
  refine join part_smallA_19_184 ?_
  refine join part_smallA_19_188 ?_
  refine join part_smallA_19_192 ?_
  refine join part_smallA_19_196 ?_
  refine join part_smallA_19_200 ?_
  decide +kernel

end Rotor.Cert.Log
