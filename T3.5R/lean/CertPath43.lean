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

theorem part_smallA_27_000 :
    ((r_smallA_27.drop 0).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_004 :
    ((r_smallA_27.drop 4).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_008 :
    ((r_smallA_27.drop 8).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_012 :
    ((r_smallA_27.drop 12).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_016 :
    ((r_smallA_27.drop 16).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_020 :
    ((r_smallA_27.drop 20).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_024 :
    ((r_smallA_27.drop 24).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_028 :
    ((r_smallA_27.drop 28).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_032 :
    ((r_smallA_27.drop 32).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_036 :
    ((r_smallA_27.drop 36).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_040 :
    ((r_smallA_27.drop 40).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_044 :
    ((r_smallA_27.drop 44).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_048 :
    ((r_smallA_27.drop 48).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_052 :
    ((r_smallA_27.drop 52).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_056 :
    ((r_smallA_27.drop 56).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_060 :
    ((r_smallA_27.drop 60).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_064 :
    ((r_smallA_27.drop 64).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_068 :
    ((r_smallA_27.drop 68).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_072 :
    ((r_smallA_27.drop 72).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_076 :
    ((r_smallA_27.drop 76).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_080 :
    ((r_smallA_27.drop 80).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_084 :
    ((r_smallA_27.drop 84).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_088 :
    ((r_smallA_27.drop 88).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_092 :
    ((r_smallA_27.drop 92).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_096 :
    ((r_smallA_27.drop 96).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_100 :
    ((r_smallA_27.drop 100).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_104 :
    ((r_smallA_27.drop 104).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_108 :
    ((r_smallA_27.drop 108).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_112 :
    ((r_smallA_27.drop 112).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_116 :
    ((r_smallA_27.drop 116).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_120 :
    ((r_smallA_27.drop 120).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_124 :
    ((r_smallA_27.drop 124).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_128 :
    ((r_smallA_27.drop 128).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_132 :
    ((r_smallA_27.drop 132).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_136 :
    ((r_smallA_27.drop 136).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_140 :
    ((r_smallA_27.drop 140).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_144 :
    ((r_smallA_27.drop 144).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_148 :
    ((r_smallA_27.drop 148).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_152 :
    ((r_smallA_27.drop 152).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_156 :
    ((r_smallA_27.drop 156).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_160 :
    ((r_smallA_27.drop 160).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_164 :
    ((r_smallA_27.drop 164).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_168 :
    ((r_smallA_27.drop 168).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_172 :
    ((r_smallA_27.drop 172).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_176 :
    ((r_smallA_27.drop 176).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_180 :
    ((r_smallA_27.drop 180).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_184 :
    ((r_smallA_27.drop 184).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_188 :
    ((r_smallA_27.drop 188).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_192 :
    ((r_smallA_27.drop 192).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_196 :
    ((r_smallA_27.drop 196).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel
theorem part_smallA_27_200 :
    ((r_smallA_27.drop 200).take 4).all (Taylor.Static.certify s_smallA_27.m) = true := by
  decide +kernel

theorem path_smallA_27 : r_smallA_27.all (Fast.certify s_smallA_27.m) = true := by
  rw [← Taylor.Static.certify_eq]
  change (r_smallA_27.drop 0).all (Taylor.Static.certify s_smallA_27.m) = true
  refine join part_smallA_27_000 ?_
  refine join part_smallA_27_004 ?_
  refine join part_smallA_27_008 ?_
  refine join part_smallA_27_012 ?_
  refine join part_smallA_27_016 ?_
  refine join part_smallA_27_020 ?_
  refine join part_smallA_27_024 ?_
  refine join part_smallA_27_028 ?_
  refine join part_smallA_27_032 ?_
  refine join part_smallA_27_036 ?_
  refine join part_smallA_27_040 ?_
  refine join part_smallA_27_044 ?_
  refine join part_smallA_27_048 ?_
  refine join part_smallA_27_052 ?_
  refine join part_smallA_27_056 ?_
  refine join part_smallA_27_060 ?_
  refine join part_smallA_27_064 ?_
  refine join part_smallA_27_068 ?_
  refine join part_smallA_27_072 ?_
  refine join part_smallA_27_076 ?_
  refine join part_smallA_27_080 ?_
  refine join part_smallA_27_084 ?_
  refine join part_smallA_27_088 ?_
  refine join part_smallA_27_092 ?_
  refine join part_smallA_27_096 ?_
  refine join part_smallA_27_100 ?_
  refine join part_smallA_27_104 ?_
  refine join part_smallA_27_108 ?_
  refine join part_smallA_27_112 ?_
  refine join part_smallA_27_116 ?_
  refine join part_smallA_27_120 ?_
  refine join part_smallA_27_124 ?_
  refine join part_smallA_27_128 ?_
  refine join part_smallA_27_132 ?_
  refine join part_smallA_27_136 ?_
  refine join part_smallA_27_140 ?_
  refine join part_smallA_27_144 ?_
  refine join part_smallA_27_148 ?_
  refine join part_smallA_27_152 ?_
  refine join part_smallA_27_156 ?_
  refine join part_smallA_27_160 ?_
  refine join part_smallA_27_164 ?_
  refine join part_smallA_27_168 ?_
  refine join part_smallA_27_172 ?_
  refine join part_smallA_27_176 ?_
  refine join part_smallA_27_180 ?_
  refine join part_smallA_27_184 ?_
  refine join part_smallA_27_188 ?_
  refine join part_smallA_27_192 ?_
  refine join part_smallA_27_196 ?_
  refine join part_smallA_27_200 ?_
  decide +kernel

end Rotor.Cert.Log
