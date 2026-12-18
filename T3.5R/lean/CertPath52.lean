import CertJets
import CertBlock07

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

private theorem join {f : Nat → Bool} {l : List Nat} {k : Nat}
    (h : ((l.drop k).take 3).all f = true)
    (t : (l.drop (k+3)).all f = true) : (l.drop k).all f = true := by
  rw [← List.take_append_drop 3 (l.drop k),List.all_append,List.drop_drop]
  exact (Bool.and_eq_true _ _).mpr ⟨h,t⟩

theorem part_smallB_01_000 :
    ((r_smallB_01.drop 0).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_003 :
    ((r_smallB_01.drop 3).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_006 :
    ((r_smallB_01.drop 6).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_009 :
    ((r_smallB_01.drop 9).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_012 :
    ((r_smallB_01.drop 12).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_015 :
    ((r_smallB_01.drop 15).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_018 :
    ((r_smallB_01.drop 18).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_021 :
    ((r_smallB_01.drop 21).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_024 :
    ((r_smallB_01.drop 24).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_027 :
    ((r_smallB_01.drop 27).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_030 :
    ((r_smallB_01.drop 30).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_033 :
    ((r_smallB_01.drop 33).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_036 :
    ((r_smallB_01.drop 36).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_039 :
    ((r_smallB_01.drop 39).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_042 :
    ((r_smallB_01.drop 42).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_045 :
    ((r_smallB_01.drop 45).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_048 :
    ((r_smallB_01.drop 48).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_051 :
    ((r_smallB_01.drop 51).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_054 :
    ((r_smallB_01.drop 54).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_057 :
    ((r_smallB_01.drop 57).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_060 :
    ((r_smallB_01.drop 60).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_063 :
    ((r_smallB_01.drop 63).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_066 :
    ((r_smallB_01.drop 66).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_069 :
    ((r_smallB_01.drop 69).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_072 :
    ((r_smallB_01.drop 72).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_075 :
    ((r_smallB_01.drop 75).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_078 :
    ((r_smallB_01.drop 78).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_081 :
    ((r_smallB_01.drop 81).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_084 :
    ((r_smallB_01.drop 84).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_087 :
    ((r_smallB_01.drop 87).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_090 :
    ((r_smallB_01.drop 90).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_093 :
    ((r_smallB_01.drop 93).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_096 :
    ((r_smallB_01.drop 96).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_099 :
    ((r_smallB_01.drop 99).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_102 :
    ((r_smallB_01.drop 102).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_105 :
    ((r_smallB_01.drop 105).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_108 :
    ((r_smallB_01.drop 108).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_111 :
    ((r_smallB_01.drop 111).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_114 :
    ((r_smallB_01.drop 114).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_117 :
    ((r_smallB_01.drop 117).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_120 :
    ((r_smallB_01.drop 120).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_123 :
    ((r_smallB_01.drop 123).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_126 :
    ((r_smallB_01.drop 126).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_129 :
    ((r_smallB_01.drop 129).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_132 :
    ((r_smallB_01.drop 132).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_135 :
    ((r_smallB_01.drop 135).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_138 :
    ((r_smallB_01.drop 138).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_141 :
    ((r_smallB_01.drop 141).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_144 :
    ((r_smallB_01.drop 144).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_147 :
    ((r_smallB_01.drop 147).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_150 :
    ((r_smallB_01.drop 150).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_153 :
    ((r_smallB_01.drop 153).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_156 :
    ((r_smallB_01.drop 156).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_159 :
    ((r_smallB_01.drop 159).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_162 :
    ((r_smallB_01.drop 162).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_165 :
    ((r_smallB_01.drop 165).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_168 :
    ((r_smallB_01.drop 168).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_171 :
    ((r_smallB_01.drop 171).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_174 :
    ((r_smallB_01.drop 174).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_177 :
    ((r_smallB_01.drop 177).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_180 :
    ((r_smallB_01.drop 180).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_183 :
    ((r_smallB_01.drop 183).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_186 :
    ((r_smallB_01.drop 186).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_189 :
    ((r_smallB_01.drop 189).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_192 :
    ((r_smallB_01.drop 192).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_195 :
    ((r_smallB_01.drop 195).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_198 :
    ((r_smallB_01.drop 198).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_201 :
    ((r_smallB_01.drop 201).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_204 :
    ((r_smallB_01.drop 204).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel
theorem part_smallB_01_207 :
    ((r_smallB_01.drop 207).take 3).all (Fast.certify s_smallB_01.m) = true := by
  decide +kernel

theorem path_smallB_01 : r_smallB_01.all (Fast.certify s_smallB_01.m) = true := by
  change (r_smallB_01.drop 0).all (Fast.certify s_smallB_01.m) = true
  refine join part_smallB_01_000 ?_
  refine join part_smallB_01_003 ?_
  refine join part_smallB_01_006 ?_
  refine join part_smallB_01_009 ?_
  refine join part_smallB_01_012 ?_
  refine join part_smallB_01_015 ?_
  refine join part_smallB_01_018 ?_
  refine join part_smallB_01_021 ?_
  refine join part_smallB_01_024 ?_
  refine join part_smallB_01_027 ?_
  refine join part_smallB_01_030 ?_
  refine join part_smallB_01_033 ?_
  refine join part_smallB_01_036 ?_
  refine join part_smallB_01_039 ?_
  refine join part_smallB_01_042 ?_
  refine join part_smallB_01_045 ?_
  refine join part_smallB_01_048 ?_
  refine join part_smallB_01_051 ?_
  refine join part_smallB_01_054 ?_
  refine join part_smallB_01_057 ?_
  refine join part_smallB_01_060 ?_
  refine join part_smallB_01_063 ?_
  refine join part_smallB_01_066 ?_
  refine join part_smallB_01_069 ?_
  refine join part_smallB_01_072 ?_
  refine join part_smallB_01_075 ?_
  refine join part_smallB_01_078 ?_
  refine join part_smallB_01_081 ?_
  refine join part_smallB_01_084 ?_
  refine join part_smallB_01_087 ?_
  refine join part_smallB_01_090 ?_
  refine join part_smallB_01_093 ?_
  refine join part_smallB_01_096 ?_
  refine join part_smallB_01_099 ?_
  refine join part_smallB_01_102 ?_
  refine join part_smallB_01_105 ?_
  refine join part_smallB_01_108 ?_
  refine join part_smallB_01_111 ?_
  refine join part_smallB_01_114 ?_
  refine join part_smallB_01_117 ?_
  refine join part_smallB_01_120 ?_
  refine join part_smallB_01_123 ?_
  refine join part_smallB_01_126 ?_
  refine join part_smallB_01_129 ?_
  refine join part_smallB_01_132 ?_
  refine join part_smallB_01_135 ?_
  refine join part_smallB_01_138 ?_
  refine join part_smallB_01_141 ?_
  refine join part_smallB_01_144 ?_
  refine join part_smallB_01_147 ?_
  refine join part_smallB_01_150 ?_
  refine join part_smallB_01_153 ?_
  refine join part_smallB_01_156 ?_
  refine join part_smallB_01_159 ?_
  refine join part_smallB_01_162 ?_
  refine join part_smallB_01_165 ?_
  refine join part_smallB_01_168 ?_
  refine join part_smallB_01_171 ?_
  refine join part_smallB_01_174 ?_
  refine join part_smallB_01_177 ?_
  refine join part_smallB_01_180 ?_
  refine join part_smallB_01_183 ?_
  refine join part_smallB_01_186 ?_
  refine join part_smallB_01_189 ?_
  refine join part_smallB_01_192 ?_
  refine join part_smallB_01_195 ?_
  refine join part_smallB_01_198 ?_
  refine join part_smallB_01_201 ?_
  refine join part_smallB_01_204 ?_
  refine join part_smallB_01_207 ?_
  decide +kernel

end Rotor.Cert.Log
