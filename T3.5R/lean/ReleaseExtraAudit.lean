import ReleaseExtraGlobal

/-! Dependency audit of all named release theorems. -/
-- ReleaseJetFactor
#print axioms Rotor.ReleaseJet.divide_graph
#print axioms Rotor.ReleaseJet.twice_graph
#print axioms Rotor.ReleaseJet.factor_fold

-- ReleaseJetSmooth
#print axioms Rotor.ReleaseJet.grad_plus
#print axioms Rotor.ReleaseJet.glued
#print axioms Rotor.ReleaseJet.grad_smooth
#print axioms Rotor.ReleaseJet.local_c11
#print axioms Rotor.ReleaseJet.hess_plus
#print axioms Rotor.ReleaseJet.trace
#print axioms Rotor.ReleaseJet.traces

-- ReleaseJetTrace
#print axioms Rotor.ReleaseJet.base_smooth
#print axioms Rotor.ReleaseJet.xi_smooth
#print axioms Rotor.ReleaseJet.xi_vertical
#print axioms Rotor.ReleaseJet.eval_deriv
#print axioms Rotor.ReleaseJet.hess_base
#print axioms Rotor.ReleaseJet.active_hess
#print axioms Rotor.ReleaseJet.determinant
#print axioms Rotor.ReleaseJet.remainder

-- ReleaseJetRegular
#print axioms Rotor.ReleaseJet.vertical
#print axioms Rotor.ReleaseJet.vertical_second
#print axioms Rotor.ReleaseJet.corner
#print axioms Rotor.ReleaseJet.regular

-- ReleaseExtraAccess
#print axioms Rotor.Release.hit_release
#print axioms Rotor.Release.fixed_pair_unique
#print axioms Rotor.Release.Access.below
#print axioms Rotor.Release.outside_iff
#print axioms Rotor.Release.access_iff
#print axioms Rotor.Release.test

-- ReleaseExtraChart
#print axioms Rotor.Release.smoothGap
#print axioms Rotor.Release.chart
#print axioms Rotor.Release.peak_pos
#print axioms Rotor.Release.peak_ht
#print axioms Rotor.Release.height_deriv
#print axioms Rotor.Release.root_deriv
#print axioms Rotor.Release.smoothF
#print axioms Rotor.Release.critF

-- ReleaseExtraInf
#print axioms Rotor.Release.atInner
#print axioms Rotor.Release.height_lt
#print axioms Rotor.Release.pointwise
#print axioms Rotor.Release.threshold_glb
#print axioms Rotor.Release.speed_lt_iff
#print axioms Rotor.Release.speed_eq
#print axioms Rotor.Release.speed_law

-- ReleaseExtraLaw
#print axioms Rotor.Release.uniform_strip
#print axioms Rotor.Release.beta_at
#print axioms Rotor.Release.physical
#print axioms Rotor.Release.construct

-- ReleaseExtraTheorem
#print axioms Rotor.Release.release
#print axioms Rotor.Release.theorem_eight

-- ReleaseExtraGlobal
#print axioms Rotor.Release.turn_on_cycle
#print axioms Rotor.Release.Access.live
#print axioms Rotor.Release.all_heights
#print axioms Rotor.Release.physical_test
#print axioms Rotor.Release.speed_strict
