import ReleaseJetFactor
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Smoothness and one-sided second derivatives of the positive-part law. -/
open Set Filter Asymptotics
open scoped Topology NNReal ContDiff
noncomputable section
namespace Rotor.ReleaseJet

variable {f q b τ : Point → ℝ} {x : Point}

def plus (f q b : Point → ℝ) (y : Point) := f y + (q y)^2*b y

def grad (f q b : Point → ℝ) (z : Point × ℝ) : Point →L[ℝ] ℝ :=
  fderiv ℝ f z.1 + ((z.2*z.2) • fderiv ℝ b z.1 +
    b z.1 • (z.2 • fderiv ℝ q z.1 + z.2 • fderiv ℝ q z.1))

def clip (q : Point → ℝ) (x : Point) : Point × ℝ := (x,max (q x) 0)

theorem grad_plus (hf : ContDiffAt ℝ ω f x) (hq : ContDiffAt ℝ ω q x)
    (hb : ContDiffAt ℝ ω b x) :
    HasFDerivAt (plus f q b) (grad f q b (x,q x)) x := by
  have d := hq.analyticAt.differentiableAt.hasFDerivAt
  unfold plus
  simp only [pow_two]
  exact hf.analyticAt.differentiableAt.hasFDerivAt.add
    ((d.mul d).mul hb.analyticAt.differentiableAt.hasFDerivAt)

theorem glued (hf : ContDiffAt ℝ ω f x) (hq : ContDiffAt ℝ ω q x)
    (hb : ContDiffAt ℝ ω b x)
    (he : ∀ᶠ y in 𝓝 x, τ y = f y + (max (q y) 0)^2*b y) :
    HasFDerivAt τ (grad f q b (clip q x)) x := by
  have dp := grad_plus hf hq hb
  have df := hf.analyticAt.differentiableAt.hasFDerivAt
  rcases lt_trichotomy 0 (q x) with h|h|h
  · rw [clip, max_eq_left h.le]
    apply dp.congr_of_eventuallyEq
    filter_upwards [he,hq.continuousAt.eventually (lt_mem_nhds h)] with y hy ey
    rw [hy,max_eq_left (le_of_lt ey)]
    rfl
  · have a : grad f q b (x,q x) = fderiv ℝ f x := by simp [grad,← h]
    rw [a] at dp
    have h0 : τ x = f x := by rw [he.self_of_nhds]; simp [← h]
    have p0 : plus f q b x = f x := by simp [plus,← h]
    have a' : grad f q b (clip q x) = fderiv ℝ f x := by simp [grad,clip,← h]
    rw [a',hasFDerivAt_iff_isLittleO,isLittleO_iff]
    intro ε hε
    filter_upwards [he,isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp dp) hε,
      isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp df) hε] with y hy hp hm
    rcases le_total (q y) 0 with e|e
    · simpa only [hy,h0,max_eq_right e,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] using hm
    · rw [p0] at hp
      simpa only [hy,h0,max_eq_left e,plus] using hp
  · have a : grad f q b (clip q x) = fderiv ℝ f x := by simp [grad,clip,max_eq_right h.le]
    rw [a]
    apply df.congr_of_eventuallyEq
    filter_upwards [he,hq.continuousAt.eventually (gt_mem_nhds h)] with y hy ey
    simp [hy,max_eq_right (le_of_lt ey)]

theorem grad_smooth (hf : ContDiffAt ℝ ω f x) (hq : ContDiffAt ℝ ω q x)
    (hb : ContDiffAt ℝ ω b x) (r : ℝ) : ContDiffAt ℝ ω (grad f q b) (x,r) := by
  have df := (hf.fderiv_right (m := ω) (by simp)).comp (x,r) contDiffAt_fst
  have dq := (hq.fderiv_right (m := ω) (by simp)).comp (x,r) contDiffAt_fst
  have db := (hb.fderiv_right (m := ω) (by simp)).comp (x,r) contDiffAt_fst
  exact df.add (((contDiffAt_snd.mul contDiffAt_snd).smul db).add
    ((hb.comp _ contDiffAt_fst).smul ((contDiffAt_snd.smul dq).add (contDiffAt_snd.smul dq))))

theorem local_c11 (hf : ContDiffAt ℝ ω f x) (hq : ContDiffAt ℝ ω q x)
    (hb : ContDiffAt ℝ ω b x)
    (he : ∀ᶠ y in 𝓝 x, τ y = f y + (max (q y) 0)^2*b y) :
    ContDiffAt ℝ 1 τ x ∧ ∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K (fderiv ℝ τ) U := by
  obtain ⟨K,u,hu,lu⟩ := (hq.of_le (show 1 ≤ (ω : ℕ∞ω) by simp)).exists_lipschitzOnWith
  have lp : LipschitzOnWith K (fun y => max (q y) 0) u := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb' => ?_
    apply le_trans _ (lu.dist_le_mul _ ha _ hb')
    rw [Real.dist_eq,Real.dist_eq]
    simpa using abs_max_sub_max_le_max (q a) 0 (q b) 0
  have li : LipschitzOnWith 1 (fun y : Point => y) u :=
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp
  have lc : LipschitzOnWith (max 1 K) (clip q) u := li.prodMk lp
  have ha : ContDiffAt ℝ 1 (grad f q b) (clip q x) :=
    (grad_smooth hf hq hb _).of_le (by simp)
  obtain ⟨L,v,hv,lv⟩ := ha.exists_lipschitzOnWith
  have hd : ∀ᶠ y in 𝓝 x, HasFDerivAt τ (grad f q b (clip q y)) y := by
    filter_upwards [he.eventually_nhds,hf.eventually (by simp),hq.eventually (by simp),
      hb.eventually (by simp)] with y ey fy qy by'
    exact glued fy qy by' ey
  have ht : ∀ᶠ y in 𝓝 x, clip q y ∈ v :=
    (lc.continuousOn.continuousAt hu).eventually hv
  obtain ⟨s,hs,hsu,hsv,hsd⟩ : ∃ s ∈ 𝓝 x, s ⊆ u ∧ MapsTo (clip q) s v ∧
      ∀ y ∈ s, HasFDerivAt τ (grad f q b (clip q y)) y := by
    exact ⟨_,inter_mem hu (inter_mem ht hd),fun _ h => h.1,
      fun _ h => h.2.1,fun _ h => h.2.2⟩
  have lip := lv.comp (lc.mono hsu) hsv
  refine ⟨contDiffAt_one_iff.mpr ⟨_,s,hs,lip.continuousOn,hsd⟩,L * max 1 K,s,hs,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha' b' hb'
  rw [(hsd a ha').fderiv,(hsd b' hb').fderiv]
  exact lip.dist_le_mul _ ha' _ hb'

def hess (f : Point → ℝ) (x u v : Point) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x u v

theorem hess_plus (hf : ContDiffAt ℝ ω f x) (hq : ContDiffAt ℝ ω q x)
    (hb : ContDiffAt ℝ ω b x) (hz : q x = 0) (u v : Point) :
    hess (plus f q b) x u v =
    hess f x u v + 2*b x * fderiv ℝ q x u * fderiv ℝ q x v := by
  have eq : fderiv ℝ (plus f q b) =ᶠ[𝓝 x] fun z => grad f q b (z,q z) := by
    filter_upwards [hf.eventually (by simp),hq.eventually (by simp),
      hb.eventually (by simp)] with z fz qz bz
    exact (grad_plus fz qz bz).fderiv
  have df := (hf.fderiv_right (m := ω) (by simp)).analyticAt.differentiableAt.hasFDerivAt
  have dq := (hq.fderiv_right (m := ω) (by simp)).analyticAt.differentiableAt.hasFDerivAt
  have db := (hb.fderiv_right (m := ω) (by simp)).analyticAt.differentiableAt.hasFDerivAt
  have d := hq.analyticAt.differentiableAt.hasFDerivAt
  have G := df.add (((d.mul d).smul db).add
    (hb.analyticAt.differentiableAt.hasFDerivAt.smul ((d.smul dq).add (d.smul dq))))
  have R := (G.congr_of_eventuallyEq eq).fderiv
  unfold hess
  rw [R]
  simp [hz]
  ring

theorem trace (hf : ContDiffAt ℝ ω f x) {s : Set Point}
    (he : ∀ᶠ y in 𝓝[s] x, τ =ᶠ[𝓝 y] f) (u v : Point) :
    Tendsto (fun y => hess τ y u v) (𝓝[s] x) (𝓝 (hess f x u v)) := by
  have hd := (hf.fderiv_right (m := ω) (by simp)).fderiv_right (m := ω) (by simp)
  have ht : ContinuousAt (fun y => hess f y u v) x :=
    (hd.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply (ht.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [he] with y hy
  exact congrArg (fun D : Point →L[ℝ] Point →L[ℝ] ℝ => D u v) hy.fderiv.fderiv_eq.symm

theorem traces (hf : ContDiffAt ℝ ω f x) (hq : ContDiffAt ℝ ω q x)
    (hb : ContDiffAt ℝ ω b x) (hz : q x = 0)
    (he : ∀ᶠ y in 𝓝 x, τ y = f y + (max (q y) 0)^2*b y) (u v : Point) :
    Tendsto (fun y => hess τ y u v) (𝓝[{z | 0 < q z}] x)
      (𝓝 (hess f x u v + 2*b x * fderiv ℝ q x u * fderiv ℝ q x v)) ∧
    Tendsto (fun y => hess τ y u v) (𝓝[{z | q z < 0}] x) (𝓝 (hess f x u v)) := by
  rw [← hess_plus hf hq hb hz]
  have hp : ContDiffAt ℝ ω (plus f q b) x := hf.add ((hq.pow 2).mul hb)
  constructor
  · apply trace hp
    filter_upwards [self_mem_nhdsWithin,
      (he.eventually_nhds.and (hq.eventually (by simp))).filter_mono nhdsWithin_le_nhds]
      with y (hy : 0 < q y) H
    filter_upwards [H.1,H.2.continuousAt.eventually (lt_mem_nhds hy)] with z ez h
    rw [ez,max_eq_left (le_of_lt h)]
    rfl
  · apply trace hf
    filter_upwards [self_mem_nhdsWithin,
      (he.eventually_nhds.and (hq.eventually (by simp))).filter_mono nhdsWithin_le_nhds]
      with y (hy : q y < 0) H
    filter_upwards [H.1,H.2.continuousAt.eventually (gt_mem_nhds hy)] with z ez h
    simp [ez,max_eq_right (le_of_lt h)]

end Rotor.ReleaseJet
end
