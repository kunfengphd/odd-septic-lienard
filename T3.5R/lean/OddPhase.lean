import OddCharts

/-! From the physical two-hit domain to a moving excursion. All times and
heights here are functions of the canonical solution of the original ODE. -/
open Filter Set Septic Rotor.AnalyticFlow
open scoped Topology ContDiff
noncomputable section
namespace Rotor.OddOrbit

def live (μ : Model) (t : ℝ) : Prop := (knobs μ,t) ∈ domain μ.tail
def z0 (μ : Model) (t : ℝ) := peak μ.tail (knobs μ,t)
def Xp (μ : Model) (s t : ℝ) := (state μ.tail (s,z0 μ t)).2.1
def Yp (μ : Model) (s t : ℝ) := (state μ.tail (s,z0 μ t)).2.2
def L (μ : Model) (t : ℝ) := duration μ.tail (-1) (knobs μ,t)
def R (μ : Model) (t : ℝ) := duration μ.tail 1 (knobs μ,t)
def A (μ : Model) := distanceA μ (Xp μ) (Yp μ) (L μ)
def B (μ : Model) := distanceB μ (Xp μ) (Yp μ) (R μ)
def u (μ : Model) := peakGraph (Xp μ) (Yp μ) (L μ) (R μ)

variable {μ : Model} {t j d : ℝ}

theorem live.near (hp : live μ t) : ∀ᶠ s in 𝓝 t, live μ s :=
  (show ContinuousAt (fun s => (knobs μ,s)) t from
    continuousAt_const.prodMk continuousAt_id).eventually (regular hp).1

theorem live.hits (hp : live μ t) : 0 < t ∧ L μ t < 0 ∧ 0 < R μ t ∧
    First μ.tail (z0 μ t) (L μ t) ∧ First μ.tail (z0 μ t) (R μ t) ∧
    ContinuousAt (L μ) t ∧ ContinuousAt (R μ) t := by
  obtain ⟨_,ht,s,r,y,w,hs,hr,h,g,_⟩ := hp
  have ha : 0 < (-1:ℝ)*s := by simpa using hs
  have hb : 0 < (1:ℝ)*r := by simpa using hr
  have el : L μ t = s := duration_eq (physical_iff.mp h).1 ha
  have er : R μ t = r := duration_eq (physical_iff.mp g).1 hb
  have hc : ContinuousAt (fun q => (knobs μ,q)) t := continuousAt_const.prodMk continuousAt_id
  rw [el,er]
  exact ⟨ht,hs,hr,(physical_iff.mp h).1,(physical_iff.mp g).1,
    (endpoint_regular ht h ha).1.continuousAt.comp hc,
    (endpoint_regular ht g hb).1.continuousAt.comp hc⟩

theorem live.path (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    available μ.tail (j,z0 μ t) := by
  obtain ⟨_,hl,hr,hl',hr',_⟩ := hp.hits
  rcases le_total j 0 with he | he
  · obtain ⟨f,hf⟩ := hl'.existsPath
    change Segment μ.tail (L μ t) (z0 μ t) f at hf
    exact ⟨_,hf.restrict (by rw [uIcc_of_ge hl.le]; exact ⟨hj.1,he⟩)⟩
  · obtain ⟨f,hf⟩ := hr'.existsPath
    change Segment μ.tail (R μ t) (z0 μ t) f at hf
    exact ⟨_,hf.restrict (by rw [uIcc_of_le hr.le]; exact ⟨he,hj.2⟩)⟩

theorem live.ode (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    SolvesAt μ (fun s => Xp μ s t) (fun s => Yp μ s t) j := by
  obtain ⟨f,hf⟩ := hp.path hj
  change Segment μ.tail j (z0 μ t) f at hf
  have hd : Along μ.tail (fun s => state μ.tail (s,z0 μ t)) j :=
    hf.smooth.2.self_of_nhds.2
  have he : (state μ.tail (j,z0 μ t)).1 = knobs μ := by
    rw [hf.eval]
    exact hf.frozen right_mem_uIcc
  unfold Along field at hd
  dsimp only at hd
  rw [he] at hd
  have hg := (ContinuousLinearMap.snd ℝ Knobs (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt j hd
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt j hg,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt j hg⟩

theorem live.smooth (hp : live μ t) (hj : j ∈ Icc (L μ t) (R μ t)) :
    ContDiffAt ℝ 4 (Function.uncurry (Xp μ)) (j,t) ∧
    ContDiffAt ℝ 4 (Function.uncurry (Yp μ)) (j,t) := by
  obtain ⟨f,hf⟩ := hp.path hj
  change Segment μ.tail j (z0 μ t) f at hf
  have hz := (peak_smooth (p := (knobs μ,t)) μ.tail hp.hits.1).comp
    (f := fun p : ℝ × ℝ => (knobs μ,p.2)) (j,t) (contDiffAt_const.prodMk contDiffAt_snd)
  have hw := hf.smooth.1.comp (f := fun p : ℝ × ℝ => (p.1,z0 μ p.2)) (j,t)
    (contDiffAt_fst.prodMk hz)
  exact ⟨hw.snd.fst.of_le (by simp),hw.snd.snd.of_le (by simp)⟩

theorem live.excursion (hp : live μ t) :
    Excursion μ t (fun s => Xp μ s t) (fun s => Yp μ s t) (L μ t) (R μ t) := by
  obtain ⟨ht,hl,hr,hl',hr',_⟩ := hp.hits
  refine ⟨hl,hr,fun _ hj => hp.ode hj,?_,?_,hl'.hit,hr'.hit,?_,hl'.transverse,hr'.transverse⟩
  · simp only [Xp,state_zero,z0,peak,Real.sq_sqrt (by positivity : 0 ≤ 2*t)]
    ring
  · simp only [Xp,Yp,state_zero,z0,peak,force]
  · intro s hs
    rcases le_total s 0 with he | he
    · have h := hl'.positive (s/L μ t) ⟨div_nonneg_of_nonpos he hl.le,
        (div_lt_iff_of_neg hl).mpr (by simpa using hs.1)⟩
      rw [div_mul_cancel₀ _ hl.ne] at h
      exact h
    · have h := hr'.positive (s/R μ t) ⟨div_nonneg he hr.le,
        (div_lt_iff₀ hr).mpr (by simpa using hs.2)⟩
      rw [div_mul_cancel₀ _ hr.ne'] at h
      exact h

theorem live.moving (hp : live μ t) : Moving μ (Xp μ) (Yp μ) (L μ) (R μ) t := by
  obtain ⟨_,_,_,_,_,hl,hr⟩ := hp.hits
  exact ⟨hp.near.mono fun _ h => h.excursion,hl,hr,
    fun _ hj => (hp.smooth hj).1,fun _ hj => (hp.smooth hj).2⟩

theorem phi_zero (μ : Model) : phi μ 0 = 0 := by simp [phi, force_zero]

theorem live.axis (hp : live μ t) :
    A μ 0 t = upper μ.tail (knobs μ,t) ∧ B μ 0 t = -lower μ.tail (knobs μ,t) := by
  obtain ⟨ha,hb⟩ := hp.excursion.at_axis
  unfold A B distanceA distanceB
  rw [ha,hb,phi_zero,zero_sub,sub_zero]
  exact ⟨rfl,rfl⟩

theorem live.levels (hp : live μ t) (hd : d ∈ Ioo 0 t) :
    Transport.Levels d t (u μ) (A μ) (B μ) (phi μ) (k μ) (k₁ μ) (k₂ μ) :=
  hp.moving.levels hd

theorem live.branches (hp : live μ t) (hd : d ∈ Ioo 0 t) :
    Transport.Branch 0 d t (A μ) (k μ) ∧ Transport.Branch 0 d t (B μ) (-k μ) := by
  have ha : 0 < A μ 0 t := by rw [hp.axis.1]; exact (endpoints hp).1
  have hb : 0 < B μ 0 t := by rw [hp.axis.2]; exact neg_pos.mpr (endpoints hp).2.1
  exact hp.moving.branches hd ha hb

end Rotor.OddOrbit
end
