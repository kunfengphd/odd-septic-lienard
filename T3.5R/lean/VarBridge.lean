import VarEnergy

/-! The augmented charts carry the same physical solutions, including
on the boundary of the admissible shape class. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Rotor.VarFlow

theorem static_eq (l : AnalyticFlow.Tail) (w x : ℝ) :
    high (static l) w x = AnalyticFlow.high l x := by
  induction l with
  | nil => rfl
  | cons jd l ih =>
    rcases jd with ⟨j,d⟩
    change d*w^0*x^(2*j+1) + high (static l) w x = d*x^(2*j+1) + _
    rw [ih,pow_zero,mul_one]

theorem friction_beam (l : AnalyticFlow.Tail) (j : ℕ) (w : ℝ)
    (k : AnalyticFlow.Knobs) (x : ℝ) :
    friction (beam l j) (w,k) x = AnalyticFlow.friction l k x + k.1 * (w*x^(2*j+1)) := by
  simp only [friction,beam,high,static_eq,AnalyticFlow.friction]
  ring

theorem friction_fix (l : Tail) (w : ℝ) (k : AnalyticFlow.Knobs) (x : ℝ) :
    friction l (w,k) x = AnalyticFlow.friction (fixTail l w) k x := by
  have he : high l w x = AnalyticFlow.high (fixTail l w) x := by
    induction l with
    | nil => rfl
    | cons jd l ih =>
      rcases jd with ⟨j,d,i⟩
      simpa only [fixTail,List.map_cons,high,AnalyticFlow.high] using
        congrArg (fun y => d*w^i*x^(2*j+1) + y) ih
  simp only [friction,AnalyticFlow.friction,he]

variable {l : Tail} {k : Knobs} {L : AnalyticFlow.Tail} {K : AnalyticFlow.Knobs}
  {t s σ u : ℝ}

theorem same_hit (h : ∀ x, friction l k x = AnalyticFlow.friction L K x) :
    PhysicalHit l (peak l (k,t)) s u ↔
      AnalyticFlow.PhysicalHit L (AnalyticFlow.peak L (K,t)) s u := by
  simp only [PhysicalHit,AnalyticFlow.PhysicalHit,peak,AnalyticFlow.peak,h]

theorem same_domain (h : ∀ x, friction l k x = AnalyticFlow.friction L K x) :
    (k,t) ∈ domain l ↔ (K,t) ∈ AnalyticFlow.domain L := by
  simp only [domain,AnalyticFlow.domain,mem_ofPred_eq,Graph,AnalyticFlow.Graph,same_hit h]

theorem same_energy (h : ∀ x, friction l k x = AnalyticFlow.friction L K x)
    (hp : (K,t) ∈ AnalyticFlow.domain L) :
    energy l (k,t) = AnalyticFlow.energy L (K,t) := by
  obtain ⟨_,_,_,_,_,_,hs,hr,ha,hb,_⟩ := hp
  exact (energy_eq ((same_hit h).mpr ha) ((same_hit h).mpr hb) hs hr).trans
    (AnalyticFlow.energy_eq ha hb hs hr).symm

theorem same_first (h : ∀ x, friction l k x = AnalyticFlow.friction L K x) :
    First l (peak l (k,t)) s ↔ AnalyticFlow.First L (AnalyticFlow.peak L (K,t)) s := by
  constructor
  · exact fun e => (AnalyticFlow.physical_iff.mp ((same_hit h).mp
      (physical_iff.mpr ⟨e,rfl⟩))).1
  · exact fun e => (physical_iff.mp ((same_hit h).mpr
      (AnalyticFlow.physical_iff.mpr ⟨e,rfl⟩))).1

theorem same_duration (t σ : ℝ) (h : ∀ x, friction l k x = AnalyticFlow.friction L K x) :
    duration l σ (k,t) = AnalyticFlow.duration L σ (K,t) := by
  simp only [duration,AnalyticFlow.duration,same_first h]

theorem same_state (t s : ℝ) (h : ∀ x, friction l k x = AnalyticFlow.friction L K x)
    (ha : AnalyticFlow.available L (s,AnalyticFlow.peak L (K,t))) :
    available l (s,peak l (k,t)) ∧
      (state l (s,peak l (k,t))).2 = (AnalyticFlow.state L (s,AnalyticFlow.peak L (K,t))).2 := by
  obtain ⟨f,hf⟩ := ha
  change AnalyticFlow.Segment L s (AnalyticFlow.peak L (K,t)) f at hf
  have he : Segment l s (peak l (k,t)) (fun j => (k,(f j).2)) := by
    refine ⟨?_,?_⟩
    · simp only [hf.1,peak,AnalyticFlow.peak,h]
    intro j hj
    have hv := hf.planar hj
    unfold Along field
    simp only [h]
    exact (hasDerivAt_const j k).prodMk hv
  exact ⟨⟨_,he⟩,(congrArg Prod.snd he.eval).trans (congrArg Prod.snd hf.eval).symm⟩

end Rotor.VarFlow
end
