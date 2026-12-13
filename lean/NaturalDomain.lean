module
public import Eligibility
public import ShotDomain

@[expose] public section
namespace Septic.Axis
open Set Septic.Physical Septic.Section
noncomputable section

variable {a b c ε t u v : ℝ}

/-- The peak chosen in physical time agrees with the peak of the
ordinate graph. This identifies the parameter without any regularity in t. -/
theorem graph_at_height (h : realized ε a b c t u v) :
    ∃ f z, ClosedGraph ε a b c f (-v) u ∧ Peak ε a b c f (-v) u z ∧ f z = t := by
  obtain ⟨x,y,l,r,E,rfl,rfl⟩ := h
  rw [neg_neg]
  have hz := E.positive 0 ⟨E.left,E.right⟩
  obtain ⟨τ,inv,_,_,G,z,hz',_⟩ :=
    physical_peak (E.left.trans E.right) E.ode E.start E.finish E.positive
  have anti : StrictAntiOn y (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc l r)
    · exact fun s hs => (E.ode s hs).dy.continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(E.ode s (Ioo_subset_Icc_self hs)).dy.deriv]
      exact neg_neg_of_pos (E.positive s hs)
  have h0 : (0 : ℝ) ∈ Icc l r := ⟨E.left.le,E.right.le⟩
  have hI : y 0 ∈ Ioo (y r) (y l) :=
    ⟨anti h0 ⟨E.left.le.trans E.right.le,le_rfl⟩ E.right,
     anti ⟨le_rfl,E.left.le.trans E.right.le⟩ h0 E.left⟩
  have hg : arc x τ (y 0) = t := by
    unfold arc
    rw [inv 0 h0,E.peak]
  have crit : deriv (arc x τ) (y 0) = 0 := by
    rw [(G.interior _ hI).2.deriv,hg,← E.peak,phi_at_right hz.le,← E.turn,sub_self]
  exact ⟨arc x τ,z,G,hz',by rw [← hz'.onlyCritical _ hI crit,hg]⟩

theorem eligible_of_match (hε : 0 < ε) (h : realized ε a b c t u v)
    (he : (u^2 - v^2)/2 = 0) : t ∈ eligible ε a b c := by
  obtain ⟨f,z,G,pk,ht⟩ := graph_at_height h
  have eq : (-v)^2 = u^2 := by
    linarith
  rw [← ht]
  exact G.both_signs pk hε eq

def relevant (ε a b c : ℝ) := heights ε a b c ∩ eligible ε a b c

theorem relevant_interval (hi : (heights ε a b c).OrdConnected) :
    (relevant ε a b c).OrdConnected := by
  constructor
  intro x hx y hy w hw
  exact ⟨hi.out hx.1 hy.1 hw, eligible_upper hw.1 hx.2⟩

theorem relevant_open (h : ∀ t ∈ heights ε a b c, ExtendsAt ε a b c t) :
    IsOpen (relevant ε a b c) :=
  (isOpen_iff_mem_nhds.mpr (fun t ht => (h t ht).regular.1)).inter eligible_open

theorem relevant_of_zero (hε : 0 < ε) (ht : t ∈ heights ε a b c)
    (he : gap (topEnd ε a b c) (botEnd ε a b c) t = 0) : t ∈ relevant ε a b c :=
  ⟨ht,eligible_of_match hε (ends_real ht) he⟩

def upperRate (ε a b c : ℝ) := velocity (topEnd ε a b c)
def lowerRate (ε a b c : ℝ) := velocity (botEnd ε a b c)
def logRatio (ε a b c : ℝ) := Flow.ratioLog (upperRate ε a b c) (lowerRate ε a b c)

/-- A direct conditional theorem in the intrinsic parameter. The graph,
section coverage, eligible interval and the multiplicity transfer are proved. -/
theorem count_in_heights {d m : ℝ} (hε : 0 < ε)
    (hi : (heights ε a b c).OrdConnected)
    (h : ∀ t ∈ heights ε a b c, ExtendsAt ε a b c t)
    (cut : ∀ t ∈ relevant ε a b c, logRatio ε a b c t = 0 → d < t)
    (early : ∀ t ∈ relevant ε a b c, d < t → t ≤ m → deriv (logRatio ε a b c) t < 0)
    (arcs : ∀ t ∈ relevant ε a b c, m < t → ArcData d m t
      (Flow.Z (upperRate ε a b c) (lowerRate ε a b c) t) (deriv (logRatio ε a b c) t)) :
    {Γ | Orbit ε a b c Γ}.encard ≤ 3 ∧
      ∀ w x y z, ¬Count.Four
        (ReturnMap.displacement (halfReturn (heights ε a b c) (topEnd ε a b c) (botEnd ε a b c)))
        (domain (topEnd ε a b c) (halfReturn (heights ε a b c) (topEnd ε a b c)
          (botEnd ε a b c)) (heights ε a b c)) w x y z := by
  have C := chart_of_local hi h
  let E : Estimates (heights ε a b c) (relevant ε a b c) (topEnd ε a b c) (botEnd ε a b c) d m :=
    ⟨relevant_interval hi, relevant_open h, inter_subset_left, fun _ ht => relevant_of_zero hε ht,
     cut,early,arcs⟩
  exact ⟨C.distinct E, fun _ _ _ _ => C.count E⟩

end
end Septic.Axis
end
