import OddJoin
import OddCandidates
import OddAxisDomain

/-! The negative-linear-coefficient bound on the full physical height
domain. Neither a chart nor any transport, sign or connectedness
hypothesis is required from the caller. -/
open Set Septic T35.SchwarzGlobal
open scoped ENat
noncomputable section
namespace Rotor.OddOrbit

variable {μ : Model} {t d : ℝ}

def live.transport (hp : live μ t) (hd : d ∈ Ioo 0 t) (hk : k μ d = 0) :
    T35.SchwarzJet.Transport d t (phi μ) (k μ) (k₁ μ) (k₂ μ)
      (deriv (Flow.ratioLog (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ))) t)
      (Flow.Z (OddAxis.X μ.tail (knobs μ)) (OddAxis.Y μ.tail (knobs μ)) t) :=
  Classical.choice (hp.transport_of_germ hd hk hp.velocity_eq.1 hp.velocity_eq.2)

theorem three_regime {a b z w : ℝ} {g : ℝ → ℝ}
    (H : OddRoots.Three (polynomial μ) g a b z)
    (hw : w ∈ Ioo b z) (hn : polynomial μ w < 0) (he : 0 ≤ phi μ (b/2)) :
    (marks (OddAxis.D μ.tail (knobs μ)) {s | candidate μ s}).encard ≤ 3 := by
  have hd := half_pos (H.pos.trans H.uv)
  have hk : k μ (b/2) = 0 := by
    rw [k,T35.Shape.k,mul_div_cancel₀ _ two_ne_zero,H.hit',mul_zero,zero_div]
  have hax := OddAxis.axis (l := μ.tail) (k := knobs μ) (d := b/2)
    (candidate_connected (live_interval μ)) (candidate_open μ) (fun _ h => h.1)
    (fun _ h ht => candidate.low h H ht)
  exact OddJet.total_three (a := μ.a) (b := μ.b) (c := μ.c) μ.shape μ.positive
    H.pos H.uv hw.1 hw.2 H.hit H.hit' H.hit'' hn he hax
    (fun _ h hdt => live.transport h.1 ⟨hd,hdt⟩ hk)

theorem negative_bound (hl : OddRoots.High μ.tail) (hne : OddRoots.poly μ.tail ≠ 0)
    (hc : μ.c < 0) :
    (marks (OddAxis.D μ.tail (knobs μ)) {s | live μ s}).encard ≤ 3 := by
  rcases OddRoots.negative_dispatch hl hne μ.shape hc μ.positive μ.a μ.b with
    H | ⟨a,b,z,w,H,hw,hn,he⟩
  · exact (prefix_total (live_interval μ) H).trans (by norm_num)
  · rw [marks_live hl hc]
    exact three_regime H hw hn he

end Rotor.OddOrbit
end
