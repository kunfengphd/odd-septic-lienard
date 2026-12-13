module
public import TwoSides
public import CrossTime
public import TimeGraph

@[expose] public section
/-!
# Identification of the branches constructed in physical time

The definition by first hitting x = sqrt(2h) and inversion of the
ordinate give the same point. This also identifies both germs at the
axis with the canonical endpoint functions.
-/
open Set Filter
open scoped Topology
namespace Septic.Axis
open Septic.Physical Septic.Transport Septic.Profile
noncomputable section

variable {ε a b c t : ℝ} {X Y : ℝ → ℝ → ℝ} {L R : ℝ → ℝ}

theorem straddles_excursion
    (e : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    straddles ε a b c (peakGraph X Y L R) (distanceA ε a b c X Y L)
      (distanceB ε a b c X Y R) (Y (R t) t) (Y (L t) t) t := by
  intro h hh
  obtain ⟨ha,hx,hb,hy⟩ := e.crossings hh
  have il : L t ≤ R t := e.left.le.trans e.right.le
  have ia : entry X L h t ∈ Icc (L t) (R t) :=
    ⟨ha.1,ha.2.trans e.right.le⟩
  have ib : leave X R h t ∈ Icc (L t) (R t) :=
    ⟨e.left.le.trans hb.1,hb.2⟩
  have iz : (0 : ℝ) ∈ Icc (L t) (R t) := ⟨e.left.le,e.right.le⟩
  have hl : L t ∈ Icc (L t) (R t) := left_mem_Icc.mpr il
  have hr : R t ∈ Icc (L t) (R t) := right_mem_Icc.mpr il
  have hm := e.ordinate_anti.antitoneOn
  have eq : (Real.sqrt (2*h))^2 / 2 = h := by
    rw [Real.sq_sqrt (mul_nonneg two_pos.le hh.1)]
    ring
  unfold above below distanceA distanceB
  rw [sub_add_cancel,sub_sub_cancel,← peak_ordinate e]
  exact ⟨⟨hm ia iz ha.2,hm hl ia ha.1⟩,(graph_at e ia).trans (by rw [hx,eq]),
    ⟨hm ib hr hb.2,hm iz ib hb.1⟩,(graph_at e ib).trans (by rw [hy,eq])⟩

theorem at_zero_excursion
    (e : Excursion ε a b c t (fun s => X s t) (fun s => Y s t) (L t) (R t)) :
    distanceA ε a b c X Y L 0 t = Y (L t) t ∧
    distanceB ε a b c X Y R 0 t = -Y (R t) t ∧
    realized ε a b c t (Y (L t) t) (-Y (R t) t) := by
  have g : realized ε a b c t (Y (L t) t) (-Y (R t) t) := ⟨_,_,_,_,e,rfl,rfl⟩
  have h : t ∈ heights ε a b c := ⟨_,_,g⟩
  obtain ⟨ha,hx,hb,hy⟩ := e.crossings (left_mem_Icc.mpr (heights_positive h).le)
  have hL : entry X L 0 t = L t :=
    e.monotone_parts.1.injOn ha (left_mem_Icc.mpr e.left.le)
      (by simpa using hx.trans (by simp [e.start] : Real.sqrt (2*0) = X (L t) t))
  have hR : leave X R 0 t = R t :=
    e.monotone_parts.2.injOn hb (right_mem_Icc.mpr e.right.le)
      (by simpa using hy.trans (by simp [e.finish] : Real.sqrt (2*0) = X (R t) t))
  exact ⟨by simp [distanceA,hL,phi,F],by simp [distanceB,hR,phi,F],g⟩

theorem Moving.family (H : Moving ε a b c X Y L R t) :
    TimeFamily ε a b c X Y L R t :=
  ⟨H.near,H.left,H.right,fun s hs =>
    ⟨H.xC s (Ioo_subset_Icc_self hs),H.yC s (Ioo_subset_Icc_self hs)⟩⟩

theorem Moving.endpoints (H : Moving ε a b c X Y L R t) :
    distanceA ε a b c X Y L 0 =ᶠ[𝓝 t] topEnd ε a b c ∧
    distanceB ε a b c X Y R 0 =ᶠ[𝓝 t] botEnd ε a b c := by
  have h : ∀ᶠ s in 𝓝 t, distanceA ε a b c X Y L 0 s = topEnd ε a b c s ∧
      distanceB ε a b c X Y R 0 s = botEnd ε a b c s := by
    filter_upwards [H.near] with s hs
    obtain ⟨ha,hb,hg⟩ := at_zero_excursion hs
    obtain ⟨hu,hv⟩ := endpoint_unique hg (ends_real (show s ∈ heights ε a b c from ⟨_,_,hg⟩))
    exact ⟨ha.trans hu,hb.trans hv⟩
  exact ⟨h.mono fun _ h' => h'.1,h.mono fun _ h' => h'.2⟩

theorem Moving.panels (H : Moving ε a b c X Y L R t) : panelsAt ε a b c t := by
  have f := H.family
  have e := H.near.self_of_nhds
  have sn : ∀ᶠ v in 𝓝 t, ∃ l r, straddles ε a b c (peakGraph X Y L R)
      (distanceA ε a b c X Y L) (distanceB ε a b c X Y R) l r v :=
    H.near.mono fun _ he => ⟨_,_,straddles_excursion he⟩
  obtain ⟨ha,hb,hg⟩ := at_zero_excursion e
  have ht := heights_positive (show t ∈ heights ε a b c from ⟨_,_,hg⟩)
  have hr := right_iff.mpr (show ∃ v, realized ε a b c v (Y (L t) t) (-Y (R t) t) from ⟨t,hg⟩)
  obtain ⟨pa,pb⟩ := H.patches
  have K := f.peak
  refine ⟨peakGraph X Y L R,distanceA ε a b c X Y L,distanceB ε a b c X Y R,
    -(distanceB ε a b c X Y R 0 t),distanceA ε a b c X Y L 0 t,phi ε a b c t,
    ArcLink.Data.of_zero ?_ ht (ha.symm ▸ hr.top) (hb.symm ▸ hr.bottom) pa pb ?_,H.endpoints⟩
  · exact fun _ hd => levels_of_graph f.graph f.peak f.atPeak (straddles_excursion e) sn
      (fun _ hy _ he => f.chart hy he) (fun _ hx => H.continuous hx) hd
  · rw [ha,hb,neg_neg]
    exact K

end
end Septic.Axis
end
