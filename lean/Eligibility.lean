module
public import Correspondence

@[expose] public section
/-!
# An intrinsic eligible interval

We work with a single actual half-orbit. No derivatives of a family of
solutions or of the inverse branches are needed.
-/
namespace Septic.Physical
open Set Filter Septic.Section
open scoped Topology
noncomputable section

variable {a b c ε t l r z : ℝ} {u : ℝ → ℝ}

def eligible (ε a b c : ℝ) : Set ℝ :=
  {t | (∃ h ∈ Ioo 0 t, phi ε a b c h < 0) ∧ (∃ h ∈ Ioo 0 t, 0 < phi ε a b c h)}

theorem eligible_upper : IsUpperSet (eligible ε a b c) := by
  rintro v w h ⟨⟨n,hn,ne⟩,⟨p,hp,pe⟩⟩
  exact ⟨⟨n,⟨hn.1,hn.2.trans_le h⟩,ne⟩,⟨p,⟨hp.1,hp.2.trans_le h⟩,pe⟩⟩

theorem eligible_open : IsOpen (eligible ε a b c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨⟨n,hn,ne⟩,⟨p,hp,pe⟩⟩
  filter_upwards [Ioi_mem_nhds hn.2, Ioi_mem_nhds hp.2] with v hv hw
  exact ⟨⟨n,⟨hn.1,hv⟩,ne⟩,⟨p,⟨hp.1,hw⟩,pe⟩⟩

/-- The factor of the primitive after removing x, in the height coordinate. -/
def cubic (a b c h : ℝ) := (2*h)^3 + a*(2*h)^2 + b*(2*h) + c

theorem phi_factor (hh : 0 ≤ t) :
    phi ε a b c t = ε * Real.sqrt (2*t) * cubic a b c t := by
  let x := Real.sqrt (2*t)
  have hs : x^2 = 2*t := Real.sq_sqrt (by linarith)
  change ε * F a b c x = ε * x * cubic a b c t
  unfold F cubic
  rw [← hs]
  ring

/-- The third finite difference of a monic cubic precludes a zero interval. -/
theorem phi_nonflat (hε : 0 < ε) (ht : 0 < t) :
    ∃ h ∈ Ioo 0 t, phi ε a b c h ≠ 0 := by
  by_contra! h
  have root (v : ℝ) (hv : 0 < v) (htv : v < t) : cubic a b c v = 0 := by
    have he := h v ⟨hv,htv⟩
    rw [phi_factor hv.le] at he
    exact (mul_eq_zero.mp he).resolve_left
      (mul_pos hε (Real.sqrt_pos.mpr (by linarith))).ne'
  have h₁ := root (t/5) (by linarith) (by linarith)
  have h₂ := root (2*t/5) (by linarith) (by linarith)
  have h₃ := root (3*t/5) (by linarith) (by linarith)
  have h₄ := root (4*t/5) (by linarith) (by linarith)
  unfold cubic at *
  linarith only [h₁,h₂,h₃,h₄,pow_pos ht 3]

/-- A monotone function attaining equal endpoint values is locally
constant at all interior points. -/
theorem flat_on_interval {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc l r)) (he : g l = g r)
    (hd : ∀ v ∈ Ioo l r, DifferentiableAt ℝ g v)
    (hs : ∀ v ∈ Ioo l r, 0 ≤ deriv g v) {p : ℝ} (hp : p ∈ Ioo l r) :
    deriv g p = 0 := by
  have hm : MonotoneOn g (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) hc
    · rw [interior_Icc]
      exact fun v hv => (hd v hv).differentiableWithinAt
    · rw [interior_Icc]
      exact hs
  have eq : g =ᶠ[𝓝 p] fun _ => g l := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with v hv
    have hvr := Ioo_subset_Icc_self hv
    have hlr := hv.1.le.trans hv.2.le
    exact (le_trans (hm hvr (right_mem_Icc.mpr hlr) hv.2.le) he.ge).antisymm
      (hm (left_mem_Icc.mpr hlr) hvr hv.1.le)
  exact eq.deriv_eq.trans (hasDerivAt_const p (g l)).deriv

theorem ClosedGraph.both_signs (G : ClosedGraph ε a b c u l r)
    (pk : Peak ε a b c u l r z) (hε : 0 < ε) (he : l^2 = r^2) :
    u z ∈ eligible ε a b c := by
  obtain ⟨h,hh,hne⟩ := phi_nonflat (a:=a) (b:=b) (c:=c) hε pk.positive
  obtain ⟨q,⟨hq,hu⟩,_⟩ := pk.lowerHit h hh
  have qi : q ∈ Ioo l r := ⟨hq.1, hq.2.trans pk.inside.2⟩
  have aux (j : ℝ) (hj : j ≠ 0) : ∃ v ∈ Ioo 0 (u z), j * phi ε a b c v < 0 := by
    by_contra! hn
    have sign (v : ℝ) (hv : v ∈ Ioo l r) : 0 ≤ j * phi ε a b c (u v) := by
      by_cases h' : v = z
      · subst v
        have he' : ContinuousAt (fun x => j * phi ε a b c x) (u z) :=
          continuousAt_const.mul (phi_derivative pk.positive).continuousAt
        exact ge_of_tendsto (he'.continuousWithinAt (s := Iio (u z))).tendsto
          ((eventually_mem_set.mpr (Ioo_mem_nhdsLT pk.positive)).mono hn)
      exact hn _ ⟨(G.interior v hv).1,pk.maximum v (Ioo_subset_Icc_self hv) h'⟩
    let g := fun v => j * (u v + v^2/2)
    have hc : ContinuousOn g (Icc l r) :=
      continuousOn_const.mul (G.cont.add ((continuousOn_id.pow 2).div_const 2))
    have e : g l = g r := by simp [g,G.lower,G.upper,he]
    have hd (v : ℝ) (hv : v ∈ Ioo l r) :
        HasDerivAt g (j * phi ε a b c (u v)) v := by
      convert! ((G.interior v hv).2.fun_add ((hasDerivAt_pow 2 v).div_const 2)).const_mul j using 1
      norm_num
    have hf := flat_on_interval hc e (fun v hv => (hd v hv).differentiableAt)
      (fun v hv => (hd v hv).deriv.symm ▸ sign v hv) qi
    rw [(hd q qi).deriv,hu] at hf
    exact (mul_ne_zero hj hne) hf
  obtain ⟨n,hn,hn'⟩ := aux 1 one_ne_zero
  obtain ⟨p,hp,hp'⟩ := aux (-1) (by norm_num)
  exact ⟨⟨n,hn,by simpa using hn'⟩, ⟨p,hp,by simpa using hp'⟩⟩

end
end Septic.Physical
end
