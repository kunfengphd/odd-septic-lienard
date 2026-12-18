import OddRootsParity

/-! Root multiplicity in the three coordinates of Appendix D.
At the origin the square map has order two. Division by the square
root for the height derivative is used only at strictly positive height. -/
open Set Filter Rotor.AnalyticFlow Rotor.OddJet T35.Shape
open scoped Topology ContDiff ENat
noncomputable section
namespace Rotor.OddRoots

variable {f : ℝ → ℝ} {x h ε : ℝ}

theorem square_order (hx : x ≠ 0) :
    analyticOrderAt (fun y => f (y^2)) x = analyticOrderAt f (x^2) := by
  have ha : AnalyticAt ℝ (fun y : ℝ => y^2) x := analyticAt_id.pow 2
  apply analyticOrderAt_comp_of_deriv_ne_zero (f := f) ha
  change deriv ((fun y : ℝ => y)^2) x ≠ 0
  rw [((hasDerivAt_id' x).pow 2).deriv]
  simp [hx]

theorem origin_square_order (hf : AnalyticAt ℝ f 0) :
    analyticOrderAt (fun y => f (y^2)) 0 = analyticOrderAt f 0 * 2 := by
  let g : ℝ → ℝ := id^2
  have h0 : g 0 = 0 := by simp [g]
  have hg : AnalyticAt ℝ g 0 := analyticAt_id.pow 2
  have h' : AnalyticAt ℝ f (g 0) := by rwa [h0]
  have he : (fun x => g x - g 0) = g := by simp [h0]
  have ho : analyticOrderAt g 0 = 2 := by
    rw [show g = (id : ℝ → ℝ)^2 from rfl,analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
    norm_num
  change analyticOrderAt (f ∘ g) 0 = _
  rw [h'.analyticOrderAt_comp hg,he,h0,ho]

theorem twice_order (f : ℝ → ℝ) (h : ℝ) :
    analyticOrderAt (fun y => f (2*y)) h = analyticOrderAt f (2*h) := by
  have ha : AnalyticAt ℝ (fun y : ℝ => 2*y) h := analyticAt_const.mul analyticAt_id
  apply analyticOrderAt_comp_of_deriv_ne_zero (f := f) ha
  rw [((hasDerivAt_id' h).const_mul (2:ℝ)).deriv]
  norm_num

theorem force_order_scaled (l : Tail) (a b c : ℝ) (hε : 0 < ε) (x : ℝ) :
    analyticOrderAt (deriv (friction l (ε,a,b,c))) x =
      analyticOrderAt (fun y => P l a b c (y^2)) x := by
  have he : deriv (friction l (ε,a,b,c)) =
      (fun _ : ℝ => ε) * (fun y => P l a b c (y^2)) :=
    funext (fun y => (friction_derivative l ε a b c y).deriv)
  have ha : AnalyticAt ℝ (fun _ : ℝ => ε) x := analyticAt_const
  have hs : AnalyticAt ℝ (fun y : ℝ => y^2) x := analyticAt_id.pow 2
  have hb : AnalyticAt ℝ (fun y => P l a b c (y^2)) x :=
    (analytic_P l a b c (x^2)).comp (f := fun y : ℝ => y^2) hs
  rw [he,analyticOrderAt_mul ha hb,ha.analyticOrderAt_eq_zero.mpr hε.ne',zero_add]

theorem force_order (l : Tail) (a b c : ℝ) (hε : 0 < ε) (hx : x ≠ 0) :
    analyticOrderAt (deriv (friction l (ε,a,b,c))) x = analyticOrderAt (P l a b c) (x^2) :=
  (force_order_scaled l a b c hε x).trans (square_order hx)

theorem force_origin_order (l : Tail) (a b c : ℝ) (hε : 0 < ε) :
    analyticOrderAt (deriv (friction l (ε,a,b,c))) 0 = analyticOrderAt (P l a b c) 0 * 2 :=
  (force_order_scaled l a b c hε 0).trans (origin_square_order (analytic_P l a b c 0))

theorem k_order (hε : 0 < ε) (hh : 0 < h) (hf : AnalyticAt ℝ f (2*h)) :
    analyticOrderAt (k ε f) h = analyticOrderAt f (2*h) := by
  let w : ℝ → ℝ := fun y => ε / Real.sqrt (2*y)
  have h₂ := mul_pos two_pos hh
  have hs : AnalyticAt ℝ (fun y : ℝ => Real.sqrt (2*y)) h :=
    ((show ContDiffAt ℝ ω (fun y : ℝ => 2*y) h by fun_prop).sqrt h₂.ne').analyticAt
  have hw : AnalyticAt ℝ w h := analyticAt_const.div hs (Real.sqrt_pos.mpr h₂).ne'
  have hn : w h ≠ 0 := (div_pos hε (Real.sqrt_pos.mpr h₂)).ne'
  have ha : AnalyticAt ℝ (fun y : ℝ => 2*y) h := analyticAt_const.mul analyticAt_id
  have hb : AnalyticAt ℝ (fun y => f (2*y)) h := hf.comp ha
  have he : k ε f = w * (fun y => f (2*y)) := by
    funext y
    simp only [k,Pi.mul_apply,w,div_eq_mul_inv]
    ring
  rw [he,analyticOrderAt_mul hw hb,hw.analyticOrderAt_eq_zero.mpr hn,zero_add,twice_order]

theorem height_order (l : Tail) (a b c : ℝ) (hε : 0 < ε) (hh : 0 < h) :
    analyticOrderAt (deriv (heightLaw l ε a b c)) h =
      analyticOrderAt (P l a b c) (2*h) := by
  have he : deriv (heightLaw l ε a b c) =ᶠ[𝓝 h] k ε (P l a b c) :=
    (lt_mem_nhds hh).mono (fun _ hy => (height_derivative l ε a b c hy).deriv)
  exact (analyticOrderAt_congr he).trans (k_order hε hh (analytic_P _ _ _ _ _))

theorem fifth_coordinates (hε : 0 < ε) :
    analyticOrderAt (deriv (friction exampleTail (ε,-2,5/3,-1))) 1 = 5 ∧
    analyticOrderAt (k ε (P exampleTail (-2) (5/3) (-1))) (1/2) = 5 ∧
    analyticOrderAt (deriv (heightLaw exampleTail ε (-2) (5/3) (-1))) (1/2) = 5 := by
  have he := fifth_example.2.2.2.2.2.2
  have hp : (0:ℝ) < 1/2 := by norm_num
  rw [force_order _ _ _ _ hε one_ne_zero,one_pow,
    k_order hε hp (analytic_P _ _ _ _ _),height_order _ _ _ _ hε hp,
    mul_div_cancel₀ _ two_ne_zero]
  exact ⟨he,he,he⟩

end Rotor.OddRoots
end
