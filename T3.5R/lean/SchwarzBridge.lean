import SchwarzJet

/-! Local third variations imply the two transport identities in D4.
The lower chart uses squared speed divided by two as the dependent variable.
In the upper chart that role is played by height, with ordinate as independent
variable. Derivatives in the two charts below are evaluated along height. -/
open Set MeasureTheory
open T35.SchwarzIntegral T35.SchwarzLow T35.SchwarzJet
noncomputable section
namespace T35.SchwarzBridge

structure Triple where
  p : ℝ → ℝ
  q : ℝ → ℝ
  r : ℝ → ℝ

def Triple.N (J : Triple) (x : ℝ) := J.q x / J.p x
def Triple.S (J : Triple) (x : ℝ) := J.r x / J.p x - (3/2)*(J.N x)^2

/-- Three variations of a scalar equation along an independent variable
whose derivative with respect to height is v. The coefficient a is the
first state derivative of the scalar field, b the second, c the third. -/
structure Laws (J : Triple) (x a b c v : ℝ) : Prop where
  nz : J.p x ≠ 0
  one : HasDerivAt J.p (v * (a * J.p x)) x
  two : HasDerivAt J.q (v * (b * J.p x ^ 2 + a * J.q x)) x
  three : HasDerivAt J.r (v * (c * J.p x ^ 3 + 3*b*J.p x*J.q x + a*J.r x)) x

theorem Laws.normalize {J : Triple} {x a b c v : ℝ} (h : Laws J x a b c v) :
    HasDerivAt J.N (v*b*J.p x) x ∧ HasDerivAt J.S (v*c*J.p x^2) x := by
  have hp := h.nz
  have hn : HasDerivAt J.N (v*b*J.p x) x := by
    convert h.two.div h.one hp using 1 <;> first | rfl | (field_simp; ring)
  have hr : HasDerivAt (fun z => J.r z / J.p z) (v*(c*J.p x^2+3*b*J.q x)) x := by
    convert h.three.div h.one hp using 1 <;> first | rfl | (field_simp; ring)
  refine ⟨hn,?_⟩
  convert hr.sub ((hn.pow 2).const_mul (3/2)) using 1 <;> first | rfl | (simp only [Triple.N,Nat.cast_ofNat,Nat.reduceSub]; field_simp; ring)

structure Regular (J : Triple) (s t : ℝ) : Prop where
  cp : ContinuousOn J.p (Icc s t)
  cq : ContinuousOn J.q (Icc s t)
  cr : ContinuousOn J.r (Icc s t)
  nz : ∀ x ∈ Icc s t, J.p x ≠ 0

theorem Regular.N {J : Triple} {s t : ℝ} (h : Regular J s t) :
    ContinuousOn J.N (Icc s t) := h.cq.div h.cp h.nz
theorem Regular.S {J : Triple} {s t : ℝ} (h : Regular J s t) :
    ContinuousOn J.S (Icc s t) :=
  (h.cr.div h.cp h.nz).sub (continuousOn_const.mul (h.N.pow 2))

theorem split_integral {d t δ : ℝ} {g h f k : ℝ → ℝ} (hd : 0 ≤ d) (ht : d ≤ t)
    (cg : ContinuousOn g (Icc 0 d)) (ch : ContinuousOn h (Icc d t))
    (dg : ∀ x ∈ Ioo 0 d, HasDerivAt g (f x) x)
    (dh : ∀ x ∈ Ioo d t, HasDerivAt h (-(k x)) x)
    (fi : IntervalIntegrable f volume 0 d) (ki : IntervalIntegrable k volume d t)
    (join : g d = h d + δ) (stop : h t = 0) :
    g 0 = δ + (∫ x in d..t, k x) - ∫ x in 0..d, f x := by
  have lo := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd cg dg fi
  have up : (∫ x in d..t, -k x) = h t - h d :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht ch dh ki.neg
  rw [intervalIntegral.integral_neg] at up
  linarith

/-- Before the change of chart the two signed laws for X are
X_h = -1 ∓ K sqrt(2X).  The third variations are taken at fixed h. -/
structure Lower (J : Triple) (d : ℝ) (A U K : ℝ → ℝ) : Prop where
  reg : Regular J 0 d
  first : ∀ x ∈ Ioo 0 d, J.p x = A x * U x
  law : ∀ x ∈ Ioo 0 d,
    Laws J x (-K x/A x) (K x/A x^3) (-3*K x/A x^5) 1

/-- In the height chart h_y = φ(h) - y. On a branch parametrize the
ordinate by height. Thus v is dy/dh and v p is signed U or V. -/
structure Upper (J : Triple) (d t : ℝ) (P U K l l' : ℝ → ℝ) : Prop where
  reg : Regular J d t
  first : ∀ x ∈ Ioo d t, J.p x = P x
  law : ∀ x ∈ Ioo d t, ∃ v, v * J.p x = U x ∧ Laws J x (K x) (l x) (l' x) v

variable {d t : ℝ} {φ A B U V K P Q l l' : ℝ → ℝ} {J H : Triple}

theorem Lower.rates (h : Lower J d A U K) {x : ℝ} (hx : x ∈ Ioo 0 d) (ha : 0 < A x) :
    HasDerivAt J.N (K x*(U x/A x^2)) x ∧
    HasDerivAt J.S (-3*K x*(U x^2/A x^3)) x := by
  obtain ⟨hn,hs⟩ := (h.law x hx).normalize
  rw [h.first x hx] at hn hs
  constructor
  · convert hn using 1
    field_simp
  · convert hs using 1
    field_simp

theorem Upper.rates (h : Upper J d t P U K l l') {x : ℝ} (hx : x ∈ Ioo d t) :
    HasDerivAt J.N (l x*U x) x ∧ HasDerivAt J.S (l' x*(P x*U x)) x := by
  obtain ⟨v,hv,hj⟩ := h.law x hx
  obtain ⟨hn,hs⟩ := hj.normalize
  rw [← hv, ← h.first x hx]
  constructor
  · convert hn using 1
    ring
  · convert hs using 1
    ring

theorem weight_int (hd : 0 ≤ d) (L : Side 0 d φ A U) (R : Side 0 d (-φ) B V)
    (hi : IntervalIntegrable K volume 0 d) (j : ℕ) :
    IntervalIntegrable (fun x => K x * weight A B U V j x) volume 0 d := by
  have cw : ContinuousOn (weight A B U V j) (uIcc 0 d) := by
    rw [uIcc_of_le hd]
    exact ((L.cu.pow j).div (L.ca.pow (j+1)) (fun x hx => (pow_pos (L.ap x hx) _).ne')).add
      ((R.cu.pow j).div (R.ca.pow (j+1)) (fun x hx => (pow_pos (R.ap x hx) _).ne'))
  exact hi.mul_continuousOn cw

/-- Local information at the interface. Equality of first and second
variations implies continuity of the logarithmic slope. In the third
variation the moving endpoint contributes the stated signed correction. -/
structure Join (J H : Triple) (d c : ℝ) : Prop where
  first : J.p d = H.p d
  second : J.q d = H.q d
  third : J.r d = H.r d + H.p d * c

theorem Join.rules {c : ℝ} (h : Join J H d c) (hp : H.p d ≠ 0) :
    J.N d = H.N d ∧ J.S d = H.S d + c := by
  have hn : J.N d = H.N d := by rw [Triple.N,Triple.N,h.first,h.second]
  refine ⟨hn,?_⟩
  rw [Triple.S,Triple.S,hn,h.first,h.third]
  field_simp
  ring

variable {M W : Triple}

structure Variation (d t : ℝ) (φ K l l' A B P Q U V : ℝ → ℝ) (J H M W : Triple) : Prop where
  plus : Side 0 d φ A U
  minus : Side 0 d (-φ) B V
  curve : Pair d t (-K) P Q U V
  lx : Lower J d A U K
  ly : Lower H d B V (-K)
  ux : Upper M d t P (-U) K l l'
  uy : Upper W d t Q V K l l'
  left : Join J M d (l d * (P d * U d))
  right : Join H W d (-(l d * (Q d * V d)))
  topN : M.N t = W.N t
  topS : M.S t = W.S t

variable (G : Variation d t φ K l l' A B P Q U V J H M W)
include G

theorem bottom {x : ℝ} (hx : x ∈ Ioo 0 d) :
    HasDerivAt (J.N-H.N) (K x * weight A B U V 1 x) x ∧
    HasDerivAt (J.S-H.S) (-3 * (K x * weight A B U V 2 x)) x := by
  obtain ⟨a,b⟩ := G.lx.rates hx (G.plus.ap _ (Ioo_subset_Icc_self hx))
  obtain ⟨c,e⟩ := G.ly.rates hx (G.minus.ap _ (Ioo_subset_Icc_self hx))
  constructor
  · convert a.sub c using 1 <;> first | rfl | (simp only
      [weight,Pi.neg_apply,pow_one,Nat.reduceAdd]; ring)
  · convert b.sub e using 1 <;> first | rfl | (simp only [weight,Pi.neg_apply,Nat.reduceAdd]; ring)

theorem top {x : ℝ} (hx : x ∈ Ioo d t) :
    HasDerivAt (M.N-W.N) (-(l x*(U x+V x))) x ∧
    HasDerivAt (M.S-W.S) (-(l' x*density P Q U V x)) x := by
  obtain ⟨a,b⟩ := G.ux.rates hx
  obtain ⟨c,e⟩ := G.uy.rates hx
  constructor
  · convert a.sub c using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)
  · convert b.sub e using 1 <;> first | rfl | (simp only [density,Pi.neg_apply]; ring)

/-- Recover both transport identities, without assuming either integral
identity or differentiating an improper integral with a moving endpoint. -/
theorem identities (hd : 0 ≤ d) (ht : d ≤ t)
    (hi : IntervalIntegrable K volume 0 d)
    (cl : ContinuousOn l (Icc d t)) (cl' : ContinuousOn l' (Icc d t)) :
    J.N 0 - H.N 0 = (∫ x in d..t, l x * (U x + V x)) -
      (∫ x in 0..d, K x * weight A B U V 1 x) ∧
    J.S 0 - H.S 0 = 3*(∫ x in 0..d, K x * weight A B U V 2 x) +
      l d*density P Q U V d + (∫ x in d..t, l' x * density P Q U V x) := by
  obtain ⟨iu,ip⟩ := G.curve.a.integrable ht
  obtain ⟨iv,iq⟩ := G.curve.b.integrable ht
  obtain ⟨ln,ls⟩ := G.left.rules (G.ux.reg.nz d (left_mem_Icc.mpr ht))
  obtain ⟨rn,rs⟩ := G.right.rules (G.uy.reg.nz d (left_mem_Icc.mpr ht))
  have il : IntervalIntegrable (fun x => l x * (U x + V x)) volume d t :=
    (iu.add iv).continuousOn_mul (g := l) (by rw [uIcc_of_le ht]; exact cl)
  have ij : IntervalIntegrable (fun x => l' x * density P Q U V x) volume d t :=
    (ip.add iq).continuousOn_mul (g := l') (by rw [uIcc_of_le ht]; exact cl')
  constructor
  · have e := split_integral (δ := 0) hd ht (G.lx.reg.N.sub G.ly.reg.N)
      (G.ux.reg.N.sub G.uy.reg.N) (fun _ hx => (bottom G hx).1)
      (fun _ hx => (top G hx).1) (weight_int hd G.plus G.minus hi 1) il
      (by simp only [Pi.sub_apply,ln,rn,add_zero]) (by simp only [Pi.sub_apply,G.topN,sub_self])
    simpa only [Pi.sub_apply,zero_add] using e
  · have i₂ : IntervalIntegrable (fun x => -3*(K x*weight A B U V 2 x)) volume 0 d :=
      (weight_int hd G.plus G.minus hi 2).const_mul (-3)
    have e := split_integral (δ := l d*density P Q U V d) hd ht (G.lx.reg.S.sub G.ly.reg.S)
      (G.ux.reg.S.sub G.uy.reg.S) (fun _ hx => (bottom G hx).2)
      (fun _ hx => (top G hx).2) i₂ ij
      (by simp only [Pi.sub_apply,ls,rs,density]; ring)
      (by simp only [Pi.sub_apply,G.topS,sub_self])
    simp only [Pi.sub_apply, intervalIntegral.integral_const_mul] at e
    linarith only [e]

def transport {D₁ Z₀ : ℝ} (hd : 0 ≤ d) (ht : d ≤ t)
    (hi : IntervalIntegrable K volume 0 d)
    (cl : ContinuousOn l (Icc d t)) (cl' : ContinuousOn l' (Icc d t))
    (axisN : D₁ = J.N 0 - H.N 0) (axisS : Z₀ = J.S 0 - H.S 0) :
    Transport d t φ K l l' D₁ Z₀ := by
  obtain ⟨hn,hs⟩ := identities G hd ht hi cl cl'
  exact ⟨A,B,U,V,P,Q,G.plus,G.minus,G.curve,axisN.trans hn,axisS.trans hs⟩

end T35.SchwarzBridge
end
