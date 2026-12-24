import IGBlueprint.Lib.N79_1PosTubCht
import IGBlueprint.Lib.N27_3_Flat
import IGBlueprint.Lib.N79_2EdgeArg

/-!
# `TubeMeanStep`: the turn between two boundary points

`f` is holomorphic and injective on the half-plane and `A` is an argument of `f'`. `Theta` is a continuous argument of the difference quotient
`(f z - f w) / (z - w)` on `H × H` which is `A` on the diagonal. If the image lies on one side of the tangent at a boundary point `x`, then
`Theta` is the principal argument, seen from the direction at `x`, when one point is near `x` (`near_point`). Two such boundary points are compared at a
pair with one point near each: `turn_eq`. This fixes the multiple of `2π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Ftm

open IGBlueprint IGBlueprint.Lib.N4_5

/-- The difference quotient. -/
def quo (f : ℂ → ℂ) (z w : ℂ) : ℂ := dslope f w z

variable {f : ℂ → ℂ} {A : ℂ → ℝ}

theorem quo_ne {z w : ℂ} (h : z ≠ w) : quo f z w = (f z - f w) / (z - w) := by
  unfold quo; rw [dslope_of_ne _ h, slope_def_field]

theorem quo_self (z : ℂ) : quo f z z = deriv f z := dslope_same _ _

theorem quo_symm (z w : ℂ) : quo f z w = quo f w z := by
  rcases eq_or_ne z w with rfl | h
  · rfl
  · rw [quo_ne h, quo_ne h.symm, ← neg_div_neg_eq]; congr 1 <;> ring

theorem convex_H : Convex ℝ H := convex_halfSpace_im_gt 0

/-- The mean value formula. -/
theorem quo_int (hd : DifferentiableOn ℂ f H) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    quo f z w = ∫ t in (0 : ℝ)..1, deriv f (w + t * (z - w)) := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, w + t * (z - w) ∈ H := fun t ht => by
    have := convex_H hw hz (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  have hdc : ContinuousOn (deriv f) H := (hd.deriv isOpen_QH).continuousOn
  have hcont : ContinuousOn (fun t : ℝ => deriv f (w + t * (z - w))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hdc.comp (by fun_prop) hseg
  rcases eq_or_ne z w with rfl | h
  · simp [quo_self]
  · have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (w + t * (z - w)) / (z - w)) (deriv f (w + t * (z - w))) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt f (deriv f (w + t * (z - w))) (w + (t : ℂ) * (z - w)) :=
        ((hd _ (hseg t ht)).differentiableAt (isOpen_QH.mem_nhds (hseg t ht))).hasDerivAt
      have h2 : HasDerivAt (fun t : ℂ => w + t * (z - w)) (z - w) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const (z - w)).const_add w
      have h3 := ((h1.comp (t : ℂ) h2).div_const (z - w)).comp_ofReal
      rwa [mul_div_cancel_right₀ _ (sub_ne_zero.2 h)] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable, quo_ne h]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero, add_sub_cancel]
    rw [sub_div]

theorem quo_ne_zero (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) : quo f z w ≠ 0 := by
  rcases eq_or_ne z w with rfl | h
  · rw [quo_self]; exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_QH hd hi hz
  · rw [quo_ne h]; exact div_ne_zero (sub_ne_zero.2 fun e => h (hi hz hw e)) (sub_ne_zero.2 h)

/-- The quotient is continuous on `H × H`, also at the diagonal. -/
theorem quo_cont (hd : DifferentiableOn ℂ f H) : ContinuousOn (fun p : ℂ × ℂ => quo f p.1 p.2) (H ×ˢ H) := by
  have hdc : ContinuousOn (deriv f) H := (hd.deriv isOpen_QH).continuousOn
  have hseg : ∀ x : (H ×ˢ H : Set (ℂ × ℂ)) × (Icc (0 : ℝ) 1), (x.1 : ℂ × ℂ).2 + ((x.2 : ℝ) : ℂ) * ((x.1 : ℂ × ℂ).1 - (x.1 : ℂ × ℂ).2) ∈ H := by
    rintro ⟨⟨⟨z, w⟩, hz, hw⟩, t, ht⟩
    have := convex_H hw hz (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun p : (H ×ˢ H : Set (ℂ × ℂ)) =>
      ∫ t in (0 : ℝ)..1, deriv f ((p : ℂ × ℂ).2 + ((projIcc 0 1 zero_le_one t : ℝ) : ℂ) * ((p : ℂ × ℂ).1 - (p : ℂ × ℂ).2)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume) ?_ 0 1
    refine hdc.comp_continuous (f := fun x : (H ×ˢ H : Set (ℂ × ℂ)) × ℝ =>
      (x.1 : ℂ × ℂ).2 + ((projIcc 0 1 zero_le_one x.2 : ℝ) : ℂ) * ((x.1 : ℂ × ℂ).1 - (x.1 : ℂ × ℂ).2)) ?_ fun x => hseg (x.1, projIcc 0 1 zero_le_one x.2)
    have : Continuous fun t : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
    fun_prop
  refine h1.congr fun p => ?_
  show _ = quo f (p : ℂ × ℂ).1 (p : ℂ × ℂ).2
  rw [quo_int hd p.2.1 p.2.2]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [projIcc_of_mem zero_le_one ht]

/-- Two continuous functions on a connected set which differ by multiples of `2π` differ by one multiple. -/
theorem two_pi_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {g : X → ℝ} (hg : ContinuousOn g S)
    (h : ∀ x ∈ S, ∃ k : ℤ, g x = k * (2 * π)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : g x = g y := by
  have hi : IsPreconnected ((fun x => ((g x : ℝ) : ℂ)) '' S) := hS.image _ (Complex.continuous_ofReal.comp_continuousOn hg)
  have := N79_2.const_of_two_pi hi (h := Complex.re) Complex.continuous_re.continuousOn (by
    rintro _ ⟨z, hz, rfl⟩; simpa using h z hz) _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simpa using this

/-- **The argument of the difference quotient**, equal to the given argument of the derivative on the diagonal. -/
theorem exists_theta (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hA : Lift H f A) : ∃ T : ℂ → ℂ → ℝ,
    ContinuousOn (fun p : ℂ × ℂ => T p.1 p.2) (H ×ˢ H) ∧ (∀ z ∈ H, ∀ w ∈ H, ArgOf (T z w) (quo f z w)) ∧ (∀ z ∈ H, T z z = A z) ∧
      ∀ z ∈ H, ∀ w ∈ H, T z w = T w z := by
  classical
  set S : Set (ℂ × ℂ) := H ×ˢ H with hS
  have hSc : Convex ℝ S := convex_H.prod convex_H
  have hSo : IsOpen S := isOpen_QH.prod isOpen_QH
  have hI : (Complex.I : ℂ) ∈ H := by show 0 < (Complex.I : ℂ).im; simp
  have : ContractibleSpace S := hSc.contractibleSpace ⟨(Complex.I, Complex.I), hI, hI⟩
  have : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := N27_3.exists_log_lift (X := S) ⟨S.domRestrict fun p => quo f p.1 p.2, (quo_cont hd).domRestrict⟩
    fun p => quo_ne_zero hd hi p.2.1 p.2.2
  set L : ℂ × ℂ → ℝ := fun p => if h : p ∈ S then (F ⟨p, h⟩).im else 0 with hL
  have hLc : ContinuousOn L S := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Complex.continuous_im.comp F.continuous).congr fun x => ?_
    simp only [domRestrict_apply, hL, dite_eq_left x.2, Function.comp]
  have hLa : ∀ p ∈ S, ArgOf (L p) (quo f p.1 p.2) := fun p hp => by
    simp only [hL, dite_eq_left hp]
    exact N79_2.argOf_of_exp (k := 0) (hF ⟨p, hp⟩) (by simp)
  have hdiag : ∀ z ∈ H, ∃ k : ℤ, L (z, z) - A z = k * (2 * π) := fun z hz => by
    have h1 := hLa (z, z) ⟨hz, hz⟩
    rw [quo_self] at h1
    exact N79_2.argOf_sub h1 (hA.2 z hz)
  have hdc : ContinuousOn (fun z => L (z, z) - A z) H :=
    (hLc.comp (f := fun z : ℂ => (z, z)) (by fun_prop) fun z hz => ⟨hz, hz⟩).sub hA.1
  obtain ⟨k, hk⟩ := hdiag _ hI
  have hdk : ∀ z ∈ H, L (z, z) - A z = k * (2 * π) := fun z hz => (two_pi_const isPreconnected_QH hdc hdiag hz hI).trans hk
  refine ⟨fun z w => L (z, w) - k * (2 * π), hLc.sub continuousOn_const, fun z hz w hw => ?_, fun z hz => by linarith [hdk z hz], fun z hz w hw => ?_⟩
  · obtain ⟨h1, h2⟩ := hLa (z, w) ⟨hz, hw⟩
    refine ⟨h1, ?_⟩
    have := N79_2.cis_add_int (L (z, w)) (-k)
    show quo f z w = (‖quo f z w‖ : ℂ) * cis (L (z, w) - k * (2 * π))
    rw [show L (z, w) - k * (2 * π) = L (z, w) + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring, this]; exact h2
  · have hsw : ContinuousOn (fun p : ℂ × ℂ => L p - L (p.2, p.1)) S :=
      hLc.sub (hLc.comp (f := fun p : ℂ × ℂ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hp.2, hp.1⟩)
    have h1 := two_pi_const hSc.isPreconnected hsw (fun p hp => by
      have a1 := hLa p hp
      have a2 := hLa (p.2, p.1) ⟨hp.2, hp.1⟩
      rw [quo_symm] at a2
      exact N79_2.argOf_sub a1 a2) (x := (z, w)) (y := (z, z)) ⟨hz, hw⟩ ⟨hz, hz⟩
    simp only [sub_self] at h1
    linarith

end IGBlueprint.Lib.N79_1Pos.Ftm
