import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N40_2RepSld
import IGBlueprint.Lib.N40_2RepGrm
import IGBlueprint.Lib.N27_3K8Ref

/-!
# Node 40.2, repaired form: the origin ray under a slide far from a window

`origin_slide`: let the slide `f` be supported off the closure of the window `V`. Almost surely the origin ray of the slid
field agrees until its exit from `V` with the origin ray of the field, up to the integer by which the fields differ on `V`.
This is the locality of the ray from the origin (node 25.1).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (SamePast slide slide_reduce measurable_slide map_slide dirFld tiltW)
open IGBlueprint.Lib.N25_1Fin

/-! ### Events which are known from an invariant σ-algebra -/

section Known
variable {Ω : Type} {L H O A : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A local σ-algebra which is known from the whole field is known from the field in the window. -/
theorem le_com_of_locS [IsProbabilityMeasure P] (hO : O ≤ H) (hH : H ≤ mΩ)
    (h : LocS H O A P) (hA : A ≤ H) : A ≤ Com O P := by
  intro D hD
  have h1 := ((locS_iff hO hH).1 h).2 D hD
  have h2 : cp H P D = D.indicator fun _ => (1 : ℝ) :=
    condExp_of_stronglyMeasurable hH (stronglyMeasurable_const.indicator (hA D hD))
      ((integrable_const 1).indicator (hH _ (hA D hD)))
  rw [h2] at h1
  obtain ⟨g, hg, hgD⟩ := h1
  refine ⟨g ⁻¹' {1}, hg.measurable (measurableSet_singleton 1), ?_⟩
  filter_upwards [hgD] with x hx
  show x ∈ D ↔ g x = 1
  rw [← hx]
  by_cases hxD : x ∈ D
  · simp [hxD]
  · simp [hxD]

/-- What is known from an invariant σ-algebra does not change. -/
theorem com_fix {τ : Ω → Ω} (hq : ∀ q : Ω → Prop, (∀ᵐ x ∂P, q x) → ∀ᵐ x ∂P, q (τ x))
    (hL : ∀ B, MeasurableSet[L] B → ∀ x, τ x ∈ B ↔ x ∈ B) {g : Ω → ℝ} (hg : Measurable[Com L P] g) :
    ∀ᵐ x ∂P, g (τ x) = g x := by
  have h1 : ∀ q : ℚ, ∃ B, MeasurableSet[L] B ∧ ∀ᵐ x ∂P, x ∈ g ⁻¹' Iio (q : ℝ) ↔ x ∈ B := fun q => hg measurableSet_Iio
  choose B hB hgB using h1
  have h2 := ae_all_iff.2 hgB
  filter_upwards [h2, hq _ h2] with x h3 h4
  have h5 : ∀ q : ℚ, g (τ x) < q ↔ g x < q := fun q => (h4 q).trans ((hL _ (hB q) x).trans (h3 q).symm)
  refine le_antisymm (le_of_forall_rat_lt_imp_le fun q hq' => ?_) (le_of_forall_rat_lt_imp_le fun q hq' => ?_)
  · exact not_lt.1 fun h => absurd ((h5 q).2 h) (not_lt.2 hq'.le)
  · exact not_lt.1 fun h => absurd ((h5 q).1 h) (not_lt.2 hq'.le)
end Known

/-! ### Slides -/

variable {r : ℝ} {f : ℂ → ℝ} {V O : Window} {K : Set ℂ}

/-- The slides preserve the null sets. -/
theorem slide_ae (hr : 0 < r) (f : zsSub (K : Set ℂ)) {q : WPField r → Prop} (h : ∀ᵐ x ∂wpField r, q x) :
    ∀ᵐ x ∂wpField r, q (slide (regular ⊤ f.1) x) := by
  have hW := (N22_1Fin.isWPField_wpField hr).1
  let f' : zsSub ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) := ⟨f.1, f.2.1, f.2.2.1, fun _ _ => trivial⟩
  have e : regular ⊤ f.1 = dirFld ⊤ f' 1 := by rw [dirFld_eq, one_smul]
  rw [e]
  refine ae_of_ae_map (measurable_slide (V := ⊤) hr (dirFld ⊤ f' 1)).aemeasurable ?_
  rw [map_slide hr]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- The slid field is the field with the function and a multiple of the period added. -/
theorem slide_rep (f : ℂ → ℝ) (hr : 0 < r) (x : WPField r) :
    ∃ m : ℤ, (slide (regular ⊤ f) x).rep = shift (x.rep + regular ⊤ f) (-(m * r)) := by
  obtain ⟨m, hm⟩ := N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (slide (regular ⊤ f) x))
  refine ⟨m, ?_⟩
  rw [hm, N25_2Pin.shift_shift, add_neg_cancel]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply]; ring

theorem regular_zero_of_far (hf : Continuous f) (h : ∀ z ∈ points O, f z = 0) :
    restrictField O (regular ⊤ f) = 0 := by
  rw [N4_1.restrictField_regular le_top (hf.locallyIntegrable.locallyIntegrableOn _)]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2.regular_apply (hf.locallyIntegrable.locallyIntegrableOn _)]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ points O
  · show f z * φ z = 0; rw [h z hz, zero_mul]
  · show f z * φ z = 0
    rw [image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h'), mul_zero]

/-- The field in a window away from the function. -/
theorem restrict_sld (hf : Continuous f) (h : ∀ z ∈ points O, f z = 0) (g : PlaneField) (a : ℝ) :
    restrictField O (shift (g + regular ⊤ f) a) = shift (restrictField O g) a := by
  rw [N29_12Fin.restrict_shift le_top, N4_1.restrictField_add le_top, regular_zero_of_far hf h, add_zero]

theorem localize_slide (hr : 0 < r) (hO : (points O).Nonempty) (hf : Continuous f) (h : ∀ z ∈ points O, f z = 0)
    (x : WPField r) : (Background.plane r).gauge.localize O (slide (regular ⊤ f) x).rep =
      (Background.plane r).gauge.localize O x.rep := by
  obtain ⟨m, hm⟩ := slide_rep f hr x
  show (Gauge.turns r).pin (restrictField O _) = (Gauge.turns r).pin (restrictField O _)
  rw [hm, restrict_sld hf h, show -(m * r) = ((-m : ℤ) : ℝ) * r by push_cast; ring,
    N25_2Pin.pin_turns_shift hO hr]

/-- The two integers differ by the integer of the slide. -/
theorem turn_slide (hr : 0 < r) (hO : (points O).Nonempty) (hf : Continuous f) (h : ∀ z ∈ points O, f z = 0)
    {N : WPField r → ℤ} (hN : ∀ x, (Background.plane r).gauge.localize O x.rep = shift (restrictField O x.rep) (N x * r))
    {x : WPField r} {m : ℤ} (hm : (slide (regular ⊤ f) x).rep = shift (x.rep + regular ⊤ f) (-(m * r))) :
    N (slide (regular ⊤ f) x) = N x + m := by
  have h1 := hN (slide (regular ⊤ f) x)
  rw [localize_slide hr hO hf h, hN x, hm, restrict_sld hf h, N25_2Pin.shift_shift] at h1
  have h2 := congrArg (fun k : Fld O => k (unitTest O)) h1
  simp only [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hO, mul_one] at h2
  have h4 : ((N (slide (regular ⊤ f) x) : ℤ) : ℝ) = ((N x + m : ℤ) : ℝ) := by
    refine mul_right_cancel₀ hr.ne' ?_
    push_cast; linarith
  exact_mod_cast h4

end IGBlueprint.Lib.N40_2Rep
