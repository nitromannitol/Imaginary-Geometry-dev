import IGBlueprint.Lib.N25_1FinMove
import IGBlueprint.Lib.N22_1WeightShift
import IGBlueprint.Lib.N21_3Cross

/-!
# Node 28.2: moving a field by a translation and a height

Values of `moveField` on tests, its inverse, its composition with a restriction, and the law of a
moved proper field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint LQGMetric LQGMetric.MarkovZB
open N21_2Fin (IsPush)
open N25_1Fin (mem_around)

variable {U V O : Window} {z : ℂ} {c : ℝ}

/-- A test moved by `z`. -/
def bk (z : ℂ) (hVU : ∀ w ∈ points V, w + z ∈ points U) (φ : Test V) : Test U :=
  ⟨fun w => φ (w - z), φ.contDiff.comp (contDiff_id.sub contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z), by
      have h : tsupport (fun w => φ (w - z)) = (· - z) ⁻¹' tsupport φ := by
        have := N30_2Around.tsupport_translate (φ : ℂ → ℝ) (-z)
        simpa [sub_eq_add_neg] using this
      rw [h]
      intro w hw
      have := hVU _ (φ.tsupport_subset hw)
      rwa [sub_add_cancel] at this⟩

theorem bk_apply (hVU : ∀ w ∈ points V, w + z ∈ points U) (φ : Test V) (w : ℂ) :
    bk z hVU φ w = φ (w - z) := rfl

theorem mass_bk (hVU : ∀ w ∈ points V, w + z ∈ points U) (φ : Test V) :
    mass (bk z hVU φ) = mass φ :=
  integral_sub_right_eq_self (fun w => φ w) z

theorem moveField_apply (hVU : ∀ w ∈ points V, w + z ∈ points U) (h : Fld U) (φ : Test V) :
    moveField V z c h φ = h (bk z hVU φ) + c * mass φ := by
  have hd : ∀ w : ℂ, HasDerivAt (fun w : ℂ => w + z) 1 w := fun w => (hasDerivAt_id w).add_const z
  have hp : IsPush (fun w => w + z) V φ (bk z hVU φ) := by
    refine ⟨fun y hy => ?_, fun w _ => ?_⟩
    · show φ (y - z) = 0
      refine image_eq_zero_of_notMem_tsupport fun h => hy ⟨y - z, ?_, sub_add_cancel y z⟩
      exact φ.tsupport_subset h
    · rw [(hd w).deriv, norm_one, one_pow, mul_one, bk_apply, add_sub_cancel_right]
  have h1 := hp.apply (g := fun _ => c) (fun w _ => (hd w).differentiableAt.differentiableWithinAt)
    (add_left_injective z).injOn (fun w hw => hVU w hw) continuousOn_const h
  refine h1.trans ?_
  rw [integral_const_mul]
  rfl

theorem measurable_moveField (hVU : ∀ w ∈ points V, w + z ∈ points U) :
    Measurable (moveField V z c : Fld U → Fld V) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [moveField_apply hVU]
  exact (N25_2.measurable_eval _).add_const _

theorem around_maps : ∀ w ∈ points (around U z), w + z ∈ points U := fun _ => mem_around.1

theorem maps_around : ∀ w ∈ points U, w + -z ∈ points (around U z) := fun w hw =>
  mem_around.2 (by rwa [neg_add_cancel_right])

/-- Moving forth and back restricts. -/
theorem move_back (hO : O ≤ U) (h : Fld U) :
    moveField O (-z) (-c) (moveField (around U z) z c h) = restrictField O h := by
  refine N25_2.fld_ext fun φ => ?_
  have hO' : ∀ w ∈ points O, w + -z ∈ points (around U z) := fun w hw => maps_around w (hO hw)
  rw [moveField_apply hO', moveField_apply around_maps, mass_bk, N25_2.restrictField_eq hO,
    InteractingSLE.GFF.restrictDist_apply]
  have : bk z around_maps (bk (-z) hO' φ) = InteractingSLE.GFF.testIncl O U φ := by
    ext w
    rw [bk_apply, bk_apply]
    refine Eq.trans ?_ (congrFun (InteractingSLE.GFF.coe_testIncl hO φ) w).symm
    rw [sub_neg_eq_add, sub_add_cancel]
  rw [this]; ring

theorem restrict_self (h : Fld U) : restrictField U h = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2.restrictField_eq le_rfl, InteractingSLE.GFF.restrictDist_apply]
  congr 1
  ext w
  exact congrFun (InteractingSLE.GFF.coe_testIncl le_rfl φ) w

theorem move_back_self (h : Fld U) :
    moveField U (-z) (-c) (moveField (around U z) z c h) = h :=
  (move_back le_rfl h).trans (restrict_self h)

theorem move_forth (h : Fld (around U z)) :
    moveField (around U z) z c (moveField U (-z) (-c) h) = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply around_maps, moveField_apply maps_around, mass_bk]
  have : bk (-z) maps_around (bk z around_maps φ) = φ := by
    ext w
    rw [bk_apply, bk_apply, sub_neg_eq_add, add_sub_cancel_right]
  rw [this]; ring

/-- **The law of a moved proper field.** -/
theorem moveField_law {m : ℂ → ℝ} (hU : Greenian U)
    (hm : ContinuousOn m (points U)) :
    (gffLaw U m).map (moveField (around U z) z c) =
      gffLaw (around U z) (fun w => m (w + z) + c) := by
  have hset : points (around U z) = (· + z) ⁻¹' points U := by
    ext w; exact mem_around
  have hV : ZBAdmissible (around U z) :=
    N30_2Around.zbAdmissible_translate (U := U) (V := around U z) z hU.2 hset
  have hml : LocallyIntegrableOn m (points U) := hm.locallyIntegrableOn U.isOpen.measurableSet
  have hm' : ContinuousOn (fun w => m (w + z) + c) (points (around U z)) :=
    (hm.comp (continuous_id.add continuous_const).continuousOn fun w hw => mem_around.1 hw).add
      continuousOn_const
  have hml' : LocallyIntegrableOn (fun w => m (w + z) + c) (points (around U z)) :=
    hm'.locallyIntegrableOn (around U z).isOpen.measurableSet
  have h0 := N25_2.gff_gffLaw hU.2 hml
  have h1 := N25_2.gff_gffLaw hV hml'
  have := N25_2.isProbabilityMeasure_gffLaw hU.2 hml
  have := N25_2.isProbabilityMeasure_gffLaw hV hml'
  have hM : Measurable (moveField (around U z) z c : Fld U → Fld (around U z)) :=
    measurable_moveField around_maps
  refine N21_2Fin.finite_law_fld fun φ => ?_
  rw [integral_map hM.aemeasurable (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable]
  have e : ∀ x : Fld U, cis (moveField (around U z) z c x φ) =
      cis (c * mass φ) * cis (x (bk z around_maps φ)) := fun x => by
    rw [moveField_apply around_maps, add_comm, N21_2.cis_add]
  simp only [e]
  rw [integral_const_mul]
  have h2 := N26_1Fin.gff_char hU.2 h0 (bk z around_maps φ)
  have h3 := N26_1Fin.gff_char hV h1 φ
  simp only [id_eq] at h2 h3
  rw [h2, h3]
  have hcov : greenCov (points (around U z)) φ φ =
      greenCov (points U) (bk z around_maps φ) (bk z around_maps φ) := by
    have h := InteractingSLE.WholeField.zeroGFFTestCov_comp_add z (points U)
      (ρ := bk z around_maps φ) (σ := bk z around_maps φ)
      (bk z around_maps φ).continuous (bk z around_maps φ).continuous
    simp only [bk_apply, add_sub_cancel_right] at h
    rw [hset]
    exact h
  have hmean : ∫ w, (m (w + z) + c) * φ w =
      (∫ w, m w * bk z around_maps φ w) + c * mass φ := by
    have h4 : ∫ w, m w * bk z around_maps φ w = ∫ w, m (w + z) * φ w := by
      rw [← integral_add_right_eq_self (fun w => m w * bk z around_maps φ w) z]
      simp only [bk_apply, add_sub_cancel_right]
    rw [h4]
    unfold mass
    rw [← integral_const_mul, ← integral_add]
    · congr 1; funext w; ring
    · exact N21_2Fin.integrable_mul_test (hm.comp (continuous_id.add continuous_const).continuousOn
        fun w hw => mem_around.1 hw) φ
    · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
  rw [hcov, hmean]
  have h5 := N25_1Fin.charGaussian_split (∫ w, m w * bk z around_maps φ w) (c * mass φ)
    (greenCov (points U) (bk z around_maps φ) (bk z around_maps φ)) 0 0
  simp only [mul_zero, add_zero, zero_div, neg_zero, sub_zero, Real.exp_zero, Complex.ofReal_one,
    mul_one] at h5
  exact h5.symm

end IGBlueprint.Lib.N28_2Fin
