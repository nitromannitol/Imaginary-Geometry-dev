import IGBlueprint.Lib.N40_2RepStaD
import IGBlueprint.Lib.N28_3AbsoluteUniform
import IGBlueprint.Lib.OnGood
import IGBlueprint.Lib.N40_2RepMstA

/-!
# Node 37.4, `OrbitStep`: the disc field is fixed by its class modulo the period

`exists_bnk_set`: a Borel set of disc fields, of full measure for the field with zero mean, such that a disc field with the mean of a record,
which lies in the set after the subtraction of the mean, is determined by its class modulo `r` off the centre.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_2Rep (Fills fill_eq fills_regular redD restrict_shift' contOn_harmonic punctured_le)

/-- The mean of the disc field at the word `reciprocal (-U) (-(U+X))`. -/
abbrev mnD (p : Seed) (U X : ℝ) : DiskField := regular dWin ((CircleWord.reciprocal (-U) (-(U + X)) p.ρ).harmonic p.q p.C)

/-- The opening map keeps the constant shifts. -/
theorem pull_opening_shift (p : Seed) {U X : ℝ} {o : Opening} (ho : o.a = CircleWord.reciprocal (-U) (-(U + X)) p.ρ) (hv : o.valid)
    (k : Fld punctured) (d : ℝ) : pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) (shift k d) =
      shift (pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) k) d := by
  obtain ⟨a, z, R, x⟩ := o
  change a = CircleWord.reciprocal (-U) (-(U + X)) p.ρ at ho
  subst a
  have hR : 0 < R := hv.2.1
  have hz : 8 * R < z.im := hv.2.2.1
  obtain ⟨hd, hi, hm⟩ := PlaneTurn.opening_chart (-U) (-(U + X)) p.ρ z R x hR hz
  have hsub : points (hCap (2 * R)) ⊆ Metric.ball (0 : ℂ) (3 * R) := by
    intro u hu
    have hu' := (PlaneTurn.mem_of_points_hCap hu).2
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hg := (PlaneTurn.continuousOn_correction (-U) (-(U + X)) p.ρ z R x hR hz p.q p.b).mono hsub
  simpa only [sub_zero] using PlaneTurn.pullAdd_shift hd hi hm hg d 0 (fun _ _ => (sub_zero _).symm) k

/-- **The disc field is determined by its class modulo the period.** -/
theorem exists_bnk_set {p : Seed} (hp : p.good) : ∃ E : Set DiskField, MeasurableSet E ∧ (∀ᵐ g ∂gffLaw dWin fun _ => (0 : ℝ), g ∈ E) ∧
    ∀ U X : ℝ, X ∈ Icc 0 fullTurn → (CircleWord.reciprocal (-U) (-(U + X)) p.ρ).legal → ∀ b b' : DiskField,
      b - mnD p U X ∈ E → b' - mnD p U X ∈ E → redD p b = redD p b' → b = b' := by
  obtain ⟨E, hE, hEa, hEg⟩ := N28_3.exists_uniform_absolute_bank_event
  have h0 : ∀ᵐ g ∂gffLaw dWin fun _ => (0 : ℝ), Fills g := by
    have hc := contOn_harmonic default p.q p.C
    have h1 := N40_2Rep.ae_fills p default
    unfold N40_2Rep.fieldLaw at h1
    rw [N21_1Pair.diskGffLaw_eq_map_add (hc.locallyIntegrableOn dWin.isOpen.measurableSet)] at h1
    refine (ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable h1).mono fun g hg => ?_
    have := hg.sub (fills_regular hc)
    rwa [add_sub_cancel_right] at this
  obtain ⟨E₁, hE₁, hE₁a, hE₁f⟩ := OnGood.exists_good h0
  have := N25_2.isProbabilityMeasure_gffLaw N21_1Pair.diskWin_admissible (m := fun _ => 0)
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)
  refine ⟨E ∩ E₁, hE.inter hE₁, (hEa (N25_2.isZeroBoundaryGFF_gffLaw_zero N21_1Pair.diskWin_admissible)).and hE₁a,
    fun U X hX hl b b' hb hb' h => ?_⟩
  have hm : Fills (mnD p U X) := fills_regular (contOn_harmonic _ _ _)
  have f1 : Fills b := by have := (hE₁f _ hb.2).add hm; rwa [sub_add_cancel] at this
  have f2 : Fills b' := by have := (hE₁f _ hb'.2).add hm; rwa [sub_add_cancel] at this
  obtain ⟨i, hi⟩ := N25_2Pin.reduce_eq_iff.1 h
  have e1 : b' = shift b (i * p.r) := by
    rw [← fill_eq f2, hi, ← restrict_shift', fill_eq]
    exact f1.add (fills_regular continuousOn_const)
  obtain ⟨hv, hu, -⟩ := N29_2.openingCodeIndex_spec hl
  let a := N29_2.code (N29_2.openingCodeIndex p.ρ (-U) (-(U + X)))
  let o := PlaneTurn.before (-U) (-(U + X)) p.ρ (N29_2.target a) (N29_2.radius a) (N29_2.anchor a)
  have r1 := hEg p hp U X hX b hb.1 o rfl hv hu
  have r2 := hEg p hp U X hX b' hb'.1 o rfl hv hu
  rw [hi, pull_opening_shift p (o := o) rfl hv] at r2
  rw [e1, BankTest.reads_shift hv r1 r2, N25_2Pin.shift_zero]

end IGBlueprint.Lib.N37_4Fin
