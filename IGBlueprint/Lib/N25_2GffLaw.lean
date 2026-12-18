import IGBlueprint.Lib.N25_2FieldBasics
import InteractingSLE.GFF.Markov
import InteractingSLE.WangWu.ReverseContactMartFilt2Markov

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open LQGMetric InteractingSLE.GFF

variable {U W : Window}

theorem fld_ext {T S : Fld W} (h : ∀ φ : Test W, T φ = S φ) : T = S :=
  ContinuousLinearMap.ext h

theorem regular_zero (W : Window) : regular W (fun _ => 0) = 0 :=
  fld_ext fun φ => by
    rw [regular_apply (f := fun _ => (0 : ℝ)) locallyIntegrableOn_zero]
    simp

theorem measurable_sub_fld (c : Fld W) : Measurable fun T : Fld W => T - c :=
  measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).sub_const (c φ)

/-- `GFF P h m` says that `h − m` is a zero-boundary field. -/
theorem gff_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) :
    GFF P h m ↔ IsProbabilityMeasure P ∧ Measurable h ∧
      IsZeroBoundaryGFF U (fun ω => h ω - regular U m) P := by
  have he : (fun φ ω => (h ω - regular U m) φ) = fun (φ : Test U) ω => h ω φ - ∫ z, m z * φ z := by
    funext φ ω
    rw [show (h ω - regular U m) φ = h ω φ - regular U m φ from rfl, regular_apply hm]
  constructor
  · rintro ⟨hP, hh, hX⟩
    refine ⟨hP, hh, (measurable_sub_fld _).comp hh, ?_⟩
    rw [he]
    exact hX
  · rintro ⟨hP, hh, hZ⟩
    refine ⟨hP, hh, ?_⟩
    have := hZ.process
    rw [he] at this
    exact this

/-- A zero-boundary field on an admissible open set exists. -/
theorem exists_zb (hU : ZBAdmissible U) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (A : Ω → Fld U),
      IsProbabilityMeasure P ∧ IsZeroBoundaryGFF U A P := by
  obtain ⟨Ω, _, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  obtain ⟨hzD, -, -, hzDm, hzDae, -⟩ := exists_markovMap_of_wholePlane hh (le_refl U) hU
  exact ⟨Ω, _, P, _, hP,
    SupercriticalConformalCovariance.Markov.isZeroBoundaryGFF_restrict_of_version hh hU hzDm hzDae⟩

/-- On an admissible window, `gffLaw U m` is the law of a proper field. -/
theorem gff_gffLaw (hU : ZBAdmissible U) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U)) :
    GFF (gffLaw U m) id m := by
  obtain ⟨Ω, _, P, A, hP, hA⟩ := exists_zb hU
  have hf : Measurable fun ω => A ω + regular U m :=
    (measurable_add_fld (regular U m)).comp hA.measurable
  have hex : ∃ ν : Measure (Fld U), GFF ν id m := by
    refine ⟨P.map (fun ω => A ω + regular U m), ?_⟩
    have hP' : IsProbabilityMeasure (P.map fun ω => A ω + regular U m) :=
      inferInstance
    refine (gff_iff hm).2 ⟨hP', measurable_id, ?_⟩
    refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hA
      (measurable_sub_fld _) ?_
    show (P.map fun ω => A ω + regular U m).map (fun T => T - regular U m) = P.map A
    rw [Measure.map_map (measurable_sub_fld _) hf]
    congr 1
    funext ω
    simp
  exact Classical.epsilon_spec hex

theorem isZeroBoundaryGFF_gffLaw (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) :
    IsZeroBoundaryGFF U (fun T => T - regular U m) (gffLaw U m) :=
  ((gff_iff hm).1 (gff_gffLaw hU hm)).2.2

theorem isProbabilityMeasure_gffLaw (hU : ZBAdmissible U) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) : IsProbabilityMeasure (gffLaw U m) :=
  ((gff_iff hm).1 (gff_gffLaw hU hm)).1

theorem isZeroBoundaryGFF_gffLaw_zero (hU : ZBAdmissible U) :
    IsZeroBoundaryGFF U id (gffLaw U fun _ => 0) := by
  have h := isZeroBoundaryGFF_gffLaw hU (m := fun _ => 0) locallyIntegrableOn_zero
  simp only [regular_zero, sub_zero] at h
  exact h

/-- `gffLaw W 0` is the law of every zero-boundary field on `W`. -/
theorem map_eq_gffLaw_zero (hW : ZBAdmissible W) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → Fld W} (hA : IsZeroBoundaryGFF W A P) :
    P.map A = gffLaw W fun _ => 0 := by
  rw [hA.map_eq (isZeroBoundaryGFF_gffLaw_zero hW), Measure.map_id]

end IGBlueprint.Lib.N25_2
