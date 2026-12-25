import MoT.S03A10AN

/-!
# A10a.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A10A

open MoT.Anc MoT.Sk03

/-- **A10a** (05-field 427-470): the field of a disk is the `L²` limit of the centered logarithm of the area of small balls. -/
theorem core : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (z : ℂ) {r : ℝ} (hr : 0 < r),
    ∃ e : ℝ → ℂ → ℝ, (∀ ε > 0, Measurable (e ε) ∧ ∃ C, ∀ w, |e ε w| ≤ C) ∧
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)), GFF P Z (fun _ => 0) →
        ∀ φ : Test (ballW z r), Tendsto (fun ε => eLpNorm (fun ω =>
          (∫ w, φ w * (γ⁻¹ * Real.log (qArea γ (Z ω) (Metric.ball w ε)).toReal - e ε w)) - Z ω φ) 2 P) (𝓝[>] 0) (𝓝 0) := by
  intro γ hγ z r hr
  have hT : GFF (gffLaw (ballW z r) fun _ => 0) (fun h => h) fun _ => 0 :=
    Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) (S03S2.zero_loc _)
  have hP := hT.1
  refine ⟨eT γ (gffLaw (ballW z r) fun _ => 0), fun ε hε => eT_ok γ _ hε, fun Ω _ P Z hZ φ => ?_⟩
  refine (main hγ hT φ).congr fun ε => ?_
  have hm : Measurable fun h : Fld (ballW z r) => (∫ w, φ w * (lg γ ε h w - eT γ (gffLaw (ballW z r) fun _ => 0) ε w)) - h φ :=
    (meas_int ((meas_test φ).mul ((meas_lg2 γ ε _).sub ((meas_eT γ _ ε).comp measurable_snd)))).sub (S03F1.measurable_eval φ)
  have hlaw := (S03S2.gff_iff_zb.1 hZ).2.map_eq (S03S2.gff_iff_zb.1 hT).2
  have e1 := eLpNorm_map_measure (μ := P) (p := 2) hm.aestronglyMeasurable hZ.2.1.aemeasurable
  rw [hlaw, Measure.map_id'] at e1
  exact e1

end MoT.S03A10A
