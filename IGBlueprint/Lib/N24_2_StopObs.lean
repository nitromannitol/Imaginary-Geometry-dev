import IGBlueprint.Lib.N24_2_UntilCut

/-! Facts on the stopped record shared by cards 39 and 40. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem measurable_pack : Measurable pack :=
  (measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd

theorem measurable_unpack : Measurable unpack :=
  (measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd

theorem ae_radial_cont {q μ : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal) :
    ∀ᵐ r ∂radial q μ a, Continuous r.W ∧ ∀ i, Continuous (r.V i) := by
  filter_upwards [N24_1.ae_radial_solves_all (μ := μ) hq ha] with r h
  exact ⟨h.2.1, h.2.2.1⟩

theorem ae_unpack_pack {q μ : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {M : Measure DiskPair} (hM : M.map Prod.fst = radial q μ a) :
    ∀ᵐ x ∂M, unpack (pack x) = x := by
  have h := ae_of_ae_map (μ := M) measurable_fst.aemeasurable
    (p := fun r : Radial => Continuous r.W ∧ ∀ i, Continuous (r.V i))
    (by rw [hM]; exact ae_radial_cont hq ha)
  filter_upwards [h] with x hx
  exact Prod.ext (decodeRadial_encode hx) rfl

theorem aemeasurable_atRecord {q μ : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {M : Measure DiskPair} (hM : M.map Prod.fst = radial q μ a)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q μ a) Radial.past τ) :
    AEMeasurable (atRecord a τ) M := by
  have hτm : AEMeasurable τ (radial q μ a) := hτ.1
  have h1 : AEMeasurable (fun r => r.record a (hτm.mk τ r)) (radial q μ a) :=
    (N21_1Pair.aemeasurable_radial_record_rest (P := radial q μ a)
      (ae_radial_cont hq ha) a hτm.measurable_mk).1
  have h2 : AEMeasurable (fun r => r.record a (τ r)) (M.map Prod.fst) := by
    rw [hM]
    refine h1.congr ?_
    filter_upwards [hτm.ae_eq_mk] with r hr
    rw [hr]
  exact h2.comp_measurable measurable_fst

end IGBlueprint.Lib.N24_2
