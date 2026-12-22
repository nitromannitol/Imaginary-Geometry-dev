import IGBlueprint.Lib.N24_2_Sync
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N24_2_TraceAgreement
import IGBlueprint.Lib.N24_2_StopProjection
import IGBlueprint.Lib.N24_2_StopChar
import IGBlueprint.Lib.N24_1DiskSurvival

/-! The restart property of every disk solution. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem restart {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) : Restarts q b C a J := by
  haveI := hJ.1
  obtain ⟨hpack, -, -, -, -⟩ := run_data hq ha hJ
  have hP : IsProbabilityMeasure (J.map pack) :=
    (Measure.isProbabilityMeasure_map_iff hpack.aemeasurable).2 inferInstance
  refine ⟨hP, fun s => ?_⟩
  haveI := hP
  obtain ⟨L, hL⟩ := (n21_1 q b C hq).2
  have h35 := ae_all_iff.2 fun u : ℚ => restarted_at hq ha hJ s hL (Real.toNNReal u)
  filter_upwards [rest_law hq ha hJ s, field_law hq ha hJ s, h35] with c h1 h2 h3
  obtain ⟨hleg, hfm, hfst⟩ := h1
  refine ⟨hleg, hfm, ?_⟩
  set a' := (decodeRadial c).atCut a s with ha'
  set J' := (condDistrib id (hist s) (J.map pack) c).map (fresh a q b s c) with hJ'
  have hJ'p : IsProbabilityMeasure J' :=
    (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 inferInstance
  haveI := hJ'p
  have hK : DiskSurvival q b C a' (L a') :=
    Lib.N24_1.diskSurvival_of_diskKernels hq hL hleg
  haveI := hK.1
  have hfst' : J'.map Prod.fst = radial q (b/Real.sqrt q) a' := hfst
  have hsnd : J'.map Prod.snd = gffLaw dWin (a'.harmonic q C) := h2
  have hmarg : J'.map Prod.fst = (L a').map Prod.fst := hfst'.trans hK.2.1.1.symm
  have hlife : ∀ᵐ x ∂J', x.1.life = ⊤ := by
    have h : ∀ᵐ r ∂J'.map Prod.fst, r.life = ⊤ := by
      rw [hfst']
      exact Lib.N24_1.ae_life_eq_top_of_legal hq hleg
    exact ae_of_ae_map measurable_fst.aemeasurable h
  obtain ⟨hpack', -, -, -, -⟩ := run_data hq hleg hK
  haveI : IsProbabilityMeasure (J'.map pack) :=
    (Measure.isProbabilityMeasure_map_iff hpack'.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ((L a').map pack) :=
    (Measure.isProbabilityMeasure_map_iff hpack'.aemeasurable).2 inferInstance
  have hp : ∀ u : ℚ, pairedAt (J'.map pack) ((L a').map pack) (Real.toNNReal u) := fun u => by
    obtain ⟨_, _, h⟩ := h3 u
    exact h
  refine ⟨hJ'p, ⟨hfst', hsnd⟩, hlife, fun τ hτ => ?_⟩
  exact ⟨stop_projection hq hleg hJ'p hK hmarg hp hτ,
    fun φ => stop_char hq hleg hJ'p hK hmarg hp hτ φ⟩

end IGBlueprint.Lib.N24_2
