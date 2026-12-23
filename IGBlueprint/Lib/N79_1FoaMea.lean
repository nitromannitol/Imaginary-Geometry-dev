import IGBlueprint.Lib.N79_1FoaTop
import IGBlueprint.Lib.N29_12FinSelect
import IGBlueprint.Lib.N21_1PairCodeIntegrals
import IGBlueprint.Lib.N22_1CompletedGapEquation
import IGBlueprint.Lib.OneRad

/-!
# Node 79.1, second line: `FlowMeasStep`

The solution of the angle equation is a measurable function of the driver and the start. The relation "V solves for (W, x)" between continuous
paths is Borel: it is enough to ask it at countably many times. `N29_12Fin.exists_selection` chooses `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Foa

open IGBlueprint
open IGBlueprint.Lib.N79_1Fom (Flow)

/-- The angle equation at countably many times. -/
theorem flow_iff {W V : Angle} {x : ℝ} (hW : Continuous W) (hV : Continuous V) :
    (∀ T, Flow W V x T) ↔ (∀ n : ℕ, noCollisionTime (fun s => V s - W s) n) ∧
      ∀ n : ℕ, V (TopologicalSpace.denseSeq ℝ≥0 n) - W (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Icc 0 (2 * π) ∧
        V (TopologicalSpace.denseSeq ℝ≥0 n) = x + cotInt (fun s => V s - W s) (TopologicalSpace.denseSeq ℝ≥0 n) := by
  constructor
  · intro h
    exact ⟨fun n => ((h n).2 n le_rfl).2.1, fun n => ⟨((h _).2 _ le_rfl).1, ((h _).2 _ le_rfl).2.2⟩⟩
  · rintro ⟨h1, h2⟩
    have hc : ∀ t, noCollisionTime (fun s => V s - W s) t := fun t => by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact N22_1.noCollisionTime_mono (h1 n) hn
    have h3 : ∀ t, V t - W t ∈ Icc 0 (2 * π) := fun t => by
      have hcl : IsClosed {t | V t - W t ∈ Icc 0 (2 * π)} := isClosed_Icc.preimage (hV.sub hW)
      have := hcl.closure_subset_iff.2 (range_subset_iff.2 fun n => (h2 n).1)
      exact this ((TopologicalSpace.denseRange_denseSeq ℝ≥0) t)
    have h4 : V = fun t => x + cotInt (fun s => V s - W s) t :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hV (continuous_const.add (OneRad.continuous_cotInt (hV.sub hW) hc))
        (funext fun n => (h2 n).2)
    exact fun T => ⟨hV, fun t _ => ⟨h3 t, hc t, congrFun h4 t⟩⟩

theorem flowMeasStep : FlowMeasStep := by
  intro T _ μ _ W x hWm hx h
  have : PolishSpace C(ℝ≥0, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  set R : Set ((C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ)) := {z | ∀ T, Flow z.1.1 z.2 z.1.2 T} with hR
  have hg : Measurable fun p : ((C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ)) × ℝ≥0 => p.1.2 p.2 - p.1.1.1 p.2 :=
    (Continuous.sub (by fun_prop) (by fun_prop)).measurable
  have hRm : MeasurableSet R := by
    have : R = {z | (∀ n : ℕ, noCollisionTime (fun s => z.2 s - z.1.1 s) n) ∧
      ∀ n : ℕ, z.2 (TopologicalSpace.denseSeq ℝ≥0 n) - z.1.1 (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Icc 0 (2 * π) ∧
        z.2 (TopologicalSpace.denseSeq ℝ≥0 n) = z.1.2 + cotInt (fun s => z.2 s - z.1.1 s) (TopologicalSpace.denseSeq ℝ≥0 n)} :=
      ext fun z => flow_iff z.1.1.continuous z.2.continuous
    rw [this]
    have hs : ∀ t : ℝ≥0, Measurable fun z : (C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ) => z.2 t := fun t => (Continuous.measurable (by fun_prop))
    have e1 : ∀ n : ℕ, MeasurableSet {z : (C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ) | noCollisionTime (fun s => z.2 s - z.1.1 s) n} := fun n =>
      measurableSet_setOfPred.2 (N21_1Pair.measurable_noCollisionTime_at (g := fun z : (C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ) => fun s => z.2 s - z.1.1 s) hg measurable_const)
    have e2 : ∀ n : ℕ, MeasurableSet {z : (C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ) | z.2 (TopologicalSpace.denseSeq ℝ≥0 n) - z.1.1 (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Icc 0 (2 * π) ∧
        z.2 (TopologicalSpace.denseSeq ℝ≥0 n) = z.1.2 + cotInt (fun s => z.2 s - z.1.1 s) (TopologicalSpace.denseSeq ℝ≥0 n)} := fun n =>
      ((hg.comp (measurable_id.prodMk measurable_const)) measurableSet_Icc).inter
        (measurableSet_eq_fun (hs _) ((measurable_snd.comp measurable_fst).add
          (N21_1Pair.measurable_cotInt_at (g := fun z : (C(ℝ≥0, ℝ) × ℝ) × C(ℝ≥0, ℝ) => fun s => z.2 s - z.1.1 s) hg measurable_const)))
    refine (measurableSet_setOfPred.1 ?_).and (measurableSet_setOfPred.1 ?_) |> measurableSet_setOfPred.2
    · rw [ofPred_forall]; exact MeasurableSet.iInter e1
    · rw [ofPred_forall]; exact MeasurableSet.iInter e2
  set N : Set T := toMeasurable μ {z | ¬ (Continuous (W z) ∧ ∃ V, ∀ T, Flow (W z) V (x z) T)} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by rw [hN, measure_toMeasurable]; exact h
  have hNs : ∀ z ∉ N, Continuous (W z) ∧ ∃ V, ∀ T, Flow (W z) V (x z) T := fun z hz => by_contra fun h => hz (subset_toMeasurable _ _ h)
  set c : T → C(ℝ≥0, ℝ) := fun z => if hz : z ∈ N then 0 else ⟨W z, (hNs z hz).1⟩ with hc
  have hcW : ∀ z ∉ N, (c z : Angle) = W z := fun z hz => by simp [hc, hz]
  have hcm : Measurable c := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have : (fun z => c z t) = fun z => if z ∈ N then 0 else W z t := funext fun z => by by_cases hz : z ∈ N <;> simp [hc, hz]
    rw [this]; exact Measurable.ite hNm measurable_const (hWm t)
  have hcx : Measurable fun z => (c z, x z) := hcm.prodMk hx
  have : IsFiniteMeasure (μ.map fun z => (c z, x z)) := inferInstance
  obtain ⟨G, hG, hG2⟩ := N29_12Fin.exists_selection hRm.analyticSet (μ.map fun z => (c z, x z))
  refine ⟨fun z => G (c z, x z), fun t => (ContinuousMap.measurable_eval t).comp (hG.comp hcx), ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0, ae_of_ae_map hcx.aemeasurable hG2] with z hz h5
  obtain ⟨-, V, hV⟩ := hNs z hz
  have h6 := h5 ⟨⟨V, (hV 0).1⟩, by simp only [hR, mem_ofPred_eq, hcW z hz]; exact hV⟩
  simpa only [hR, mem_ofPred_eq, hcW z hz] using h6

/-- **`ForePathStep` from the four open parts.** -/
theorem forePathStep_of_parts (h1 : GeoStep) (h2 : DriveStep) (h3 : ThinStep) (h4 : EdgeStep) : IGBlueprint.Lib.N79_1Fog.ForePathStep :=
  forePathStep_of h1 h2 h3 h4 flowMeasStep

end IGBlueprint.Lib.N79_1Foa
