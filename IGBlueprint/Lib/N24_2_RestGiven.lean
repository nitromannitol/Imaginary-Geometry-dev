import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_Run
import IGBlueprint.Lib.N24_2_HistRecord
import IGBlueprint.Lib.N24_2_GivenCode

/-! 24.2/18. The remaining radial path given the stopped code. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

private theorem given_pull {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {g : Ω → Ω'} {R : Ω' → X}
    {S : Ω' → Y} {K : X → Measure Y} (hg : AEMeasurable g P) (h : Given (P.map g) R S K) :
    Given P (R ∘ g) (S ∘ g) K := by
  obtain ⟨hR, hS, hK, hp, hrect⟩ := h
  have hmap : (P.map g).map R = P.map (R ∘ g) := AEMeasurable.map_map_of_aemeasurable hR hg
  rw [hmap] at hK hp
  refine ⟨hR.comp_aemeasurable hg, hS.comp_aemeasurable hg, hK, hp, fun A B hA hB => ?_⟩
  have hsA : NullMeasurableSet (R ⁻¹' A) (P.map g) := hR.nullMeasurable hA
  have hsB : NullMeasurableSet (S ⁻¹' B) (P.map g) := hS.nullMeasurable hB
  have hf : AEMeasurable (fun w => K (R w) B) (P.map g) := by
    have hKR : AEMeasurable (K ∘ R) (P.map g) :=
      AEMeasurable.comp_aemeasurable (by rw [hmap]; exact hK) hR
    exact (Measure.measurable_coe hB).comp_aemeasurable hKR
  have h1 : (P.map g) {w | R w ∈ A ∧ S w ∈ B} = P {ω | R (g ω) ∈ A ∧ S (g ω) ∈ B} :=
    Measure.map_apply₀ hg (hsA.inter hsB)
  have h2 : ∫⁻ w in R ⁻¹' A, K (R w) B ∂P.map g
      = ∫⁻ ω in (R ∘ g) ⁻¹' A, K (R (g ω)) B ∂P := by
    have hsA' : NullMeasurableSet ((R ∘ g) ⁻¹' A) P := (hR.comp_aemeasurable hg).nullMeasurable hA
    rw [← lintegral_indicator₀ hsA, ← lintegral_indicator₀ hsA',
      lintegral_map' (hf.indicator₀ hsA) hg]
    rfl
  change P {ω | R (g ω) ∈ A ∧ S (g ω) ∈ B} = ∫⁻ ω in (R ∘ g) ⁻¹' A, K (R (g ω)) B ∂P
  rw [← h1, ← h2]
  exact hrect A B hA hB

theorem rest_given {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0) :
    Given (J.map pack) (hist s) (fun x => (decodeRadial x.1).rest s)
      (fun c => radial q (b/Real.sqrt q) ((decodeRadial c).atCut a s)) := by
  obtain ⟨hpack, hunpack, hhist, hunp, hae⟩ := run_data hq ha hJ
  obtain ⟨hrm, hrec, F, hF, hFr⟩ := hist_record a s
  have hX : Measurable (fun x : Run => (unpack x).1) := measurable_fst.comp hunpack
  have hlaw : (J.map pack).map (fun x : Run => (unpack x).1) = radial q (b/Real.sqrt q) a := by
    have h : (J.map pack).map (fun x : Run => (unpack x).1)
        = ((J.map pack).map unpack).map Prod.fst :=
      (Measure.map_map measurable_fst hunpack).symm
    rw [h, hunp]
    exact hJ.2.1.1
  have hM : RadialMarkov q (b/Real.sqrt q) a := ((n21_1 q b C hq).1 a ha.1).2.2.2.1
  have hRS : RecordStop (radial q (b/Real.sqrt q) a) Radial.past (fun _ => s) := by
    refine ⟨aemeasurable_const, fun t => ?_⟩
    exact ⟨{_r : Radial | s ≤ t}, @MeasurableSet.const _ (observed _) (s ≤ t),
      ae_of_all _ fun _ => Iff.rfl⟩
  have h2 : Given ((radial q (b/Real.sqrt q) a).restrict {r | (s : ℝ≥0∞) < r.life})
      (fun r => r.record a s) (fun r => r.rest s)
      (fun z => radial q (b/Real.sqrt q) z.2.2) := (hM (fun _ => s) hRS).2
  have hself : (radial q (b/Real.sqrt q) a).restrict {r | (s : ℝ≥0∞) < r.life}
      = radial q (b/Real.sqrt q) a := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [N24_1.ae_life_eq_top_of_legal (μ := b / Real.sqrt q) hq ha] with r hr
    show (s : ℝ≥0∞) < r.life
    rw [hr]; exact ENNReal.coe_lt_top
  rw [hself, ← hlaw] at h2
  have h3 := given_pull hX.aemeasurable h2
  have h4 : ((fun r : Radial => r.record a s) ∘ fun x : Run => (unpack x).1)
      = recAt a s ∘ hist s := funext fun x => (hrec x).symm
  rw [h4] at h3
  have hr : ∀ᵐ x ∂J.map pack, F (recAt a s (hist s x)) = hist s x := by
    filter_upwards [hae] with x hx
    rw [hrec x]
    exact hFr x hx.2
  exact given_code (D := recAt a s) (K := fun z : RMk.Rec => radial q (b/Real.sqrt q) z.2.2)
    (hhist s) hrm hF hr h3

end IGBlueprint.Lib.N24_2
