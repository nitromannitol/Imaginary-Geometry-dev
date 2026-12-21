import IGBlueprint.Lib.N4_1HorizonContinuation
import IGBlueprint.Lib.N4_1EvolutionStage

/-! Continue the actual local image SLE at its finite stopping horizon,
including if that horizon reaches the continuation threshold, and read
the genuine full chordal stage on the same probability space. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open InteractingSLE Sec2 Sec2.Assembly2
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {q : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0}

set_option maxHeartbeats 700000 in
theorem exists_stage_of_closed_horizon_exact (hq : 0<q) (hw : w.ordered)
    (hB : IsFilteredBrownianReal F B P)
    (hWa : Adapted F W) (hLa : ∀ i, Adapted F (VL i)) (hRa : ∀ j, Adapted F (VR j))
    (hWc : ∀ ω, Continuous (W · ω)) (hLc : ∀ i ω, Continuous (VL i · ω))
    (hRc : ∀ j ω, Continuous (VR j · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0))) (hT0 : ∀ ω, 0<T ω)
    (hp : ∀ᵐ ω ∂P, IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR (W · ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (B · ω) (T ω))
    (he : ∀ᵐ ω ∂P, GoodWord w.ρL w.ρR (contWord W VL VR T ω) ∨
      ForceWord.ThresholdCondition w.ρL w.ρR 0 (contWord W VL VR T ω).1 (contWord W VL VR T ω).2) :
    ∃ Y : Ω → Stage, Measurable Y ∧ HasLawOn P (Stage.path ∘ Y) (chordal q w) ∧
      ∀ᵐ ω ∂P, (Y ω).generated ∧ (Y ω).toDrive.frozen w ∧
        (T ω:ℝ≥0∞)≤(Y ω).life ∧ (∀ t<T ω, (Y ω).W t=W t ω) ∧
        (ForceWord.ThresholdCondition w.ρL w.ρR 0 (contWord W VL VR T ω).1
          (contWord W VL VR T ω).2 → (Y ω).life=T ω) := by
  let X := contState q w.ρL w.ρR W VL VR B T
  let ζ := closedLife q w.ρL w.ρR W VL VR B T
  have hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F
      (fun t ω => (X t ω).1) (fun i t ω => (X t ω).2.1 i) (fun j t ω => (X t ω).2.2 j) B ζ :=
    integrated_closed_horizon hq hB hWa hLa hRa hWc hLc hRc hBc hT hT0 hp he
  obtain ⟨Y,hYm,hYlife,hY,hYlaw⟩ := exists_stage_of_image_evolution hq hw hE
  refine ⟨Y,hYm,hYlaw,?_⟩
  filter_upwards [hY] with ω hω
  have hle : (T ω:ℝ≥0∞)≤(Y ω).life := by
    rw [hYlife]
    unfold ζ closedLife
    split <;> simp
  refine ⟨hω.2.1,hω.1,hle,(fun t ht => ?_),?_⟩
  · have hle' : (T ω:ℝ≥0∞)≤ζ ω := by rwa [←hYlife ω]
    rw [(hω.2.2 t ((ENNReal.coe_lt_coe.2 ht).trans_le hle')).1]
    dsimp only [X,contState]
    exact concatAt_of_lt ht

  · intro ht
    rw [hYlife]
    unfold ζ closedLife
    rw [if_neg (fun hg => hg.2.2 ht)]

set_option maxHeartbeats 700000 in
theorem exists_stage_of_closed_horizon (hq : 0<q) (hw : w.ordered)
    (hB : IsFilteredBrownianReal F B P)
    (hWa : Adapted F W) (hLa : ∀ i, Adapted F (VL i)) (hRa : ∀ j, Adapted F (VR j))
    (hWc : ∀ ω, Continuous (W · ω)) (hLc : ∀ i ω, Continuous (VL i · ω))
    (hRc : ∀ j ω, Continuous (VR j · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hT : IsStoppingTime F (fun ω => (T ω:WithTop ℝ≥0))) (hT0 : ∀ ω, 0<T ω)
    (hp : ∀ᵐ ω ∂P, IsSLEPathUpTo q w.xL w.xR w.ρL w.ρR (W · ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (B · ω) (T ω))
    (he : ∀ᵐ ω ∂P, GoodWord w.ρL w.ρR (contWord W VL VR T ω) ∨
      ForceWord.ThresholdCondition w.ρL w.ρR 0 (contWord W VL VR T ω).1 (contWord W VL VR T ω).2) :
    ∃ Y : Ω → Stage, Measurable Y ∧ HasLawOn P (Stage.path ∘ Y) (chordal q w) ∧
      ∀ᵐ ω ∂P, (Y ω).generated ∧ (Y ω).toDrive.frozen w ∧
        (T ω:ℝ≥0∞)≤(Y ω).life ∧ ∀ t<T ω, (Y ω).W t=W t ω := by
  obtain ⟨Y,hYm,hYlaw,ha⟩ :=
    exists_stage_of_closed_horizon_exact hq hw hB hWa hLa hRa hWc hLc hRc hBc hT hT0 hp he
  exact ⟨Y,hYm,hYlaw,by filter_upwards [ha] with ω hω using ⟨hω.1,hω.2.1,hω.2.2.1,hω.2.2.2.1⟩⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_stage_of_closed_horizon_exact
#print axioms IGBlueprint.Lib.N4_1.exists_stage_of_closed_horizon
