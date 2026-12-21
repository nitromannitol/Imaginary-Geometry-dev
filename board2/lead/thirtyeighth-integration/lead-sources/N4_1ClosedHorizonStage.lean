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
theorem exists_stage_of_closed_horizon_data (hq : 0<q) (hw : w.ordered)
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
      Evolves q w P (usualAugmentation F P) (Stage.toDrive ∘ Y) B ∧
      (∀ ω, Continuous (Y ω).W ∧ ∀ s i, Continuous ((Y ω).V s i)) ∧
      ∀ᵐ ω ∂P, (Y ω).generated ∧ (Y ω).toDrive.frozen w ∧
        (T ω:ℝ≥0∞)≤(Y ω).life ∧ (∀ t≤T ω, (Y ω).W t=W t ω ∧
          (∀ i, (Y ω).toDrive.left w i t=VL i t ω) ∧
          (∀ j, (Y ω).toDrive.right w j t=VR j t ω)) ∧
        (ForceWord.ThresholdCondition w.ρL w.ρR 0 (contWord W VL VR T ω).1
          (contWord W VL VR T ω).2 → (Y ω).life=T ω) := by
  let X := contState q w.ρL w.ρR W VL VR B T
  let ζ := closedLife q w.ρL w.ρR W VL VR B T
  have hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F
      (fun t ω => (X t ω).1) (fun i t ω => (X t ω).2.1 i) (fun j t ω => (X t ω).2.2 j) B ζ :=
    integrated_closed_horizon hq hB hWa hLa hRa hWc hLc hRc hBc hT hT0 hp he
  obtain ⟨Y,hYm,hYlife,hYE,hYc,hY,hYlaw⟩ := exists_stage_of_image_evolution_data hq hw hE
  refine ⟨Y,hYm,hYlaw,hYE,hYc,?_⟩
  filter_upwards [hY] with ω hω
  have hle : (T ω:ℝ≥0∞)≤(Y ω).life := by
    rw [hYlife]
    unfold ζ closedLife
    split <;> simp
  have hle' : (T ω:ℝ≥0∞)≤ζ ω := by rwa [←hYlife ω]
  have hpre (t : ℝ≥0) (ht : t<T ω) : (Y ω).W t=W t ω ∧
      (∀ i, (Y ω).toDrive.left w i t=VL i t ω) ∧
      (∀ j, (Y ω).toDrive.right w j t=VR j t ω) := by
    obtain ⟨hW,hL,hR⟩ := hω.2.2 t ((ENNReal.coe_lt_coe.2 ht).trans_le hle')
    refine ⟨hW.trans ?_,fun i => (hL i).trans ?_,fun j => (hR j).trans ?_⟩ <;>
      dsimp only [X,contState] <;> exact concatAt_of_lt ht
  have hclose : closure (Iio (T ω))=Iic (T ω) := closure_Iio' ⟨0,hT0 ω⟩
  have hwEq : EqOn (Y ω).W (W · ω) (Iio (T ω)) := fun t ht => (hpre t ht).1
  have hlEq (i : Fin w.left.length) : EqOn ((Y ω).toDrive.left w i) (VL i · ω) (Iio (T ω)) :=
    fun t ht => (hpre t ht).2.1 i
  have hrEq (j : Fin w.right.length) : EqOn ((Y ω).toDrive.right w j) (VR j · ω) (Iio (T ω)) :=
    fun t ht => (hpre t ht).2.2 j
  refine ⟨hω.2.1,hω.1,hle,(fun t ht => ?_),?_⟩
  · have ht' : t∈closure (Iio (T ω)) := hclose.symm ▸ ht
    exact ⟨hwEq.closure (hYc ω).1 (hWc ω) ht',
      fun i => (hlEq i).closure ((hYc ω).2 .left i) (hLc i ω) ht',
      fun j => (hrEq j).closure ((hYc ω).2 .right j) (hRc j ω) ht'⟩
  · intro ht
    rw [hYlife]
    unfold ζ closedLife
    rw [if_neg (fun hg => hg.2.2 ht)]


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
  obtain ⟨Y,hYm,hYlaw,_,_,hY⟩ := exists_stage_of_closed_horizon_data hq hw hB hWa hLa hRa hWc hLc hRc hBc hT hT0 hp he
  refine ⟨Y,hYm,hYlaw,?_⟩
  filter_upwards [hY] with ω hω
  exact ⟨hω.1,hω.2.1,hω.2.2.1,fun t ht => (hω.2.2.2.1 t ht.le).1,hω.2.2.2.2⟩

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
