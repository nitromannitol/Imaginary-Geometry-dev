import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N4_1HorizonContinuation
import IGBlueprint.Lib.N4_1RecordImageLocalPath
import IGBlueprint.Lib.N4_1RecordImageControlReads
import IGBlueprint.Lib.N4_1RecordSampledImage
import IGBlueprint.Lib.N4_1PrefixWordPath
import IGBlueprint.Lib.N4_1ContinuedTrace
import InteractingSLE.Spec.Sec2.Assembly2Stage
import InteractingSLE.Spec.Sec2.T24BrFiltration

/-! Read the generated chordal trace from a continued image evolution.
Its law is the existing chordal law of its actual finite force word. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint StageLaw

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {q : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

set_option maxHeartbeats 500000 in
theorem exists_stage_of_image_evolution_data (hq : 0 < q) (hw : w.ordered)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F W VL VR B ζ) :
    ∃ X : Ω → Stage, Measurable X ∧ (∀ ω, (X ω).life = ζ ω) ∧
      Evolves q w P (usualAugmentation F P) (Stage.toDrive ∘ X) B ∧
      (∀ ω, Continuous (X ω).W ∧ ∀ s i, Continuous ((X ω).V s i)) ∧
      (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞)<ζ ω → (X ω).W t=W t ω ∧
          (∀ i, (X ω).toDrive.left w i t=VL i t ω) ∧
          (∀ j, (X ω).toDrive.right w j t=VR j t ω)) ∧
      HasLawOn P (Stage.path ∘ X) (chordal q w) := by
  let D := driveOf w W VL VR ζ
  have hDm : Measurable D := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv,hfrz⟩ := evolves_driveOf hq hE
  obtain ⟨η,hηm,hηc,hgen⟩ := traceStep hq hw Ω mΩ P (usualAugmentation F P) D B hDm hEv hfrz
  let X : Ω → Stage := fun ω => ⟨D ω,η ω⟩
  have hXm : Measurable X := by
    refine measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (hηc ω)
  let μ := P.map X
  have hμ : IsStageLaw q w μ := by
    refine ⟨⟨Ω,mΩ,P⟩,X,⟨hXm,⟨usualAugmentation F P,B,hEv⟩,?_⟩,hXm.aemeasurable,rfl⟩
    filter_upwards [hfrz,hgen] with ω h₁ h₂ using ⟨h₁,h₂⟩
  have hp : AEMeasurable Stage.path μ := N61_1.aemeasurable_path_of hμ
  have hl := N61_1.isChordal_eq hq hw (J := μ.map Stage.path) ⟨μ,hμ,hp,rfl⟩
  have hAgree : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞)<ζ ω → (D ω).W t=W t ω ∧
      (∀ i, (D ω).left w i t=VL i t ω) ∧ (∀ j, (D ω).right w j t=VR j t ω) := by
    filter_upwards [hE.2.2.2.2,IsIntegratedSLEEvolution.ae_tendsto_threshold hE hq] with ω hp hl
    exact (mkDrive_good hp fun x hx hT => by
      obtain ⟨a,b,c,hh,-⟩ := hl x hx hT
      exact ⟨a,b,c,hh⟩).2.2
  refine ⟨X,hXm,fun _ => rfl,hEv,continuous_driveOf,?_,hp.comp_measurable hXm,?_⟩
  · filter_upwards [hfrz,hgen,hAgree] with ω h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  · rw [← AEMeasurable.map_map_of_aemeasurable hp hXm.aemeasurable]
    exact hl


set_option maxHeartbeats 500000 in
theorem exists_stage_of_image_evolution_wrapper_trial (hq : 0 < q) (hw : w.ordered)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F W VL VR B ζ) :
    ∃ X : Ω → Stage, Measurable X ∧ (∀ ω, (X ω).life = ζ ω) ∧
      (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞)<ζ ω → (X ω).W t=W t ω ∧
          (∀ i, (X ω).toDrive.left w i t=VL i t ω) ∧
          (∀ j, (X ω).toDrive.right w j t=VR j t ω)) ∧
      HasLawOn P (Stage.path ∘ X) (chordal q w) := by
  obtain ⟨Y,hYm,hYlife,_,_,hY,hYlaw⟩ := exists_stage_of_image_evolution_data hq hw hE
  exact ⟨Y,hYm,hYlife,hY,hYlaw⟩

end IGBlueprint.Lib.N4_1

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
theorem exists_stage_of_closed_horizon_exact_wrapper_trial (hq : 0<q) (hw : w.ordered)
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
theorem exists_stage_of_closed_horizon_wrapper_trial (hq : 0<q) (hw : w.ordered)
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
    exists_stage_of_closed_horizon_exact_wrapper_trial hq hw hB hWa hLa hRa hWc hLc hRc hBc hT hT0 hp he
  exact ⟨Y,hYm,hYlaw,by filter_upwards [ha] with ω hω using ⟨hω.1,hω.2.1,hω.2.2.1,hω.2.2.2.1⟩⟩

end IGBlueprint.Lib.N4_1

/-! The actual sampled normalized image SLE continues to a full
chordal stage of the retained word. Its closed trace through the
comparison stop is precisely the conformal image of the original
record, and a killed original endpoint is killed in the image. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N4_1
open Sec2 Sec2.Assembly2

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ} {Q : Measure Ω}
  [IsProbabilityMeasure Q] {w : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}

set_option maxHeartbeats 1500000 in
theorem record_image_stage_data (hw : Adapted F w) (hc : ∀ ω, Continuous (w · ω))
    (h0 : ∀ ω, w 0 ω=0) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hσpos : ∀ ω, 0<σ ω)
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K C : Set ℂ} (hK : IsHPHull K) (hC : IsCompact C) (hCH : C⊆Hbar)
    (hfillC : fillH C⊆C) (hCU : C⊆targetChartDomain a l r K)
    (hclear : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure K)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K (mapOut K))
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ ω, IsGeneratingTrace (w · ω) (σ ω) (η ω))
    (htrace : ∀ ω t, t∈Icc 0 (σ ω) → η ω t∈C)
    {q : ℝ} (hq : 0<q) (word : Word) {nL nR : ℕ}
    (hL : nL≤word.left.length) (hR : nR≤word.right.length)
    (hord : word.ordered)
    (hXL : ∀ i : Fin nL, word.xL (Fin.castLE hL i)∈Icc l 0)
    (hXR : ∀ i : Fin nR, word.xR (Fin.castLE hR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range (Fin.castLEEmb hL) → word.xL i≤l)
    (hRo : ∀ i, i∉range (Fin.castLEEmb hR) → r≤word.xR i)
    (hword : (prefixWord word hL hR (initialRealChart a (mapOut K))).ordered)
    (hfL : ∀ ω i, ClosedForce (fun t : ℝ => w t.toNNReal ω)
      (fun t : ℝ => recordLeft (word.xL i) (w · ω) t.toNNReal) (σ ω))
    (hfR : ∀ ω j, ClosedForce (fun t : ℝ => w t.toNNReal ω)
      (fun t : ℝ => recordRight (word.xR j) (w · ω) t.toNNReal) (σ ω))
    (horder : ∀ ω t, t≤σ ω → Antitone (fun i => recordLeft (word.xL i) (w · ω) t) ∧
      (∀ i, recordLeft (word.xL i) (w · ω) t≤w t ω) ∧
      (∀ j, w t ω≤recordRight (word.xR j) (w · ω) t) ∧
      Monotone (fun j => recordRight (word.xR j) (w · ω) t))
    (hthr : ∀ ω t, t<σ ω → ¬ ForceWord.ThresholdCondition word.ρL word.ρR (w t ω)
      (fun i => recordLeft (word.xL i) (w · ω) t) (fun j => recordRight (word.xR j) (w · ω) t))
    (I : ℝ≥0 → Ω → ℝ) (hI : ∀ t ω, I t ω=recordImageClock a K (w · ω) (min t (σ ω)))
    (hτ : ∀ u, IsStoppingTime F (invClock (extendedRecordClock I σ) u))
    (hm : ∀ u v, u≤v→∀ ω, invClock (extendedRecordClock I σ) u ω ≤ invClock (extendedRecordClock I σ) v ω)
    (B : ℝ≥0 → Ω → ℝ)
    (hB : IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt F hτ hm) B Q)
    (hBc : ∀ ω, Continuous (B · ω))
    (hBr : ∀ ω t, t≤σ ω → B (I t ω).toNNReal ω=
      recordImageInnovation q a K word.xL word.ρL word.xR word.ρR (Fin.castLEEmb hL) (Fin.castLEEmb hR)
        (w · ω) t)
    (hSstop : IsStoppingTime (Zhan.Retarget.timeChangeFilt F hτ hm)
      (fun ω => ((I (σ ω) ω).toNNReal:WithTop ℝ≥0)))
    (hSpos : ∀ ω, 0<I (σ ω) ω)
    (hInv : ∀ ω u, I (invClockT (extendedRecordClock I σ) u ω) ω=min (u:ℝ) (I (σ ω) ω))
    (hSample : ∀ Y : ℝ≥0 → Ω → ℝ, StoppedScalarRead F σ Y →
      Adapted (Zhan.Retarget.timeChangeFilt F hτ hm) (fun u ω => Y (invClockT (extendedRecordClock I σ) u ω) ω) ∧
      ∀ ω, Continuous (fun u => Y (invClockT (extendedRecordClock I σ) u ω) ω)) :
    let u := prefixWord word hL hR (initialRealChart a (mapOut K))
    ∃ Y : Ω → Stage, Measurable Y ∧ HasLawOn Q (Stage.path ∘ Y) (chordal q u) ∧
      Evolves q u Q (usualAugmentation (Zhan.Retarget.timeChangeFilt F hτ hm) Q) (Stage.toDrive ∘ Y) B ∧
      (∀ ω, Continuous (Y ω).W ∧ ∀ s i, Continuous ((Y ω).V s i)) ∧
      ∀ᵐ ω ∂Q, (Y ω).generated ∧ (Y ω).toDrive.frozen u ∧ (Y ω).W 0=0 ∧
        (0<(I (σ ω) ω).toNNReal) ∧ ((I (σ ω) ω).toNNReal:ℝ≥0∞)≤(Y ω).life ∧
        (∀ t≤(I (σ ω) ω).toNNReal, (Y ω).W t=(p ω).U t-(p ω).U 0 ∧
          (∀ i : Fin u.left.length, (Y ω).toDrive.left u i t=
            chartImageForces (σ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart a K (w · ω) z.toNNReal)
              (fun z => retainedRecordForces word.xL word.xR (Fin.castLEEmb hL) (Fin.castLEEmb hR) (w · ω) z.toNNReal)
              t (.inl (Fin.cast (prefixWord_left_length (w:=word) (hL:=hL) (hR:=hR) (g:=initialRealChart a (mapOut K))) i))-(p ω).U 0) ∧
          (∀ i : Fin u.right.length, (Y ω).toDrive.right u i t=
            chartImageForces (σ ω) ((p ω).s ∘ (p ω).C)
              (fun z => canonicalChart a K (w · ω) z.toNNReal)
              (fun z => retainedRecordForces word.xL word.xR (Fin.castLEEmb hL) (Fin.castLEEmb hR) (w · ω) z.toNNReal)
              t (.inr (Fin.cast (prefixWord_right_length (w:=word) (hL:=hL) (hR:=hR) (g:=initialRealChart a (mapOut K))) i))-(p ω).U 0)) ∧
        (∀ t≤σ ω, (Y ω).η ((p ω).s ((p ω).C t)).toNNReal=
          targetInitialChart a (mapOut K) (η ω t)) ∧
        (ForceWord.ThresholdCondition word.ρL word.ρR (w (σ ω) ω)
          (fun i => recordLeft (word.xL i) (w · ω) (σ ω))
          (fun j => recordRight (word.xR j) (w · ω) (σ ω)) →
          (Y ω).life=(I (σ ω) ω).toNNReal) := by
  intro u
  let eL := Fin.castLEEmb hL
  let eR := Fin.castLEEmb hR
  let g := initialRealChart a (mapOut K)
  let U := fun t ω => recordImageValue a K (w · ω) (min t (σ ω))
  let V := fun i t ω => recordImageMark a K word.xL word.xR eL eR (w · ω) (min t (σ ω)) i
  let c := recordImageValue a K (fun _ => 0) 0
  let J := extendedRecordClock I σ
  let S := fun ω => (I (σ ω) ω).toNNReal
  let Lcast := Fin.cast (prefixWord_left_length (w:=word) (hL:=hL) (hR:=hR) (g:=g))
  let Rcast := Fin.cast (prefixWord_right_length (w:=word) (hL:=hL) (hR:=hR) (g:=g))
  let W' := fun t ω => U (invClockT J t ω) ω-c
  let VL := fun (i : Fin u.left.length) t ω => V (.inl (Lcast i)) (invClockT J t ω) ω-c
  let VR := fun (i : Fin u.right.length) t ω => V (.inr (Rcast i)) (invClockT J t ω) ω-c
  let F' := Zhan.Retarget.timeChangeFilt F hτ hm
  let F'' := usualAugmentation F' Q
  have hφ := ConformalImage.isMapOut_mapOut hK
  obtain ⟨hU,hV⟩ := record_image_control_reads hw hc h0 hσ ha hl hr hra hK hφ p q word.xL word.ρL word.xR word.ρR eL eR
    hXL hXR hLo hRo
  obtain ⟨hUa,hUc⟩ := hSample U hU
  have hVa (i : Fin nL ⊕ Fin nR) := hSample (V i) (hV i)
  have hWa : Adapted F'' W' := fun t => ((hUa t).sub_const c).mono (Ito.le_usualAugmentation F' Q t) le_rfl
  have hLa (i : Fin u.left.length) : Adapted F'' (VL i) :=
    fun t => (((hVa (.inl (Lcast i))).1 t).sub_const c).mono (Ito.le_usualAugmentation F' Q t) le_rfl
  have hRa (i : Fin u.right.length) : Adapted F'' (VR i) :=
    fun t => (((hVa (.inr (Rcast i))).1 t).sub_const c).mono (Ito.le_usualAugmentation F' Q t) le_rfl
  have hWc (ω : Ω) : Continuous (W' · ω) := (hUc ω).sub continuous_const
  have hLc (i : Fin u.left.length) (ω : Ω) : Continuous (VL i · ω) := ((hVa (.inl (Lcast i))).2 ω).sub continuous_const
  have hRc (i : Fin u.right.length) (ω : Ω) : Continuous (VR i · ω) := ((hVa (.inr (Rcast i))).2 ω).sub continuous_const
  have hS : IsStoppingTime F'' (fun ω => (S ω:WithTop ℝ≥0)) :=
    fun t => Ito.le_usualAugmentation F' Q t _ (hSstop t)
  have hSp (ω : Ω) : 0<S ω := Real.toNNReal_pos.2 (hSpos ω)
  have hI' : I=(fun t ω => recordImageClock a K (w · ω) (min t (σ ω))) := funext fun t => funext (hI t)
  have hInv' := hInv
  rw [hI'] at hInv'
  have hRead := record_sampled_image_eq hc h0 hl hr hra hK hφ p word.xL word.xR eL eR hInv' 
  have hRead' (ω : Ω) := hRead ω
  have hSc (ω : Ω) : S ω=((p ω).s ((p ω).C (σ ω))).toNNReal := by
    simpa only [S,hI'] using (hRead' ω).1
  have hcent (ω : Ω) : c=(p ω).U 0 := (hRead' ω).2.2.1
  let A (ω : Ω) := chartImageForces (σ ω) ((p ω).s ∘ (p ω).C)
    (fun t => canonicalChart a K (w · ω) t.toNNReal)
    (fun t => retainedRecordForces word.xL word.xR eL eR (w · ω) t.toNNReal)
  have hWe (ω : Ω) (t : ℝ≥0) (ht : t≤S ω) : W' t ω=(p ω).U t-(p ω).U 0 := by
    have h : U (invClockT J t ω) ω=(p ω).U t := by
      simpa only [U,J,hI'] using ((hRead' ω).2.2.2 t (by simpa only [S,hI'] using ht)).1
    change U (invClockT J t ω) ω-c=_
    rw [h,hcent ω]
  have hLe (ω : Ω) (t : ℝ≥0) (ht : t≤S ω) (i : Fin u.left.length) :
      VL i t ω=A ω t (.inl (Lcast i))-(p ω).U 0 := by
    have h : V (.inl (Lcast i)) (invClockT J t ω) ω=A ω t (.inl (Lcast i)) := by
      simpa only [V,J,hI',A] using ((hRead' ω).2.2.2 t (by simpa only [S,hI'] using ht)).2 (.inl (Lcast i))
    change V (.inl (Lcast i)) (invClockT J t ω) ω-c=_
    rw [h,hcent ω]
  have hRe (ω : Ω) (t : ℝ≥0) (ht : t≤S ω) (i : Fin u.right.length) :
      VR i t ω=A ω t (.inr (Rcast i))-(p ω).U 0 := by
    have h : V (.inr (Rcast i)) (invClockT J t ω) ω=A ω t (.inr (Rcast i)) := by
      simpa only [V,J,hI',A] using ((hRead' ω).2.2.2 t (by simpa only [S,hI'] using ht)).2 (.inr (Rcast i))
    change V (.inr (Rcast i)) (invClockT J t ω) ω-c=_
    rw [h,hcent ω]
  obtain ⟨_,_,hX,_,_,hNL,hNR⟩ := record_force_data hw hc h0 hl hr p word.xL word.ρL word.xR word.ρR eL eR
    hXL hXR hLo hRo
  have hPath (ω : Ω) := (p ω).record_image_local_path (hc ω) (h0 ω) (hσpos ω) hl hr hra hK hφ hq
    word.xL word.ρL word.xR word.ρR eL eR
    (fun i j hij => hij) (fun i j hij => hij) hord.2.1 hord.2.2.2
    (fun i => ne_of_lt ((hXL i).2.trans_lt ha))
    (fun i => ne_of_lt ((hXR i).2.trans_lt hra)) (hX ω)
    (fun t ht i hi => by simpa only [Real.toNNReal_coe] using hNL ω t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩ i hi)
    (fun t ht i hi => by simpa only [Real.toNNReal_coe] using hNR ω t ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht⟩ i hi)
    (hfL ω) (hfR ω) (horder ω) (hthr ω)
    (B:=(B · ω)) (fun t ht => by simpa only [hI,min_eq_left ht] using hBr ω t ht)
  have hlocal (ω : Ω) : IsSLEPathUpTo q u.xL u.xR u.ρL u.ρR (W' · ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (B · ω) (S ω) := by
    have h := (hPath ω).2.1
    have he : IsSLEPathUpTo q u.xL u.xR u.ρL u.ρR
        (fun t : ℝ≥0 => (p ω).U t-(p ω).U 0)
        (fun i t => A ω t (.inl (Lcast i))-(p ω).U 0)
        (fun i t => A ω t (.inr (Rcast i))-(p ω).U 0) (B · ω) (S ω) := by
      simpa only [u,g,Lcast,Rcast,A,hSc ω,Function.comp_apply] using prefixWord_path hL hR g h
    exact isSLEPathUpTo_congr he (hWe ω 0 bot_le)
      (hLe ω 0 bot_le) (hRe ω 0 bot_le)
      (fun t ht => hWe ω t (ENNReal.coe_lt_coe.1 ht).le)
      (fun t ht => hLe ω t (ENNReal.coe_lt_coe.1 ht).le)
      (fun t ht => hRe ω t (ENNReal.coe_lt_coe.1 ht).le) (fun _ _ => rfl)
  have hEnd (ω : Ω) :
      (GoodWord u.ρL u.ρR (contWord W' VL VR S ω) ∨
        ForceWord.ThresholdCondition u.ρL u.ρR 0 (contWord W' VL VR S ω).1 (contWord W' VL VR S ω).2) ∧
      (ForceWord.ThresholdCondition word.ρL word.ρR (w (σ ω) ω)
          (fun i => recordLeft (word.xL i) (w · ω) (σ ω))
          (fun j => recordRight (word.xR j) (w · ω) (σ ω)) →
        ForceWord.ThresholdCondition u.ρL u.ρR 0 (contWord W' VL VR S ω).1 (contWord W' VL VR S ω).2) := by
    let L₀ := fun i : Fin nL => A ω (S ω) (.inl i)-(p ω).U (S ω)
    let R₀ := fun j : Fin nR => A ω (S ω) (.inr j)-(p ω).U (S ω)
    have hL₀ : (contWord W' VL VR S ω).1 = L₀ ∘ Lcast := by
      funext i
      change VL i (S ω) ω-W' (S ω) ω=_
      rw [hLe ω _ le_rfl,hWe ω _ le_rfl]
      simp only [L₀,Function.comp_apply]
      ring
    have hR₀ : (contWord W' VL VR S ω).2 = R₀ ∘ Rcast := by
      funext i
      change VR i (S ω) ω-W' (S ω) ω=_
      rw [hRe ω _ le_rfl,hWe ω _ le_rfl]
      simp only [R₀,Function.comp_apply]
      ring
    have hPair : contWord W' VL VR S ω=(L₀ ∘ Lcast,R₀ ∘ Rcast) := Prod.ext hL₀ hR₀
    obtain ⟨_,_,hρL,hρR⟩ := prefixWord_coordinates hL hR g
    have h : (GoodWord (word.ρL ∘ eL) (word.ρR ∘ eR) (L₀,R₀) ∨
        ForceWord.ThresholdCondition (word.ρL ∘ eL) (word.ρR ∘ eR) 0 L₀ R₀) ∧
        (ForceWord.ThresholdCondition word.ρL word.ρR (w (σ ω) ω)
          (fun i => recordLeft (word.xL i) (w · ω) (σ ω))
          (fun j => recordRight (word.xR j) (w · ω) (σ ω)) ↔
          ForceWord.ThresholdCondition (word.ρL ∘ eL) (word.ρR ∘ eR) 0 L₀ R₀) := by
      simpa only [L₀,R₀,A,hSc ω,Function.comp_apply] using (hPath ω).2.2
    have hGood := goodWord_cast (prefixWord_left_length (w:=word) (hL:=hL) (hR:=hR) (g:=g)).symm
      (prefixWord_right_length (w:=word) (hL:=hL) (hR:=hR) (g:=g)).symm
      (word.ρL ∘ eL) L₀ (word.ρR ∘ eR) R₀
    have hThresh := threshold_cast (prefixWord_left_length (w:=word) (hL:=hL) (hR:=hR) (g:=g)).symm
      (prefixWord_right_length (w:=word) (hL:=hL) (hR:=hR) (g:=g)).symm
      (word.ρL ∘ eL) L₀ (word.ρR ∘ eR) R₀ 0
    rw [hPair,hρL,hρR]
    exact ⟨h.1.imp hGood.1 hThresh.1,fun hT => hThresh.1 (h.2.1 hT)⟩
  obtain ⟨Y,hYm,hYlaw,hYE,hYc,hY⟩ := exists_stage_of_closed_horizon_data hq hword
    (Ito.isFilteredBrownianReal_usualAugmentation hB) hWa hLa hRa hWc hLc hRc hBc hS hSp
    (ae_of_all Q hlocal) (ae_of_all Q fun ω => (hEnd ω).1)
  have hYE' : Evolves q u Q F'' (Stage.toDrive ∘ Y) B := by
    simpa only [F'',Sec2.T24Bridge.usualAugmentation_idempotent] using hYE
  refine ⟨Y,hYm,hYlaw,hYE',hYc,?_⟩
  filter_upwards [hY] with ω hω
  have hW0' : (Y ω).W 0=0 := by
    rw [(hω.2.2.2.1 0 (hSp ω).le).1,hWe ω 0 bot_le,NNReal.coe_zero,sub_self]
  let s := fun t : ℝ≥0 => ((p ω).s ((p ω).C t)).toNNReal
  have hs := (p ω).image_clock
  have hgen : IsGeneratingTrace (fun t : ℝ≥0 => (p ω).U t-(p ω).U 0) (S ω)
      (targetInitialChart a (mapOut K) ∘ η ω ∘ clockInverse s (σ ω)) := by
    rw [hSc ω]
    exact (p ω).image_trace ((hc ω).comp continuous_real_toNNReal)
      (by simpa only [Function.comp_apply,Real.toNNReal_zero] using h0 ω)
      hl hr hra hK hC hCH hfillC hCU hclear
      (by simpa only [Function.comp_apply,Real.toNNReal_coe] using hη ω) (htrace ω)
  have htrace' := continued_trace_agrees hgen hω.1 hω.2.2.1
    (((p ω).Ucont.comp NNReal.continuous_coe).sub continuous_const).continuousOn (by simp)
    (fun t ht => ((hω.2.2.2.1 t ht.le).1).trans (hWe ω t ht.le))
  refine ⟨hω.1,hω.2.1,hW0',hSp ω,hω.2.2.1,?_,?_,fun hT => hω.2.2.2.2 ((hEnd ω).2 hT)⟩
  · intro t ht
    obtain ⟨hW,hL,hR⟩ := hω.2.2.2.1 t ht
    exact ⟨hW.trans (hWe ω t ht),fun i => (hL i).trans (hLe ω t ht i),
      fun j => (hR j).trans (hRe ω t ht j)⟩
  intro t ht
  have hmem : s t∈Icc 0 (S ω) := ⟨bot_le,by rw [hSc ω]; exact hs.2.1.monotoneOn ⟨bot_le,ht⟩ ⟨bot_le,le_rfl⟩ ht⟩
  have h := htrace' hmem
  change (Y ω).η (s t)=targetInitialChart a (mapOut K) (η ω (clockInverse s (σ ω) (s t))) at h
  rw [show clockInverse s (σ ω) (s t)=t from hs.2.1.injOn.leftInvOn_invFunOn ⟨bot_le,ht⟩] at h
  exact h


set_option maxHeartbeats 1500000 in
theorem record_image_stage_wrapper_trial (hw : Adapted F w) (hc : ∀ ω, Continuous (w · ω))
    (h0 : ∀ ω, w 0 ω=0) (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hσpos : ∀ ω, 0<σ ω)
    {a l r : ℝ} (ha : 0<a) (hl : l<0) (hr : 0<r) (hra : r<a)
    {K C : Set ℂ} (hK : IsHPHull K) (hC : IsCompact C) (hCH : C⊆Hbar)
    (hfillC : fillH C⊆C) (hCU : C⊆targetChartDomain a l r K)
    (hclear : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure K)
    (p : ∀ ω, ProtectedChartGeometry (fun t : ℝ => w t.toNNReal ω) (σ ω) a l r K (mapOut K))
    {η : Ω → ℝ≥0 → ℂ} (hη : ∀ ω, IsGeneratingTrace (w · ω) (σ ω) (η ω))
    (htrace : ∀ ω t, t∈Icc 0 (σ ω) → η ω t∈C)
    {q : ℝ} (hq : 0<q) (word : Word) {nL nR : ℕ}
    (hL : nL≤word.left.length) (hR : nR≤word.right.length)
    (hord : word.ordered)
    (hXL : ∀ i : Fin nL, word.xL (Fin.castLE hL i)∈Icc l 0)
    (hXR : ∀ i : Fin nR, word.xR (Fin.castLE hR i)∈Icc 0 r)
    (hLo : ∀ i, i∉range (Fin.castLEEmb hL) → word.xL i≤l)
    (hRo : ∀ i, i∉range (Fin.castLEEmb hR) → r≤word.xR i)
    (hword : (prefixWord word hL hR (initialRealChart a (mapOut K))).ordered)
    (hfL : ∀ ω i, ClosedForce (fun t : ℝ => w t.toNNReal ω)
      (fun t : ℝ => recordLeft (word.xL i) (w · ω) t.toNNReal) (σ ω))
    (hfR : ∀ ω j, ClosedForce (fun t : ℝ => w t.toNNReal ω)
      (fun t : ℝ => recordRight (word.xR j) (w · ω) t.toNNReal) (σ ω))
    (horder : ∀ ω t, t≤σ ω → Antitone (fun i => recordLeft (word.xL i) (w · ω) t) ∧
      (∀ i, recordLeft (word.xL i) (w · ω) t≤w t ω) ∧
      (∀ j, w t ω≤recordRight (word.xR j) (w · ω) t) ∧
      Monotone (fun j => recordRight (word.xR j) (w · ω) t))
    (hthr : ∀ ω t, t<σ ω → ¬ ForceWord.ThresholdCondition word.ρL word.ρR (w t ω)
      (fun i => recordLeft (word.xL i) (w · ω) t) (fun j => recordRight (word.xR j) (w · ω) t))
    (I : ℝ≥0 → Ω → ℝ) (hI : ∀ t ω, I t ω=recordImageClock a K (w · ω) (min t (σ ω)))
    (hτ : ∀ u, IsStoppingTime F (invClock (extendedRecordClock I σ) u))
    (hm : ∀ u v, u≤v→∀ ω, invClock (extendedRecordClock I σ) u ω ≤ invClock (extendedRecordClock I σ) v ω)
    (B : ℝ≥0 → Ω → ℝ)
    (hB : IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt F hτ hm) B Q)
    (hBc : ∀ ω, Continuous (B · ω))
    (hBr : ∀ ω t, t≤σ ω → B (I t ω).toNNReal ω=
      recordImageInnovation q a K word.xL word.ρL word.xR word.ρR (Fin.castLEEmb hL) (Fin.castLEEmb hR)
        (w · ω) t)
    (hSstop : IsStoppingTime (Zhan.Retarget.timeChangeFilt F hτ hm)
      (fun ω => ((I (σ ω) ω).toNNReal:WithTop ℝ≥0)))
    (hSpos : ∀ ω, 0<I (σ ω) ω)
    (hInv : ∀ ω u, I (invClockT (extendedRecordClock I σ) u ω) ω=min (u:ℝ) (I (σ ω) ω))
    (hSample : ∀ Y : ℝ≥0 → Ω → ℝ, StoppedScalarRead F σ Y →
      Adapted (Zhan.Retarget.timeChangeFilt F hτ hm) (fun u ω => Y (invClockT (extendedRecordClock I σ) u ω) ω) ∧
      ∀ ω, Continuous (fun u => Y (invClockT (extendedRecordClock I σ) u ω) ω)) :
    let u := prefixWord word hL hR (initialRealChart a (mapOut K))
    ∃ Y : Ω → Stage, Measurable Y ∧ HasLawOn Q (Stage.path ∘ Y) (chordal q u) ∧
      ∀ᵐ ω ∂Q, (Y ω).generated ∧ (Y ω).toDrive.frozen u ∧ (Y ω).W 0=0 ∧
        (0<(I (σ ω) ω).toNNReal) ∧ ((I (σ ω) ω).toNNReal:ℝ≥0∞)≤(Y ω).life ∧
        (∀ t≤σ ω, (Y ω).η ((p ω).s ((p ω).C t)).toNNReal=
          targetInitialChart a (mapOut K) (η ω t)) ∧
        (ForceWord.ThresholdCondition word.ρL word.ρR (w (σ ω) ω)
          (fun i => recordLeft (word.xL i) (w · ω) (σ ω))
          (fun j => recordRight (word.xR j) (w · ω) (σ ω)) →
          (Y ω).life=(I (σ ω) ω).toNNReal) := by
  intro u
  obtain ⟨Y,hYm,hYlaw,_,_,hY⟩ := record_image_stage_data hw hc h0 hσ hσpos ha hl hr hra hK hC hCH hfillC hCU hclear p
    hη htrace hq word hL hR hord hXL hXR hLo hRo hword hfL hfR horder hthr I hI hτ hm B hB hBc hBr
    hSstop hSpos hInv hSample
  refine ⟨Y,hYm,hYlaw,?_⟩
  filter_upwards [hY] with ω hω
  exact ⟨hω.1,hω.2.1,hω.2.2.1,hω.2.2.2.1,hω.2.2.2.2.1,hω.2.2.2.2.2.2.1,hω.2.2.2.2.2.2.2⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.record_image_stage_wrapper_trial
