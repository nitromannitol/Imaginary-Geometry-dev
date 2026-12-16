import IGBlueprint.Lib.N2_3K
import IGBlueprint.Lib.N2_3Couple

/-!
# Node 2.3, (K): the coupled law is a Borel kernel in the variance and the word

* `isCoupledLaw_of_coupling`: every optional hull coupling of an ordered word, frozen at the lifetime
  and with the trace read off the driver, has a coupled law (the argument of `exists_isCoupledLaw`).
* `isOptionalHullCoupling_canon`: a canonical coupling law (`Param12.CanonCond`) is an optional hull
  coupling of the canonical processes (Leo's `CanonCond.exists_isOptionalHullCoupling`, with the
  processes named).
* `coupled_eq_canon`: for such a law, `coupled κ w = π.map (stage of the code, field)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_3KK

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3

/-! ### A coupled law from any coupling -/

/-- The stage of a coupling: the frozen drive and the trace read off its driver. -/
def stageOfC (w : Word) {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ)
    (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : Stage :=
  { toDrive := StageLaw.driveOf w W VL VR ζ ω, η := StageLaw.ctrace (StageLaw.driveOf w W VL VR ζ ω) }

theorem isCoupledLaw_of_coupling {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    IsCoupledLaw k w (P.map fun ω => (stageOfC w W VL VR ζ ω, h ω)) := by
  have hE := hC.1
  set D : Ω → Drive := StageLaw.driveOf w W VL VR ζ with hD
  have hDm : Measurable D := StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  let X : Ω → Stage := fun ω => stageOfC w W VL VR ζ ω
  have hηm : Measurable fun ω => (X ω).η :=
    measurable_ctrace_comp (measurable_pi_iff.2 fun t => (measurable_drive_W_at t).comp hDm)
      (measurable_drive_life.comp hDm)
  have hXm : Measurable X := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hE' : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) := hEv.2
  have hX' := isMeasurableKilledDriving_of (w := w) hDm
  have hC' : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) h := by
    refine isOptionalHullCoupling_congr hC hE' hX' ?_
    filter_upwards [hgood] with ω hω
    exact ⟨rfl, fun t ht => hω.2.2 t ht⟩
  have hgen : ∀ᵐ ω ∂P, (X ω).generated := by
    have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace
      (hE := hE') hk hw
    filter_upwards [h13, hfrz, hE'.2.2.2.2] with ω h1 h2 h3
    obtain ⟨-, η₀, hη, hinf⟩ := h1
    exact StageLaw.generated_ctrace hη h2.1 h3.1 hinf
  refine ⟨⟨Ω, mΩ, P⟩, X, h,
    ⟨hXm, ⟨usualAugmentation 𝓕 P, B, hP, hC', hgen.mono fun ω hω => hω.1⟩, ?_⟩,
    (hXm.prodMk hC.2.1).aemeasurable, rfl⟩
  filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩


/-! ### Canonical coupling laws, with the canonical processes -/

section Canon

open InteractingSLE.Exist InteractingSLE.Exist.Param12 InteractingSLE.Sec2.Assembly
open InteractingSLE.Coupling InteractingSLE.Ito InteractingSLE.Exist.Staged LQGMetric
open InteractingSLE.Restart InteractingSLE.GFF
open SupercriticalConformalCovariance.GM24 (smoothDist)

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {π : Measure (XCode nL nR × DistOn upperHalfPlaneOpens)} [IsProbabilityMeasure π] {κ : ℝ}

/-- **A canonical coupling law is an optional hull coupling of the canonical processes.** -/
theorem isOptionalHullCoupling_canon (hκ : 0 < κ) (hC : CanonCond κ ((xL, xR), (ρL, ρR)) π) :
    IsOptionalHullCoupling κ xL xR ρL ρR (liftμ.{0} π)
      (filtrationFst (filtL.{0} nL nR) (DistOn upperHalfPlaneOpens))
      (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t) (fun j t p => cvR p.1.down j t)
      (fun t p => cb p.1.down t) (fun p => cζ p.1.down) (fun p => p.2) := by
  set u₀ := wordExt κ (((xL, xR), (ρL, ρR)) : WordData nL nR)
  have hu₀ : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR) (forceJumpSet xL xR) u₀ :=
    isBoundedHarmonicExtension_wordExt κ xL xR ρL ρR
  have hu₀c : ContinuousOn u₀ QuantumZipper.H := continuousOn_wordExt κ _
  have hE₀ := CanonCond.isIntegratedSLEEvolution_lift.{0} hC
  have hμp : IsProbabilityMeasure (liftμ.{0} π) := by rw [liftμ]; infer_instance
  have hμ1 := liftμ_map_fst (π := π)
  have hμ2 : (liftμ.{0} π).map Prod.snd = fieldLawW κ (((xL, xR), (ρL, ρR)) : WordData nL nR) := by
    rw [liftμ_map_snd]; exact hC.2.1
  obtain ⟨hfamS, hfamL⟩ := CanonCond.familyProps.{0} hκ hC hu₀
  have hEμ := IsIntegratedSLEEvolution.fst (X := DistOn upperHalfPlaneOpens) hμ1 hE₀
  have hZμ : IsZeroBoundaryGFF upperHalfPlaneOpens
      (fun p : ULift.{0} (XCode nL nR) × DistOn upperHalfPlaneOpens => p.2 - smoothDist upperHalfPlaneOpens u₀)
      (liftμ.{0} π) :=
    isZeroBoundaryGFF_sub_smoothDist measurable_snd hu₀c
      (isZBGFFProcess_comp_snd hμ2 (isZBGFFProcess_fieldLawW κ xL xR ρL ρR hu₀))
  have hharm : IsHarmonicDistOn (smoothDist upperHalfPlaneOpens u₀) QuantumZipper.H :=
    isHarmonicDistOn_smoothDist_of hu₀
  refine isOptionalHullCoupling_of_isFamilySampled hEμ hκ measurable_snd
    (fun u₀' hu₀' => isZBGFFProcess_comp_snd hμ2 (isZBGFFProcess_fieldLawW κ xL xR ρL ρR hu₀')) hfamS
    fun hX τ hτ hτζ => ?_
  have hl := isLocalSet_hull_of_isFamilyLocal hEμ hX hZμ hfamL hτ hτζ
  have hl' := IsLocalSet.add_dist hl hharm
  have e : (fun p : ULift.{0} (XCode nL nR) × DistOn upperHalfPlaneOpens =>
      p.2 - smoothDist upperHalfPlaneOpens u₀ + smoothDist upperHalfPlaneOpens u₀) = fun p => p.2 :=
    funext fun p => sub_add_cancel _ _
  rw [e] at hl'
  exact hl'


/-! ### The stage read off a code, for word data -/

/-- The force paths of a code, frozen at the lifetime. -/
def mkVn (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (T : ℝ≥0∞) (fL : Fin nL → ℝ≥0 → ℝ)
    (fR : Fin nR → ℝ≥0 → ℝ) : Side → ℕ → ℝ≥0 → ℝ
  | .left, i => if h : i < nL then StageLaw.frzPath (xL ⟨i, h⟩) T (fL ⟨i, h⟩) else 0
  | .right, i => if h : i < nR then StageLaw.frzPath (xR ⟨i, h⟩) T (fR ⟨i, h⟩) else 0

/-- The drive of a code, frozen at the lifetime. -/
def driveN (θ : WordData nL nR) (x : XCode nL nR) : Drive where
  W := StageLaw.frzPath 0 (cζ x) (cw x)
  V := mkVn θ.1.1 θ.1.2 (cζ x) (cvL x) (cvR x)
  life := cζ x

/-- The stage of a code: the frozen drive and the trace read off its driver. -/
def stageN (θ : WordData nL nR) (x : XCode nL nR) : Stage :=
  { toDrive := driveN θ x, η := StageLaw.ctrace (driveN θ x) }

theorem measurable_frzPathJ {α : Type*} [MeasurableSpace α] {x₀ : α → ℝ} {T : α → ℝ≥0∞}
    {f : α → ℝ≥0 → ℝ} (hx : Measurable x₀) (hT : Measurable T) (hf : Measurable f) :
    Measurable fun a => StageLaw.frzPath (x₀ a) (T a) (f a) := by
  refine StageLaw.measurable_reg (X := fun u a => StageLaw.frzVal (x₀ a) (T a) (f a) u) fun t => ?_
  unfold StageLaw.frzVal
  exact Measurable.ite (hT (measurableSet_singleton 0)) hx
    (Measurable.ite (measurableSet_lt measurable_const hT) ((measurable_pi_apply t).comp hf)
      (StageLaw.measurable_endVal.comp (hT.prodMk hf)))

theorem measurable_stageN :
    Measurable fun p : WordData nL nR × XCode nL nR => stageN p.1 p.2 := by
  have hζ : Measurable fun p : WordData nL nR × XCode nL nR => cζ p.2 := measurable_cζ.comp measurable_snd
  have hW : Measurable fun p : WordData nL nR × XCode nL nR => (driveN p.1 p.2).W :=
    measurable_frzPathJ measurable_const hζ
      ((measurable_pi_iff.2 fun t => measurable_cw_at t).comp measurable_snd)
  have hV : Measurable fun p : WordData nL nR × XCode nL nR => (driveN p.1 p.2).V := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
    cases s
    · by_cases hi : i < nL
      · simp only [driveN, mkVn, dif_pos hi]
        exact measurable_frzPathJ ((measurable_pi_apply _).comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst))) hζ
          ((measurable_pi_iff.2 fun t => measurable_cvL_at _ t).comp measurable_snd)
      · simp only [driveN, mkVn, dif_neg hi]
        exact measurable_const
    · by_cases hi : i < nR
      · simp only [driveN, mkVn, dif_pos hi]
        exact measurable_frzPathJ ((measurable_pi_apply _).comp
          (measurable_snd.comp (measurable_fst.comp measurable_fst))) hζ
          ((measurable_pi_iff.2 fun t => measurable_cvR_at _ t).comp measurable_snd)
      · simp only [driveN, mkVn, dif_neg hi]
        exact measurable_const
  have hcont : ∀ p : WordData nL nR × XCode nL nR, Continuous (driveN p.1 p.2).W ∧
      ∀ s i, Continuous ((driveN p.1 p.2).V s i) := by
    intro p
    refine ⟨StageLaw.continuous_frzPath _ _ _, fun s i => ?_⟩
    cases s
    · by_cases hi : i < nL
      · simp only [driveN, mkVn, dif_pos hi]; exact StageLaw.continuous_frzPath _ _ _
      · simp only [driveN, mkVn, dif_neg hi]; exact continuous_const
    · by_cases hi : i < nR
      · simp only [driveN, mkVn, dif_pos hi]; exact StageLaw.continuous_frzPath _ _ _
      · simp only [driveN, mkVn, dif_neg hi]; exact continuous_const
  have hD : Measurable fun p : WordData nL nR × XCode nL nR => driveN p.1 p.2 := by
    have hdec : Measurable fun p : WordData nL nR × XCode nL nR => decide (Continuous (driveN p.1 p.2).W ∧
        ∀ s i, Continuous ((driveN p.1 p.2).V s i)) := by
      have e : (fun p : WordData nL nR × XCode nL nR => decide (Continuous (driveN p.1 p.2).W ∧
          ∀ s i, Continuous ((driveN p.1 p.2).V s i))) = fun _ => true :=
        funext fun p => decide_eq_true (hcont p)
      rw [e]
      exact measurable_const
    exact StageLaw.measurable_of_comap (hW.prodMk (hV.prodMk
      ((show Measurable fun p : WordData nL nR × XCode nL nR => (driveN p.1 p.2).life from hζ).prodMk hdec)))
  have hη : Measurable fun p : WordData nL nR × XCode nL nR => (stageN p.1 p.2).η :=
    measurable_ctrace_comp hW hζ
  have hfl : Measurable fun p : WordData nL nR × XCode nL nR => decide (Continuous (stageN p.1 p.2).η) := by
    have e : (fun p : WordData nL nR × XCode nL nR => decide (Continuous (stageN p.1 p.2).η)) =
        fun _ => true := funext fun p => decide_eq_true (StageLaw.continuous_creg _)
    rw [e]
    exact measurable_const
  exact StageLaw.measurable_of_comap (hD.prodMk (hη.prodMk hfl))

/-- The word data of a word. -/
def wdOf (w : Word) : WordData w.left.length w.right.length := ((w.xL, w.xR), (w.ρL, w.ρR))

/-- **The coupled law from a canonical coupling law.** -/
theorem coupled_eq_canon {w : Word} (hκ : 0 < κ) (hw : w.ordered)
    {π : Measure (XCode w.left.length w.right.length × DistOn upperHalfPlaneOpens)} [IsProbabilityMeasure π]
    (hC : CanonCond κ (wdOf w) π) :
    coupled κ w = π.map fun y => (stageN (wdOf w) y.1, (y.2 : HField)) := by
  have hC' := isOptionalHullCoupling_canon hκ hC
  have : IsProbabilityMeasure (liftμ.{0} π) := by rw [liftμ]; infer_instance
  have hμ := isCoupledLaw_of_coupling hκ hw hC'
  set G : XCode w.left.length w.right.length × DistOn upperHalfPlaneOpens → Stage × HField :=
    fun y => (stageN (wdOf w) y.1, (y.2 : HField)) with hG
  have hGm : Measurable G :=
    (measurable_stageN.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have hg : Measurable fun p : ULift.{0} (XCode w.left.length w.right.length) × DistOn upperHalfPlaneOpens =>
      (p.1.down, p.2) := (measurable_down.comp measurable_fst).prodMk measurable_snd
  have e : (liftμ.{0} π).map (fun ω => (stageOfC w (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t)
      (fun j t p => cvR p.1.down j t) (fun p => cζ p.1.down) ω, (ω.2 : HField))) = π.map G := by
    have e1 : (fun ω : ULift.{0} (XCode w.left.length w.right.length) × DistOn upperHalfPlaneOpens =>
        (stageOfC w (fun t p => Wl t p.1) (fun i t p => cvL p.1.down i t)
          (fun j t p => cvR p.1.down j t) (fun p => cζ p.1.down) ω, (ω.2 : HField))) =
        G ∘ fun p => (p.1.down, p.2) := by
      funext ω
      refine Prod.ext ?_ rfl
      show stageOfC _ _ _ _ _ ω = stageN _ _
      unfold stageOfC stageN
      congr 1
    rw [e1, ← Measure.map_map hGm hg, liftμ, Measure.map_map hg measurable_liftUp]
    congr 1
    exact Measure.map_id
  rw [e] at hμ
  have hspec : IsCoupledLaw κ w (coupled κ w) := Classical.epsilon_spec ⟨_, hμ⟩
  exact isCoupledLaw_unique hκ hw hspec hμ


/-- **The coupled law from a canonical coupling law**, for word data matching the word. -/
theorem coupled_eq_canonJ {w : Word} {θ : WordData nL nR} (hκ : 0 < κ)
    (hF : IsOrderedForceWord θ.1.1 θ.1.2) (hL : w.left.length = nL) (hR : w.right.length = nR)
    (hxL : ∀ i, θ.1.1 (Fin.cast hL i) = w.xL i) (hxR : ∀ j, θ.1.2 (Fin.cast hR j) = w.xR j)
    (hρL : ∀ i, θ.2.1 (Fin.cast hL i) = w.ρL i) (hρR : ∀ j, θ.2.2 (Fin.cast hR j) = w.ρR j)
    {π : Measure (XCode nL nR × DistOn upperHalfPlaneOpens)} [IsProbabilityMeasure π]
    (hC : CanonCond κ θ π) :
    coupled κ w = π.map fun y => (stageN θ y.1, (y.2 : HField)) := by
  subst hL hR
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := θ
  have e : (((a, b), (c, d)) : WordData w.left.length w.right.length) = wdOf w := by
    simp only [Fin.cast_eq_self] at hxL hxR hρL hρR
    simp only [wdOf, Prod.mk.injEq]
    exact ⟨⟨funext hxL, funext hxR⟩, funext hρL, funext hρR⟩
  rw [e] at hC hF ⊢
  exact coupled_eq_canon hκ hF hC

end Canon

/-! ### The kernel for fixed numbers of marks -/

section Kernel

open InteractingSLE.Exist InteractingSLE.Exist.Param12 InteractingSLE.Sec2.Assembly LQGMetric
open IGBlueprint.Lib.N2_3K InteractingSLE.Exist.Staged

variable {nL nR : ℕ}

/-- The word of word data. -/
def wordOf (θ : WordData nL nR) : Word :=
  ⟨List.ofFn fun i => (θ.1.1 i, θ.2.1 i), List.ofFn fun j => (θ.1.2 j, θ.2.2 j)⟩

/-- The stage-and-field map of word data. -/
def GN (θ : WordData nL nR) (y : XCode nL nR × DistOn upperHalfPlaneOpens) : Stage × HField :=
  (stageN θ y.1, (y.2 : HField))

theorem measurable_GN : Measurable fun p : WordData nL nR × (XCode nL nR × DistOn upperHalfPlaneOpens) =>
    GN p.1 p.2 :=
  (measurable_stageN.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)

/-- The law kernel of a canonical coupling law. -/
def lawK : Kernel ((ℝ × WordData nL nR) × ProbabilityMeasure (XCode nL nR × DistOn upperHalfPlaneOpens))
    (Stage × HField) where
  toFun r := (r.2 : Measure _).map (GN r.1.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have e : ∀ r : (ℝ × WordData nL nR) × ProbabilityMeasure (XCode nL nR × DistOn upperHalfPlaneOpens),
        (r.2 : Measure _).map (GN r.1.2) s = (r.2 : Measure _)
          {y | (r.1, y) ∈ {q : (ℝ × WordData nL nR) × (XCode nL nR × DistOn upperHalfPlaneOpens) |
            GN q.1.2 q.2 ∈ s}} := fun r => by
      have hg : Measurable (GN r.1.2) := measurable_GN.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hg hs]
      rfl
    simp_rw [e]
    exact measurable_measure_section (measurable_GN.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hs)

theorem exists_kernelN : ∃ μ : Kernel (ℝ × WordData nL nR) (Stage × HField),
    ∀ θ : ℝ × WordData nL nR, 0 < θ.1 → IsOrderedForceWord θ.2.1.1 θ.2.1.2 →
      μ θ = coupled θ.1 (wordOf θ.2) := by
  have hC := measurableSet_canonCondJ (nL := nL) (nR := nR)
  have hΘ₀ : MeasurableSet {θ : ℝ × WordData nL nR | 0 < θ.1 ∧ IsOrderedForceWord θ.2.1.1 θ.2.1.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurable_snd (measurableSet_isOrderedForceWord nL nR))
  obtain ⟨μ, hμ, -⟩ := exists_kernel_of_unique hC hΘ₀ lawK (fun θ => coupled θ.1 (wordOf θ.2))
    (fun θ hθ => by
      obtain ⟨κ, ⟨xL, xR⟩, ⟨ρL, ρR⟩⟩ := θ
      obtain ⟨π, hπ⟩ := exists_canonCond (ρL := ρL) (ρR := ρR) hθ.1 hθ.2
      exact ⟨π, hπ⟩)
    (fun θ hθ z hz => by
      have hL : (wordOf θ.2).left.length = nL := List.length_ofFn
      have hR : (wordOf θ.2).right.length = nR := List.length_ofFn
      refine (coupled_eq_canonJ hθ.1 hθ.2 hL hR ?_ ?_ ?_ ?_ hz).symm <;> intro ⟨k, hk⟩
      · show θ.2.1.1 ⟨k, _⟩ = ((wordOf θ.2).left[k]'hk).1
        simp only [wordOf, List.getElem_ofFn]
      · show θ.2.1.2 ⟨k, _⟩ = ((wordOf θ.2).right[k]'hk).1
        simp only [wordOf, List.getElem_ofFn]
      · show θ.2.2.1 ⟨k, _⟩ = ((wordOf θ.2).left[k]'hk).2
        simp only [wordOf, List.getElem_ofFn]
      · show θ.2.2.2 ⟨k, _⟩ = ((wordOf θ.2).right[k]'hk).2
        simp only [wordOf, List.getElem_ofFn])
  exact ⟨μ, fun θ h1 h2 => hμ θ ⟨h1, h2⟩⟩

end Kernel

/-! ### Pieced over the numbers of marks -/

section Words

open InteractingSLE.Exist.Staged

/-- The word data of a word, padded or cut to given numbers of marks. -/
def encN (nL nR : ℕ) (w : Word) : WordData nL nR :=
  ((fun i => (w.left.getD i (0, 0)).1, fun j => (w.right.getD j (0, 0)).1),
    (fun i => (w.left.getD i (0, 0)).2, fun j => (w.right.getD j (0, 0)).2))

theorem measurable_option_getD (d : ℝ × ℝ) : Measurable fun o : Option (ℝ × ℝ) => o.getD d := by
  intro A hA
  have e : (fun o : Option (ℝ × ℝ) => o.getD d) ⁻¹' A = some '' A ∪ {o | o = none ∧ d ∈ A} := by
    ext o
    cases o <;> simp
  rw [e]
  refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom
    (mem_insert_of_mem _ ⟨A, hA, rfl⟩)) ?_
  by_cases hd : d ∈ A
  · have e2 : {o : Option (ℝ × ℝ) | o = none ∧ d ∈ A} = {none} := by ext o; simp [hd]
    rw [e2]
    exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
  · have e2 : {o : Option (ℝ × ℝ) | o = none ∧ d ∈ A} = ∅ := by ext o; simp [hd]
    rw [e2]
    exact MeasurableSet.empty

theorem measurableSet_none : MeasurableSet ({none} : Set (Option (ℝ × ℝ))) :=
  MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)

theorem measurable_left_get (i : ℕ) : Measurable fun w : Word => w.left[i]? :=
  (measurable_pi_apply i).comp ((comap_measurable fun l : Marks => fun i : ℕ => l[i]?).comp
    (measurable_fst.comp (comap_measurable fun w : Word => (w.left, w.right))))

theorem measurable_right_get (i : ℕ) : Measurable fun w : Word => w.right[i]? :=
  (measurable_pi_apply i).comp ((comap_measurable fun l : Marks => fun i : ℕ => l[i]?).comp
    (measurable_snd.comp (comap_measurable fun w : Word => (w.left, w.right))))

theorem measurable_length {f : Word → Marks} (hf : ∀ i : ℕ, Measurable fun w => (f w)[i]?) :
    Measurable fun w => (f w).length := by
  have hle : ∀ n, MeasurableSet {w | (f w).length ≤ n} := fun n => by
    have e : {w | (f w).length ≤ n} = (fun w => (f w)[n]?) ⁻¹' {none} := by
      ext w; simp [List.getElem?_eq_none_iff]
    rw [e]
    exact hf n measurableSet_none
  refine measurable_to_countable' fun n => ?_
  cases n with
  | zero =>
    have e : (fun w => (f w).length) ⁻¹' {0} = {w | (f w).length ≤ 0} := by ext w; simp
    rw [e]; exact hle 0
  | succ m =>
    have e : (fun w => (f w).length) ⁻¹' {m + 1} = {w | (f w).length ≤ m + 1} \ {w | (f w).length ≤ m} := by
      ext w; simp only [mem_preimage, mem_singleton_iff, mem_diff, mem_setOf_eq]; omega
    rw [e]; exact (hle _).diff (hle _)

theorem measurable_encN (nL nR : ℕ) : Measurable (encN nL nR) := by
  have hl : ∀ i : ℕ, Measurable fun w : Word => w.left.getD i (0, 0) := fun i => by
    simp_rw [List.getD_eq_getElem?_getD]
    exact (measurable_option_getD _).comp (measurable_left_get i)
  have hr : ∀ i : ℕ, Measurable fun w : Word => w.right.getD i (0, 0) := fun i => by
    simp_rw [List.getD_eq_getElem?_getD]
    exact (measurable_option_getD _).comp (measurable_right_get i)
  unfold encN
  exact ((measurable_pi_iff.2 fun i : Fin nL => measurable_fst.comp (hl i)).prodMk
    (measurable_pi_iff.2 fun j : Fin nR => measurable_fst.comp (hr j))).prodMk
    ((measurable_pi_iff.2 fun i : Fin nL => measurable_snd.comp (hl i)).prodMk
    (measurable_pi_iff.2 fun j : Fin nR => measurable_snd.comp (hr j)))

theorem encN_self (w : Word) : encN w.left.length w.right.length w = wdOf w := by
  simp only [encN, wdOf, List.getD_eq_getElem?_getD]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext i <;>
    simp [Word.xL, Word.xR, Word.ρL, Word.ρR]

theorem wordOf_wdOf (w : Word) : wordOf (wdOf w) = w := by
  obtain ⟨l, r⟩ := w
  simp only [wordOf, wdOf, Word.mk.injEq]
  constructor
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [Word.xL, Word.ρL]
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [Word.xR, Word.ρR]

/-- **(K) on variance and word: the coupled law is a Borel kernel.** -/
theorem exists_coupled_kernel : ∃ L : ℝ × Word → Measure (Stage × HField), Measurable L ∧
    ∀ q : ℝ, ∀ w : Word, 0 < q → w.ordered → L (q, w) = coupled q w := by
  choose μ hμ using fun n : ℕ × ℕ => exists_kernelN (nL := n.1) (nR := n.2)
  set F : (ℝ × Word) × (ℕ × ℕ) → Measure (Stage × HField) := fun p => μ p.2 (p.1.1, encN p.2.1 p.2.2 p.1.2)
  have hF : Measurable F := measurable_from_prod_countable_left fun n =>
    (μ n).measurable.comp (measurable_fst.prodMk ((measurable_encN n.1 n.2).comp measurable_snd))
  have hlen : Measurable fun x : ℝ × Word => (x.2.left.length, x.2.right.length) :=
    ((measurable_length measurable_left_get).comp measurable_snd).prodMk
      ((measurable_length measurable_right_get).comp measurable_snd)
  refine ⟨fun x => F (x, (x.2.left.length, x.2.right.length)), hF.comp (measurable_id.prodMk hlen),
    fun q w hq hw => ?_⟩
  have h := hμ (w.left.length, w.right.length) (q, encN w.left.length w.right.length w) hq
    (by rw [encN_self]; exact hw)
  simp only [F]
  rw [h]
  simp only [encN_self, wordOf_wdOf]

/-- The coupled law of an ordered word is a probability measure. -/
theorem isProbabilityMeasure_coupled {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    IsProbabilityMeasure (coupled q w) := by
  obtain ⟨μ, hμ⟩ := exists_isCoupledLaw hq hw
  have hspec : IsCoupledLaw q w (coupled q w) := Classical.epsilon_spec ⟨μ, hμ⟩
  obtain ⟨e, X, h, F, B, hP, -, -, -, he⟩ := isCoupledLaw_data hspec
  rw [he]
  infer_instance

end Words

end IGBlueprint.Lib.N2_3KK
