import IGBlueprint.Lib.N4_1Seq
import IGBlueprint.Lib.N4_1Loc

/-! # Node 4.1, L3 (iii) at the exit stop of a coupling

IG.tex 1489-1494. On a signed coupling of the field and the path, node 2.2 gives
`ProjectionTest` at every stop `τ` of the driving filtration before the lifetime. Suppose the
segment of the launch is (a.s. equal to) a stopped record, and the tests of an orthonormal
sequence off the middle cap miss the track at `τ`. Then the coefficient sequence is independent
of (segment, middle field) under `paired` (`indep_paired_of_stop`). Independence is moved from the
experiment space to the law by `indepFun_of_map`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1

open IGBlueprint

/-- Independence on an experiment gives independence under the law. -/
theorem indepFun_of_map {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → α}
    (hZ : AEMeasurable Z μ) {f : α → β} {g : α → γ} (hf : AEMeasurable f (μ.map Z))
    (hg : AEMeasurable g (μ.map Z)) (h : IndepFun (f ∘ Z) (g ∘ Z) μ) :
    IndepFun f g (μ.map Z) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf hg]
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp_aemeasurable hZ)
    (hg.comp_aemeasurable hZ)] at h
  rw [AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg) hZ,
    AEMeasurable.map_map_of_aemeasurable hf hZ, AEMeasurable.map_map_of_aemeasurable hg hZ]
  exact h

/-- **L3 (iii) at a stop.** -/
theorem indep_paired_of_stop {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q A.word P F X B h)
    (hlaw : HasLawOn P (fun ω => ((X ω).path, h ω)) (paired q A.word))
    {Y : Type} [MeasurableSpace Y] {L : HField → Y} (hL : Measurable L) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) → L h = L k)
    {v : ℕ → HTest} (hv : OrthonormalSeq v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hstop : ∀ r : RecordedDrive A.word X, ∃ (τ : Ω → ℝ≥0∞)
      (hτ : IsStoppingTime (driveInfo P A.word X r) τ), (∀ᵐ ω ∂P, τ ω < (X ω).life) ∧
      (∃ S : Ω → Curve, Measurable[hτ.measurableSpace] S ∧
        S =ᵐ[P] fun ω => A.segment N (X ω).path) ∧
      ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (H ∩ (X ω).track (τ ω).toNNReal)) :
    IndepFun (fun x : Curve × HField => (A.segment N x.1, L x.2))
      (fun x => seqCoeff v (A.word.mean q) x.2) (paired q A.word) := by
  have hw : A.word.ordered := hA.1.1
  haveI : IsProbabilityMeasure P := hC.1
  have hh : Measurable h := hC.2.1.2.1
  obtain ⟨-, r, -, hAt⟩ := n2_2 q A.word hq hw P F X B h hC
  obtain ⟨τ, hτ, hτζ, ⟨S, hSm, hSe⟩, hsupp⟩ := hstop r
  have hPT := (hAt τ hτ hτζ).2.2.1
  have hG : hτ.measurableSpace ≤ mΩ := hτ.measurableSpace_le
  have hind := indepFun_seqCoeff hG hh hPT hL hloc hv hd hsupp hSm
  -- move to the law
  haveI := isProbabilityMeasure_paired hq hw
  rw [← hlaw.2]
  have hseg : AEMeasurable (fun x : Curve × HField => A.segment N x.1) (paired q A.word) :=
    (aemeasurable_segment_curve hq hN hA).comp_measurable measurable_fst
  refine indepFun_of_map hlaw.1 ?_ ?_ ?_
  · rw [hlaw.2]
    exact hseg.prodMk (hL.comp measurable_snd).aemeasurable
  · exact ((measurable_seqCoeff v _).comp measurable_snd).aemeasurable
  · refine hind.congr ?_ (Eventually.of_forall fun _ => rfl)
    filter_upwards [hSe] with ω hω
    simp only [Function.comp_apply, hω]

/-- The stop hypothesis of `indep_paired_of_stop` for one coupling. -/
def StopFor (q : ℝ) (N : Nest) (A : Launch) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Stage) (v : ℕ → HTest) : Prop :=
  ∀ r : RecordedDrive A.word X, ∃ (τ : Ω → ℝ≥0∞)
    (hτ : IsStoppingTime (driveInfo P A.word X r) τ), (∀ᵐ ω ∂P, τ ω < (X ω).life) ∧
    (∃ S : Ω → Curve, Measurable[hτ.measurableSpace] S ∧
      S =ᵐ[P] fun ω => A.segment N (X ω).path) ∧
    ∀ᵐ ω ∂P, ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (H ∩ (X ω).track (τ ω).toNNReal)

/-- **L3 (iii)** from the stop hypothesis for every completed coupling. -/
theorem indep_paired {q : ℝ} (hq : 0 < q) {N : Nest} (hN : N.valid) {A : Launch}
    (hA : A.valid N)
    {Y : Type} [MeasurableSpace Y] {L : HField → Y} (hL : Measurable L) {K : Set ℂ}
    (hloc : ∀ h k : HField, (∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ K → h φ = k φ) → L h = L k)
    {v : ℕ → HTest} (hv : OrthonormalSeq v)
    (hd : ∀ i, Disjoint (tsupport (v i : ℂ → ℝ)) K)
    (hstop : ∀ (e : Experiment) (X : e.space → Stage) (h : e.space → HField),
      CompletedCoupling q A.word e.law X h → StopFor q N A e.law X v) :
    IndepFun (fun x : Curve × HField => (A.segment N x.1, L x.2))
      (fun x => seqCoeff v (A.word.mean q) x.2) (paired q A.word) := by
  have hw : A.word.ordered := hA.1.1
  obtain ⟨e, X, h, hCC, hXh, hlaw⟩ := coupled_spec hq hw
  obtain ⟨-, ⟨F, B, hC⟩, -⟩ := id hCC
  have hlaw' : HasLawOn e.law (fun ω => ((X ω).path, h ω)) (paired q A.word) := by
    have hpp := aemeasurable_pathPair hq hw
    rw [← hlaw] at hpp
    refine ⟨hpp.comp_aemeasurable hXh, ?_⟩
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hpp hXh]
    rfl
  exact indep_paired_of_stop hq hN hA hC hlaw' hL hloc hv hd (hstop e X h hCC)

end IGBlueprint.Lib.N4_1
