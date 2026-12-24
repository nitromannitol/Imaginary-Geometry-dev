import IGBlueprint.Lib.PrintedP8aMeans
import IGBlueprint.Lib.N5_2FinD

/-!
# The conditional laws given one boundary flow line and given two

The continuous version of a line carries the curve: the curve is almost surely a function of the
rational coordinates of the version, and its finite trace is the range of the version.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PrintedP8a

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Sec7
  InteractingSLE.Sec6
open InteractingSLE.Sec7.Lemma71G

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The continuous version of a boundary flow line, with the curve read from it. -/
theorem exists_line {k x θ : ℝ} {b : Steps} {h : Ω → HField} {X : Ω → Curve} (hk : flowing k)
    (hb : b.valid) (hh : IsGFFWithBoundaryData P h b.value b.changes)
    (hX : BoundaryLine k b x θ P h X) {u₀ : ℂ → ℝ}
    (hu₀ : IsBoundedHarmonicExtension b.value b.changes u₀) :
    ∃ R : Ω → ℝ≥0 → ℂ, Line (centredField h u₀) P R ∧
      (∃ X' : Ω → Curve, Measurable[MeasurableSpace.comap (fun ω => pathCoord (R ω)) inferInstance] X' ∧
        X =ᵐ[P] X') ∧
      ∀ᵐ ω ∂P, (X ω).finiteTrace = range (R ω) := by
  obtain ⟨-, η, ζ, hη, hXe⟩ := hX
  obtain ⟨R, hc, h0, him, hm, hdet, hloc, hcl, hv⟩ :=
    exists_line_version hk.1 hk.2 hb hh hη hu₀
  have htr := IGBlueprint.Lib.N5_2.ae_transient hk.1 (IGBlueprint.Lib.N5_2.word_ordered b k x θ) hη
  have hinj := Theorem15.ae_injOn_of_isFlowLine Theorem15.aux25Statement hk.1 hk.2 hη
  have hrange : ∀ ω, IsClosed (range (R ω)) := fun ω => by
    have e : R ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ⊤} = range (R ω) := by simp
    exact e ▸ hcl ω ⊤
  have hkey : ∀ᵐ ω ∂P, X ω = coordCurve (pathCoord (R ω)) ∧
      (X ω).finiteTrace = range (R ω) := by
    filter_upwards [hXe, hv, htr, hinj] with ω hX hv htr hinj
    have heq : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → R ω t = η ω t := fun t ht => by
      rw [hv t, min_eq_left ht, ENNReal.toNNReal_coe]
    have hfin : ∀ s : ℝ≥0, min (s : ℝ≥0∞) (ζ ω) ≠ ⊤ := fun s =>
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have hfrz : ∀ s : ℝ≥0, R ω s = R ω (min (s : ℝ≥0∞) (ζ ω)).toNNReal := fun s => by
      rw [hv s, hv (min (s : ℝ≥0∞) (ζ ω)).toNNReal, ENNReal.coe_toNNReal (hfin s), min_assoc,
        min_self]
    have hinj' : InjOn (R ω) {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ ω} := fun a ha c hc' e => by
      refine hinj ha hc' ?_
      rwa [← heq a ha, ← heq c hc']
    have htr' : ζ ω = ⊤ → Tendsto (pt ∘ R ω) atTop (𝓝 pole) := fun hζ => by
      have e : R ω = η ω := funext fun t => heq t (by rw [hζ]; exact le_top)
      rw [e]
      exact htr hζ
    have hXR : X ω = completedTrace (R ω) (ζ ω) := by
      rw [hX]
      exact IGBlueprint.Lib.N5_2Fin.ct_congr fun t ht => (heq t ht).symm
    refine ⟨hXR.trans (coordCurve_pathCoord (hc ω) hinj' hfrz htr').symm, ?_⟩
    have hr : IGBlueprint.Lib.N5_2.Regular (R ω) (ζ ω) := ⟨(hc ω).continuousOn, htr'⟩
    rw [hXR, IGBlueprint.Lib.N5_2.finiteTrace_completed hr]
    refine (image_subset_range _ _).antisymm ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨(min (s : ℝ≥0∞) (ζ ω)).toNNReal, ?_, (hfrz s).symm⟩
    show ((min (s : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0∞) ≤ ζ ω
    rw [ENNReal.coe_toNNReal (hfin s)]
    exact min_le_right _ _
  refine ⟨R, ⟨hc, ⟨x, h0⟩, him, hm, hdet, hloc, hrange⟩, ⟨fun ω => coordCurve (pathCoord (R ω)),
    measurable_coordCurve.comp (comap_measurable _), hkey.mono fun ω h => h.1⟩,
    hkey.mono fun ω h => h.2⟩

omit mΩ in
theorem comap_pathCoord_le_pairHist (R₁ R₂ : Ω → ℝ≥0 → ℂ) (i : Fin 2) :
    MeasurableSpace.comap (fun ω => pathCoord ((![R₁, R₂]) i ω)) inferInstance
      ≤ pairHist R₁ R₂ := by
  have h1 : (fun ω => pathCoord ((![R₁, R₂]) i ω)) = (fun x : Fin 2 → Hist => (x i).2) ∘
      fun ω (j : Fin 2) => histOf (pathCoord ((![R₁, R₂]) j ω)) ⊤ := by
    funext ω q
    exact (stopCoord_of_le le_top).symm
  unfold pairHist stoppedHistSigma
  rw [h1, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.comap_le (measurable_snd.comp (measurable_pi_apply i)))

/-- The finite traces of two curves in the half plane, as a set valued variable. -/
theorem measurable_traces :
    Measurable[_, hittingSigma] fun p : Curve × Curve =>
      (p.1.finiteTrace ∪ p.2.finiteTrace) ∩ QuantumZipper.H := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, hUH, rfl⟩
  have e : (fun p : Curve × Curve => (p.1.finiteTrace ∪ p.2.finiteTrace) ∩ QuantumZipper.H) ⁻¹'
      {A | (A ∩ U).Nonempty} =
      Prod.fst ⁻¹' ((fun c : Curve => c.finiteTrace) ⁻¹' {A | (A ∩ U).Nonempty}) ∪
        Prod.snd ⁻¹' ((fun c : Curve => c.finiteTrace) ⁻¹' {A | (A ∩ U).Nonempty}) := by
    ext p
    have e1 : (p.1.finiteTrace ∪ p.2.finiteTrace) ∩ QuantumZipper.H ∩ U
        = p.1.finiteTrace ∩ U ∪ p.2.finiteTrace ∩ U := by
      rw [inter_assoc, inter_eq_right.2 hUH, union_inter_distrib_right]
    show ((p.1.finiteTrace ∪ p.2.finiteTrace) ∩ QuantumZipper.H ∩ U).Nonempty ↔
      (p.1.finiteTrace ∩ U).Nonempty ∨ (p.2.finiteTrace ∩ U).Nonempty
    rw [e1, union_nonempty]
  rw [e]
  have hm : MeasurableSet ((fun c : Curve => c.finiteTrace) ⁻¹' {A | (A ∩ U).Nonempty}) :=
    IGBlueprint.Lib.N4_5M.measurable_finiteTrace
      (MeasurableSpace.measurableSet_generateFrom ⟨U, hU, hUH, rfl⟩)
  exact (measurable_fst hm).union (measurable_snd hm)

/-- The union mean of two boundary flow lines is, pairing by pairing, a measurable function of the
two curves. -/
def UnionMeanReadable {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ (k x y θ φ : ℝ), flowing k → ∀ (b : Steps), b.valid →
  ∀ (h : Ω → HField), IsGFFWithBoundaryData P h b.value b.changes →
  ∀ (X Y : Ω → Curve), BoundaryLine k b x θ P h X → BoundaryLine k b y φ P h Y →
  ∀ (F : ℂ → ℝ), IsBoundedHarmonicExtension b.value b.changes F →
  ∀ (h₀ : Ω → HField), LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P →
  (∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z) →
  ∀ (AX AY : Ω → Set ℂ),
    Measurable[mΩ, hittingSigma] AX → Measurable[mΩ, hittingSigma] AY →
    (∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H) →
    (∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H) →
  ∀ (g : Ω → HField), IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g →
  ∀ (ψ : HTest), ∃ Ψ : Curve × Curve → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, g ω ψ = Ψ (X ω, Y ω)

/-- The conditional law given a variable `F` from which the two curves are read by `c₁`, `c₂`. -/
theorem green_given_curves {h₀ : Ω → HField}
    (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    {R₁ R₂ : Ω → ℝ≥0 → ℂ} (L₁ : Line h₀ P R₁) (L₂ : Line h₀ P R₂)
    (h : Ω → HField) (s : HField) (hsplit : ∀ ω, h ω = h₀ ω + s)
    (hs : IsHarmonicDistOn s QuantumZipper.H)
    {S : Type} [MeasurableSpace S] {F F' : Ω → S}
    (hF' : Measurable[pairHist R₁ R₂] F') (hFF' : F =ᵐ[P] F')
    (c₁ c₂ : S → Curve) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂)
    (ht : ∀ᵐ ω ∂P, (c₁ (F ω)).finiteTrace = range (R₁ ω) ∧
      (c₂ (F ω)).finiteTrace = range (R₂ ω))
    (A' : Ω → Set ℂ)
    (hA' : ∀ ω, A' ω = QuantumZipper.H \ ((c₁ (F ω)).finiteTrace ∪ (c₂ (F ω)).finiteTrace))
    (hmean : ∀ g : Ω → HField, IsLocalSetMean (pairSet R₁ R₂) h₀ P g → ∀ ψ : HTest,
      ∃ Ψ : S → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, g ω ψ = Ψ (F ω)) :
    ∃ g : Ω → HField, IsLocalSetMean (pairSet R₁ R₂) h₀ P g ∧
      (∀ᵐ ω ∂P, HarmonicDist (U := upperHalfPlaneOpens) (g ω + s) (A' ω)) ∧
      GreenGiven (U := upperHalfPlaneOpens) P (readSigma P F) h (fun ω => g ω + s) A' := by
  have hℋ := pairHist_le L₁ L₂
  have hF'm : Measurable F' := hF'.mono hℋ le_rfl
  have hF'G := measurable_readSigma_version (P := P) hF'm hFF'
  set B : S → Set ℂ := fun p =>
    ((c₁ p).finiteTrace ∪ (c₂ p).finiteTrace) ∩ QuantumZipper.H with hB_def
  have hBm : Measurable[_, hittingSigma] B := by
    have h := measurable_traces.comp (hc₁.prodMk hc₂)
    exact h
  have hBA : ∀ᵐ ω ∂P, B (F' ω) = pairSet R₁ R₂ ω := by
    filter_upwards [hFF', ht] with ω hω ht
    simp only [hB_def]
    rw [← hω, ht.1, ht.2]
    rfl
  have hA'A : ∀ᵐ ω ∂P, A' ω = QuantumZipper.H \ pairSet R₁ R₂ ω := by
    filter_upwards [ht] with ω ht
    rw [hA', ht.1, ht.2]
    ext z
    simp only [pairSet, Set.mem_sdiff, mem_inter_iff]
    tauto
  refine green_given hh₀ L₁ L₂ h s hsplit hs (IGBlueprint.Lib.N21_3.readSigma_le P F)
    (readSigma_le_aeSigma hF' hFF') A' hA'A (fun φ => ?_) fun g hg ψ => ?_
  · refine ⟨fun ω => QuantumZipper.zeroGFFTestCov
      (QuantumZipper.H \ relClosureH (B (F' ω))) φ φ, ?_, ?_⟩
    · exact ((measurable_zeroGFFTestCov_compl φ φ).comp hBm).comp hF'G
    · filter_upwards [hA'A, hBA] with ω h1 h2
      have ho : IsOpen (QuantumZipper.H \ pairSet R₁ R₂ ω) :=
        isOpen_compl_pairSet (L₁.closed ω) (L₂.closed ω)
      rw [h1, h2, relClosureH_eq (show pairSet R₁ R₂ ω ⊆ QuantumZipper.H from inter_subset_right) ho]
  · obtain ⟨Ψ, hΨ, he⟩ := hmean g hg ψ
    refine ⟨fun ω => Ψ (F' ω), hΨ.comp hF'G, ?_⟩
    filter_upwards [he, hFF'] with ω h1 h2
    rw [h1, h2]

/-- **The three conditional laws.** The means of the field given both lines and given each of them,
with the local sets and the local set means from which they are built. -/
theorem exists_means {k x y θ φ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h b.value b.changes) {X Y : Ω → Curve}
    (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y) {u₀ : ℂ → ℝ}
    (hu₀ : IsBoundedHarmonicExtension b.value b.changes u₀) (h4 : UnionMeanReadable P) :
    ∃ (AX AY : Ω → Set ℂ) (g gX gY : Ω → HField),
      let h₀ := centredField h u₀
      let s := SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u₀
      (Measurable[mΩ, hittingSigma] AX ∧ Measurable[mΩ, hittingSigma] AY) ∧
      (∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H ∧
        AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H) ∧
      (IsLocalSet AX h₀ P ∧ IsLocalSet AY h₀ P) ∧
      LQGMetric.CondIndepEv (MeasurableSpace.comap h₀ inferInstance)
        (MeasurableSpace.comap AX hittingSigma) (MeasurableSpace.comap AY hittingSigma) P ∧
      ((∀ ω, ∀ z ∈ lowerUnion (AX ω),
          ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (AX ω)) z)) ∧
        ∀ ω, ∀ z ∈ lowerUnion (AY ω),
          ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (AY ω)) z)) ∧
      (IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g ∧ IsLocalSetMean AX h₀ P gX ∧
        IsLocalSetMean AY h₀ P gY) ∧
      (∀ᵐ ω ∂P, HarmonicDist (U := upperHalfPlaneOpens) (g ω + s)
          (QuantumZipper.H \ ((X ω).finiteTrace ∪ (Y ω).finiteTrace)) ∧
        HarmonicDist (U := upperHalfPlaneOpens) (gX ω + s) (QuantumZipper.H \ (X ω).finiteTrace) ∧
        HarmonicDist (U := upperHalfPlaneOpens) (gY ω + s) (QuantumZipper.H \ (Y ω).finiteTrace)) ∧
      GreenGiven (U := upperHalfPlaneOpens) P (readSigma P (fun ω => (X ω, Y ω))) h
        (fun ω => g ω + s) (fun ω => QuantumZipper.H \ ((X ω).finiteTrace ∪ (Y ω).finiteTrace)) ∧
      GreenGiven (U := upperHalfPlaneOpens) P (readSigma P X) h (fun ω => gX ω + s)
        (fun ω => QuantumZipper.H \ (X ω).finiteTrace) ∧
      GreenGiven (U := upperHalfPlaneOpens) P (readSigma P Y) h (fun ω => gY ω + s)
        (fun ω => QuantumZipper.H \ (Y ω).finiteTrace) := by
  obtain ⟨R₁, L₁, ⟨X', hX'm, hXX'⟩, htX⟩ := exists_line hk hb hh hX hu₀
  obtain ⟨R₂, L₂, ⟨Y', hY'm, hYY'⟩, htY⟩ := exists_line hk hb hh hY hu₀
  have hh₀ := Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have hs := Coupling.isHarmonicDistOn_smoothDist_of hu₀
  have hsplit : ∀ ω, h ω = centredField h u₀ ω +
      SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u₀ :=
    fun ω => (sub_add_cancel _ _).symm
  have hsplit' : ∀ ω (ψ : HTest), h ω ψ = centredField h u₀ ω ψ + ∫ z, u₀ z * ψ z := by
    intro ω ψ
    rw [← Coupling.smoothDist_apply_eq (fun z hz => (hu₀.1 z hz).1.continuousAt.continuousWithinAt) ψ,
      hsplit ω]
    rfl
  have hAX := measurable_pairSet L₁ L₁
  have hAY := measurable_pairSet L₂ L₂
  have hAXX : ∀ᵐ ω ∂P, pairSet R₁ R₁ ω = (X ω).finiteTrace ∩ QuantumZipper.H := by
    filter_upwards [htX] with ω hω
    simp only [pairSet, union_self, hω]
  have hAYY : ∀ᵐ ω ∂P, pairSet R₂ R₂ ω = (Y ω).finiteTrace ∩ QuantumZipper.H := by
    filter_upwards [htY] with ω hω
    simp only [pairSet, union_self, hω]
  have hX'h : ∀ R : Ω → ℝ≥0 → ℂ, Measurable[pairHist R₁ R] X' := fun R =>
    hX'm.mono (comap_pathCoord_le_pairHist R₁ R 0) le_rfl
  have hY'h : Measurable[pairHist R₂ R₂] Y' :=
    hY'm.mono (comap_pathCoord_le_pairHist R₂ R₂ 0) le_rfl
  -- both lines
  have hXY' : Measurable[pairHist R₁ R₂] fun ω => (X' ω, Y' ω) := by
    have h2 : Measurable[pairHist R₁ R₂] Y' :=
      hY'm.mono (comap_pathCoord_le_pairHist R₁ R₂ 1) le_rfl
    exact (hX'h R₂).prodMk h2
  have hXY : (fun ω => (X ω, Y ω)) =ᵐ[P] fun ω => (X' ω, Y' ω) := by
    filter_upwards [hXX', hYY'] with ω h1 h2
    rw [h1, h2]
  obtain ⟨g, hg, hgh, hgG⟩ := green_given_curves hh₀ L₁ L₂ h _ hsplit hs hXY' hXY
    Prod.fst Prod.snd measurable_fst measurable_snd (htX.and htY)
    (fun ω => QuantumZipper.H \ ((X ω).finiteTrace ∪ (Y ω).finiteTrace)) (fun _ => rfl)
    (fun g hg ψ => h4 k x y θ φ hk b hb h hh X Y hX hY u₀ hu₀ _ hh₀ hsplit' _ _ hAX hAY hAXX hAYY g
      (by rw [pairSet_union]; exact hg) ψ)
  -- the first line alone
  obtain ⟨gX, hgX, hgXh, hgXG⟩ := green_given_curves hh₀ L₁ L₁ h _ hsplit hs (hX'h R₁) hXX'
    id id measurable_id measurable_id (htX.and htX)
    (fun ω => QuantumZipper.H \ (X ω).finiteTrace) (fun ω => by simp)
    (fun g hg ψ => by
      obtain ⟨Ψ, hΨ, he⟩ := h4 k x x θ θ hk b hb h hh X X hX hX u₀ hu₀ _ hh₀ hsplit' _ _ hAX hAX
        hAXX hAXX g (by simp only [union_self]; exact hg) ψ
      exact ⟨fun c => Ψ (c, c), hΨ.comp (measurable_id.prodMk measurable_id), he⟩)
  obtain ⟨gY, hgY, hgYh, hgYG⟩ := green_given_curves hh₀ L₂ L₂ h _ hsplit hs hY'h hYY'
    id id measurable_id measurable_id (htY.and htY)
    (fun ω => QuantumZipper.H \ (Y ω).finiteTrace) (fun ω => by simp)
    (fun g hg ψ => by
      obtain ⟨Ψ, hΨ, he⟩ := h4 k y y φ φ hk b hb h hh Y Y hY hY u₀ hu₀ _ hh₀ hsplit' _ _ hAY hAY
        hAYY hAYY g (by simp only [union_self]; exact hg) ψ
      exact ⟨fun c => Ψ (c, c), hΨ.comp (measurable_id.prodMk measurable_id), he⟩)
  refine ⟨pairSet R₁ R₁, pairSet R₂ R₂, g, gX, gY, ⟨hAX, hAY⟩, hAXX.and hAYY,
    ⟨isLocalSet_pairSet hh₀ L₁ L₁, isLocalSet_pairSet hh₀ L₂ L₂⟩, ?_,
    ⟨unbounded_pairSet L₁ L₁, unbounded_pairSet L₂ L₂⟩,
    ⟨by rw [pairSet_union]; exact hg, hgX, hgY⟩, ?_, hgG, hgXG, hgYG⟩
  · exact condIndepEv_of_le_aeSigma hh₀.measurable.comap_le
      ((measurable_iff_comap_le.1 hAY)) (comap_pairSet_le_aeSigma L₁ L₁)
  · filter_upwards [hgh, hgXh, hgYh] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩

end IGBlueprint.Lib.PrintedP8a
