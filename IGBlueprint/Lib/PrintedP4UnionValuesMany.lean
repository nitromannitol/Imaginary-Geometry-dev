import IGBlueprint.Lib.PrintedP4UnionMany
import IGBlueprint.Lib.PrintedP4BankedIn
import IGBlueprint.Lib.PrintedP4Charts
import IGBlueprint.Lib.PrintedP4Transfer
import IGBlueprint.Lib.PrintedP4RayInside
import IGBlueprint.Lib.PrintedP4Heights3

/-!
# The mean of the field given several stopped flow lines: its values on every side chart

`p` boundary flow lines and `q` interior flow lines, stopped one after another, as in
`union_law_many`. The mean `M` is any field which is harmonic off all the traces and is the mean of `h`, with zero
boundary noise off the traces, given a sigma-algebra `G` which contains the pieces. No stopping property of the
times is asked here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

variable {p q N : ℕ}

/-- **Values of the mean, several lines.** For every stop, at every point of the piece it has drawn, the mean has the
flow line values of that line on each side where a half disk fits into the complement of all the traces. The point
may lie on other traces too, and it may lie on the real line. On the real line off all the traces the mean has the
boundary data of `h`. -/
theorem union_values_many {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hGm : G ≤ mΩ)
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (X : Fin p → Ω → Curve) (hXm : ∀ i, AEMeasurable (X i) P)
    (hX : ∀ i, ∀ᵐ ω ∂P, X i ω = completedTrace (η i ω) (ζ i ω))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hrec : AEMeasurable (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) P)
    (hG : readSigma P (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) ≤ G)
    (M : Ω → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (manyRest η z γ k θ ξ σ ρ ω))
    (hmean : GreenGiven P G h M (manyRest η z γ k θ ξ σ ρ)) :
    ∀ᵐ ω ∂P,
      let V := manyRest η z γ k θ ξ σ ρ ω
      (∀ j i, ξ j = .inr i →
        let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
        ∀ r ∈ A.I, r < ρ j ω → BankedIn k (M ω) A V r) ∧
      (∀ j i, ξ j = .inl i →
        let B := boundaryPassage k (φ i) (X i ω)
        ∀ r ∈ B.I, B.pos r ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} → BankedIn k (M ω) B V r) ∧
      (∀ y : ℝ, (∀ j, (y : ℂ) ∉ stopTrace η z γ k θ ξ σ ρ j ω) → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[V] (y : ℂ)) (𝓝 (b.value y))) := by
  -- measurable versions of the field, of the mean and of the record
  set h' : Ω → HField := hlaw.1.mk h with hh'
  set M' : Ω → HField := hmean.1.mk M with hM'
  set R : Ω → StopVals N := hrec.mk (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) with hR
  have hh'm : Measurable h' := hlaw.1.measurable_mk
  have hM'm : Measurable M' := hmean.1.measurable_mk
  have hRm : Measurable R := hrec.measurable_mk
  have hhh : h =ᵐ[P] h' := hlaw.1.ae_eq_mk
  have hMM : M =ᵐ[P] M' := hmean.1.ae_eq_mk
  have hRae : (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) =ᵐ[P] R := hrec.ae_eq_mk
  have hmean' : GreenGiven P G h' M' (manyRest η z γ k θ ξ σ ρ) := by
    refine ⟨hM'm.aemeasurable, fun B hB => ?_, fun ψ => ?_⟩
    · obtain ⟨C, hC, hCB⟩ := hmean.2.1 B hB
      refine ⟨C, hC, ?_⟩
      filter_upwards [hCB, hMM] with ω h1 h2
      rw [← h1]
      show M' ω ∈ B ↔ M ω ∈ B
      rw [h2]
    · have e : (fun ω => cis (h' ω ψ)) =ᵐ[P] fun ω => cis (h ω ψ) := by
        filter_upwards [hhh] with ω h1
        rw [h1]
      refine (condExp_congr_ae e).trans ((hmean.2.2 ψ).trans ?_)
      filter_upwards [hMM] with ω h1
      rw [h1]
  have hRG : MeasurableSpace.comap R inferInstance ≤ G := by
    refine le_trans ?_ hG
    rintro _ ⟨B, hB, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨hRm hB,
      (fun ω j => stopRec η ζ z γ k θ ξ σ ρ j ω) ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
    filter_upwards [hRae] with ω h1
    show R ω ∈ B ↔ (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω) ∈ B
    rw [h1]
  -- the record read from the pieces
  have hrs := ae_recSet P hk hb hη hγ hσζ (z := z) (θ := θ) (ρ := ρ)
  have hgood : ∀ᵐ ω ∂P, R ω ∈ recGood z ξ := by
    filter_upwards [hrs, hRae] with ω h1 h2
    exact h2 ▸ h1.1
  have hV : ∀ᵐ ω ∂P, manyRest η z γ k θ ξ σ ρ ω = recRest z ξ (R ω) := by
    filter_upwards [hrs, hRae] with ω h1 h2
    exact h2 ▸ h1.2.2.2.symm
  have hline : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → (R ω j).isLeft := by
    filter_upwards [hRae] with ω h1 j i hij
    rw [← h1]
    simp [stopRec, hij]
  obtain ⟨Gs, hGs, hzero⟩ := ae_noise_zero hGm hh'm hM'm hmean' z ξ hRm hRG hV hgood hline
  -- the closed sets
  have htr : ∀ ω j, IsClosed (stopTrace η z γ k θ ξ σ ρ j ω) := fun ω j => by
    unfold stopTrace
    rcases ξ j with i | i <;> exact isClosed_closure
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hVo : ∀ ω, IsOpen (manyRest η z γ k θ ξ σ ρ ω) ∧ manyRest η z γ k θ ξ σ ρ ω ⊆ IGBlueprint.H := fun ω =>
    ⟨hHo.sdiff (isClosed_iUnion_of_finite (htr ω)), sdiff_subset⟩
  have hray : ∀ᵐ ω ∂P, ∀ i, ∀ r ∈ (Passage.ray hWin (z i) (γ i ω) k (θ i)).I,
      (Passage.ray hWin (z i) (γ i ω) k (θ i)).pos r ∈ IGBlueprint.H :=
    ae_all_iff.2 fun i => ray_sample_inside hk b hb (hγ i)
  have hlines : ∀ᵐ ω ∂P, ∀ i, ∀ s : ℝ≥0∞, s ≤ ζ i ω → ∀ r ∈ Ioo (0 : ℝ) 1,
      (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos r ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < s} →
      Banked k (h ω) (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))) r ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u - r| < δ →
        (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} :=
    ae_all_iff.2 fun i => ae_line_clause hk hb hlaw (hη i)
  have hσ' : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → σ j ω ≤ ζ i ω := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    by_cases hij : ξ j = .inl i
    · filter_upwards [hσζ j i hij] with ω h1 _ using h1
    · exact Eventually.of_forall fun _ h => absurd h hij
  have hXall : ∀ᵐ ω ∂P, ∀ i, X i ω = completedTrace (η i ω) (ζ i ω) := ae_all_iff.2 hX
  have hfree := ae_real_free hGm hb hlaw hVo hharm hmean
  filter_upwards [hzero, hrs, hRae, hhh, hMM, hray, ae_ray_banked hk hb hlaw z θ γ hγ, hlines, hσ', hXall,
    hfree] with ω h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  intro V
  have hrg : R ω ∈ recGood z ξ := h2 ▸ h1.1
  have hcut : ∀ j, recCut z ξ j (R ω) = recSet z ξ j (fun j => stopRec η ζ z γ k θ ξ σ ρ j ω) := fun j => by
    unfold recCut
    rw [ite_eq_left hrg, ← h2]
  have hzero' : ∀ j, ∀ cc : IGBlueprint.Lib.N30_2Fin.ChartIdx, cc.ok (chartSide ξ j) (recCut z ξ j (R ω)) (Gs j (R ω)) →
      InteractingSLE.ratDiscCenter cc.centre ∈ IGBlueprint.H →
      boundaryValue (pullAdd (hCap cc.radius) (IGBlueprint.Lib.N30_2Fin.cutChart (Gs j (R ω)) cc) (fun _ => 0) (h ω - M ω) : Fld (hCap cc.radius))
        (Ioo (-((cc.radius : ℝ) / 4)) ((cc.radius : ℝ) / 4)) 0 := fun j cc hcc hcH => by
    rw [h3, h4]
    exact h0 j cc hcc fun _ => hcH
  have hsub : ∀ j, V ⊆ IGBlueprint.H \ stopTrace η z γ k θ ξ σ ρ j ω := fun j w hw =>
    ⟨hw.1, fun h => hw.2 (mem_iUnion_of_mem j h)⟩
  refine ⟨fun j i hij => ?_, fun j i hij => ?_, fun y hy hyb => ?_⟩
  · intro A r hr hrρ
    have hK : recCut z ξ j (R ω) = stopTrace η z γ k θ ξ σ ρ j ω := (hcut j).trans (h1.2.2.1 j i hij)
    have hO : chartSide ξ j = IGBlueprint.H := by
      unfold chartSide
      rw [ite_eq_right]
      rintro ⟨i', hi'⟩
      rw [hij] at hi'
      cases hi'
    have hst : stopTrace η z γ k θ ξ σ ρ j ω = closure (A.pos '' (A.I ∩ Iic (ρ j ω))) := by
      unfold stopTrace
      rw [hij]
      rfl
    have hz := hzero' j
    rw [hK, hO] at hz
    have hG' := hGs j (R ω)
    rw [hK] at hG'
    refine bankedIn_mean hHo (htr ω j) hG' hz (hsub j) (h5 i r hr) ?_
      fun σ' r' Φ L α ρ' hsc hm => h6 i r hr σ' r' Φ L α ρ' hsc (hm.mono_right fun w hw => (hw.1 : w ∈ IGBlueprint.H))
    intro σ' r' Φ L α ρ' hsc
    have h00 : (0 : ℝ) ∈ Ioo (-r') r' := ⟨neg_lt_zero.2 hsc.pos, hsc.pos⟩
    have hc : ContinuousAt ρ' 0 := hsc.time.continuousAt (Ioo_mem_nhds h00.1 h00.2)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r') r' ∧ ρ' t < ρ j ω :=
      (Filter.eventually_mem_set.2 (Ioo_mem_nhds h00.1 h00.2)).and
        (hc.eventually (Iio_mem_nhds (by rw [hsc.at_]; exact hrρ)))
    obtain ⟨δ, hδ, hsubδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨ht1, ht2⟩ := hsubδ (y := t) (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ⟨ht.1, ht.2⟩)
    rw [hst, (hsc.mem t ht1).2]
    exact subset_closure ⟨ρ' t, ⟨(hsc.mem t ht1).1, ht2.le⟩, rfl⟩
  · intro B r hr hp
    have hB : B = boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω)) := by
      show boundaryPassage k (φ i) (X i ω) = _
      rw [h9 i]
    clear_value B
    subst hB
    have hcl := h7 i (σ j ω) (h8 j i hij) r hr hp
    have hK : recCut z ξ j (R ω) = stopTrace η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ) :=
      (hcut j).trans (h1.2.1 j i hij)
    have hO : chartSide ξ j = univ := by
      unfold chartSide
      rw [ite_eq_left ⟨i, hij⟩]
    have hst : stopTrace η z γ k θ ξ σ ρ j ω = closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}) := by
      unfold stopTrace
      rw [hij]
      rfl
    have hz := hzero' j
    rw [hK, hO] at hz
    have hG' := hGs j (R ω)
    rw [hK] at hG'
    have hclosed : IsClosed (stopTrace η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ)) :=
      (htr ω j).union Complex.isometry_ofReal.isClosedEmbedding.isClosed_range
    have hVK : V ⊆ IGBlueprint.H \ (stopTrace η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ)) := by
      intro w hw
      refine ⟨hw.1, fun h => ?_⟩
      rcases h with h | ⟨u, rfl⟩
      · exact (hsub j hw).2 h
      · have : (0 : ℝ) < (u : ℂ).im := hw.1
        simp at this
    refine bankedIn_mean isOpen_univ hclosed hG' hz hVK (mem_univ _) ?_
      fun σ' r' Φ L α ρ' hsc hm => hcl.1 σ' r' Φ L α ρ' hsc (hm.mono_right fun w hw => (hw.1 : w ∈ IGBlueprint.H))
    intro σ' r' Φ L α ρ' hsc
    obtain ⟨δ₀, hδ₀, hnear⟩ := hcl.2
    have h00 : (0 : ℝ) ∈ Ioo (-r') r' := ⟨neg_lt_zero.2 hsc.pos, hsc.pos⟩
    have hc : ContinuousAt ρ' 0 := hsc.time.continuousAt (Ioo_mem_nhds h00.1 h00.2)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r') r' ∧ |ρ' t - r| < δ₀ := by
      refine (Filter.eventually_mem_set.2 (Ioo_mem_nhds h00.1 h00.2)).and ?_
      have := Metric.tendsto_nhds.1 hc.tendsto δ₀ hδ₀
      simpa [Real.dist_eq, hsc.at_] using this
    obtain ⟨δ, hδ, hsubδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨ht1, ht2⟩ := hsubδ (y := t) (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ⟨ht.1, ht.2⟩)
    rw [hst, (hsc.mem t ht1).2]
    exact Or.inl (subset_closure (hnear _ ht2))
  · have hcl : IsClosed (⋃ j, stopTrace η z γ k θ ξ σ ρ j ω) := isClosed_iUnion_of_finite (htr ω)
    have hy' : (y : ℂ) ∈ (⋃ j, stopTrace η z γ k θ ξ σ ρ j ω)ᶜ := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hy j hj
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hy'
    exact h10 y hyb ⟨d, hd, fun w hw => ⟨hw.1, hball hw.2⟩⟩

end IGBlueprint.PrintedIV
