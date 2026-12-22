import IGBlueprint.Lib.N27_3K6Bdry

/-!
# K6, part B.3: the conditional law of the restarted second line

`exists_kernel`: at deterministic stops `(a, r)` of two flow lines the continuation of the second line, read in the
retained chart, is conditionally the flow line of the chart field from `0`, for all angles. The proof is the one of
`Sec7.lemma76KernelLtStatement_of_condDetR` of the IG I library, with `detFree` and `chartBoundaryFree`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine)

namespace IGBlueprint.Lib.N27_3K6

open InteractingSLE InteractingSLE.Restart
open LQGMetric (DistOn TestOn)
open Supp7 Sec7 Sec7.Lemma76F Sec7.Lemma76G

/-- The chart data of the continuation of the second path after the stops `(a, r)`. -/
structure Cont (κ θ₁ : ℝ) (α : ℝ≥0 → ℂ) (ζ₁ : ℝ≥0∞) (x₁ : ℝ) (a : ℝ≥0) (β : ℝ≥0 → ℂ) (ζ₂ : ℝ≥0∞) (x₂ : ℝ) (r : ℝ≥0)
    (c : BoundaryWord) (Γ : ℝ≥0 → ℂ) (U : ℝ≥0∞) (φ ψ : ℂ → ℂ) (lift : ℂ → ℝ) (ζ' : ℝ≥0∞) : Prop where
  set : IsSetting α ζ₁ x₁ a β ζ₂ x₂ r φ ψ lift
  left : LeftHeights κ θ₁ α a ψ c
  cont : IsRetCont β ζ' x₂ r (α '' Icc 0 a) φ ψ
  clock : IsRetainedClock β ζ' r (α '' Icc 0 a ∪ β '' Icc 0 r) ψ Γ U
  upTo : ∀ e : ℝ≥0, r < e → (e : ℝ≥0∞) ≤ ζ₂ →
    (∀ t ∈ Ioo r e, β t ∈ QuantumZipper.H \ fillH (α '' Icc 0 a ∪ β '' Icc 0 r)) → (e : ℝ≥0∞) ≤ ζ'

variable {κ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {x₁ x₂ θ₁ θ₂ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens} {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}

/-- **The restart kernel of the second line at deterministic stops, for all angles.** -/
theorem exists_kernel (hF : CanonicalFlowCodeStatement) (h75 : Theorem15.Lemma75Statement.{0})
    (hMatch : Wire.RetStoppedTypeDeterminationStatement) (hκ : 0 < κ) (hκ4 : κ < 4)
    (hb : IsPiecewiseConstantBoundaryData b J) (hx : x₂ < x₁) (hh : IsGFFWithBoundaryData P h b J)
    (hη₁ : IsFlowLine κ b J x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine κ b J x₂ θ₂ P h η₂ ζ₂) (a r : ℝ≥0) :
    ∃ (S : Type) (_ : MeasurableSpace S) (H : S → DistOn upperHalfPlaneOpens) (Γ : S → ℝ≥0 → ℂ)
      (U : S → ℝ≥0∞) (M : Set Ω) (β : Ω → BoundaryWord) (X : Ω → S) (K : Kernel BoundaryWord S),
      Measurable U ∧ (∀ s : ℝ≥0, Measurable fun x => Γ x s) ∧
      (∀ x, ContinuousOn (Γ x) {s | (s : ℝ≥0∞) ≤ U x}) ∧
      MeasurableSet M ∧ Measurable β ∧ Measurable X ∧ IsMarkovKernel K ∧
      (P.restrict M).map (fun ω => (β ω, X ω)) = (P.restrict M).map β ⊗ₘ K ∧
      (∀ᵐ c ∂(P.restrict M).map β,
        IsGFFWithBoundaryData (K c) H c.fn c.jumps ∧ IsFlowLine κ c.fn c.jumps 0 θ₂ (K c) H Γ U) ∧
      ∀ᵐ ω ∂P, Lemma76Exit.IsDisjointPair (η₁ ω) (ζ₁ ω) a (η₂ ω) (ζ₂ ω) r → ω ∈ M ∧
        ∃ φ ψ lift ζ', Cont κ θ₁ (η₁ ω) (ζ₁ ω) x₁ a (η₂ ω) (ζ₂ ω) x₂ r (β ω) (Γ (X ω)) (U (X ω)) φ ψ lift ζ' := by
  obtain ⟨d, hd, hdu, hdr, hag⟩ := exists_retData_of_isFlowLine hκ hκ4 hη₁ hη₂ a r
  subst hdu hdr
  obtain ⟨F₂, hF₂⟩ := hF κ θ₂ hκ hκ4
  obtain ⟨u₀, hu₀, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  obtain ⟨β, hβR, hbd, hset⟩ :=
    chartBoundaryFree h75 κ hκ hκ4 b J hb x₁ x₂ θ₁ θ₂ hx P h hh η₁ η₂ ζ₁ ζ₂ hη₁ hη₂ d hd hag u₀ hu₀
  have hsort₀ : ∀ᵐ ω ∂P, Lemma76Exit.IsDisjointPair (η₁ ω) (ζ₁ ω) d.u (η₂ ω) (ζ₂ ω) d.r → (β ω).IsSorted := by
    filter_upwards [hset] with ω hω hp using (hω hp).1
  have hmean := isRetMeanIdent_of_chartBoundaryLimit h75 hκ hκ4 hb hh hη₁ hη₂ hd hag hu₀ hsort₀ hbd
  obtain ⟨𝒢, M, hR𝒢, hM, hMiff, hR1⟩ := exists_r1_of_meanIdent h75 hκ hκ4 hb hh hη₁ hη₂ hd hag hu₀ hmean
  have hpath := detFree hMatch h75 κ hκ hκ4 b J hb x₁ x₂ θ₁ θ₂ hx P h hh η₁ η₂ ζ₁ ζ₂ hη₁ hη₂ d hd hag F₂ hF₂
    u₀ hu₀ β hβR hmean hsort₀
  have hβ : Measurable[𝒢.1] β := hβR.mono hR𝒢 le_rfl
  have hsort : ∀ᵐ ω ∂P, ω ∈ M → (β ω).IsSorted := by
    filter_upwards [hMiff, hsort₀] with ω hiff hs hωM using hs (hiff.1 hωM)
  have hβm : Measurable β := hβ.mono 𝒢.2 le_rfl
  have hMm : MeasurableSet M := 𝒢.2 _ hM
  set Hc := hd.chartField κ h with hHc
  have hHcm : Measurable Hc := hd.measurable_chartField κ hh.1
  have hFm : Measurable fun ω => F₂ ((β ω, (0 : ℝ)), Hc ω) :=
    hF₂.1.comp ((hβm.prodMk measurable_const).prodMk hHcm)
  set X : Ω → RestartSpace := fun ω => (Hc ω, F₂ ((β ω, 0), Hc ω), F₂ ((β ω, 0), Hc ω)) with hXdef
  have hXm : Measurable X := hHcm.prodMk (hFm.prodMk hFm)
  obtain ⟨K, hK, hlaw⟩ := exists_isMarkovKernel_map_eq_compProd P M hβm hXm
  have hco := isRestartCoordinates_restartSpace
  have hgff := ae_isGFFWithBoundaryData_of_condExp_word 𝒢.2 hM hβ measurable_id
    (by filter_upwards [hsort] with ω hω hωM; exact hω hωM) hXm (H := RestartSpace.field)
    measurable_fst hlaw hR1
  have hfl := ae_isFlowLine_of_codeMatch_canonical hMm hβm hXm hlaw measurable_id (x := fun _ => (0 : ℝ))
    measurable_const (H := RestartSpace.field) measurable_fst (Γ := RestartSpace.path₂) hco.2.2.2.2.1
    hco.2.2.1 hco.2.2.2.2.2.2 hF₂ hgff (Eventually.of_forall fun ω _ => ⟨rfl, fun t _ => rfl⟩)
  refine ⟨RestartSpace, inferInstance, RestartSpace.field, RestartSpace.path₂, RestartSpace.life₂, M, β, X, K,
    hco.2.2.1, hco.2.2.2.2.1, hco.2.2.2.2.2.2, hMm, hβm, hXm, hK, hlaw, ?_, ?_⟩
  · filter_upwards [hgff, hfl] with c hc1 hc2
    exact ⟨hc1.2, hc2⟩
  · filter_upwards [hpath, hset, hMiff, hag, ae_isPathGood_of_isFlowLine Theorem15.aux25Statement hκ hκ4 hη₁,
      ae_isPathGood_of_isFlowLine Theorem15.aux25Statement hκ hκ4 hη₂] with ω hω hsω hiff hagω hp₁ hp₂ hpair
    obtain ⟨hlife, hdet⟩ := hω hpair
    obtain ⟨-, hS, hL⟩ := hsω hpair
    obtain ⟨hG, a₁, a₂⟩ := hagω hpair.1 hpair.2.1
    have hωE := mem_E_of_isDisjointPair hd hG a₁ a₂ hpair
    obtain ⟨⟨x₀, hx₀⟩, hC⟩ := hd.isRetChart hωE
    have hφ : ∃ x₀ : ℝ, ∀ z, d.fwd ω z =
        ConformalImage.mapOut (fillH (prefixSet (d.η₁ ω) d.u (d.η₂ ω) d.r)) z - x₀ :=
      ⟨x₀, fun z => by
        show d.g ω z - d.shift ω = _
        rw [hx₀, RetData.g, RetData.K_of_mem hωE]⟩
    have e₁ : EqOn (d.η₁ ω) (η₁ ω) (Icc 0 d.u) := fun s hs => a₁ s hs.2
    have e₂ : EqOn (d.η₂ ω) (η₂ ω) (Icc 0 d.r) := fun t ht => a₂ t ht.2
    have hi₁ : d.η₁ ω '' Icc 0 d.u = η₁ ω '' Icc 0 d.u := e₁.image_eq
    have hdom : activeDomain (d.η₁ ω) d.u (d.η₂ ω) d.r = activeDomain (η₁ ω) d.u (η₂ ω) d.r :=
      activeDomain_congr_Icc e₁ e₂
    have htip : d.η₂ ω d.r = η₂ ω d.r := a₂ d.r le_rfl
    have hR₂ := isRetCont_snd (hd.good ω (RetData.E_subset_G hωE)) hC hφ hp₂ a₂ hpair.2.1
      (by rw [htip]; exact hpair.2.2.1)
      (by
        rw [htip, hi₁]
        exact fun h' => Set.disjoint_left.1 hpair.2.2.2.1 h' ⟨d.r, ⟨zero_le, le_rfl⟩, rfl⟩)
      (by rw [htip, hdom]; exact hpair.2.2.2.2.1)
    rw [hi₁] at hR₂
    set A := η₁ ω '' Icc 0 d.u ∪ η₂ ω '' Icc 0 d.r with hA
    have hKc : IsCompact A := (Sec7.IsPathGood.isCompact_image_Icc hp₁ hpair.1.le).union
      (Sec7.IsPathGood.isCompact_image_Icc hp₂ hpair.2.1.le)
    have hDeq : d.D ω = QuantumZipper.H \ fillH A := by
      rw [hd.D_of_mem hωE, hdom]
      exact Lemma76Exit.unboundedPart_eq hKc.isClosed
    -- the continuation with its lifetime shortened to the boundary stop
    have hR₂' := RetAux79.isRetCont_shorten hR₂
    have hclk := isRetainedClock_canon hR₂'.shift_zero rfl hDeq
    rw [RetAux79.canonRetPath_shorten, RetAux79.canonRetLife_shorten] at hclk
    have hclk' : IsRetainedClock (η₂ ω) (contStop (η₂ ω) (ζ₂ ω) d.r (A ∪ realLine)) d.r A (d.inv ω)
        (RestartSpace.path₂ (X ω)) (RestartSpace.life₂ (X ω)) :=
      hclk.mono hlife fun s hs => (hdet s hs).symm
    refine ⟨hiff.2 hpair, d.fwd ω, d.inv ω, d.lift ω, _, hS, hL, hR₂', hclk', fun e hre he hav => ?_⟩
    refine RetAux79.le_contStop_of_avoid hre.le he fun t h1 h2 => ?_
    have hD' := hav t ⟨h1, h2⟩
    rintro (hAt | hRt)
    · exact (HalfPlaneSep.H_diff_fillH_subset_H_diff hKc.isClosed hD').2 hAt
    · exact (ne_of_gt (show (0 : ℝ) < (η₂ ω t).im from hD'.1)) hRt

end IGBlueprint.Lib.N27_3K6
