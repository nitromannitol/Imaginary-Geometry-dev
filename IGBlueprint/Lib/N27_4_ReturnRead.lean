import IGBlueprint.Lib.N27_4_BoundaryValue
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N1_1Body

/-! The boundary value read from the past is a measurable selector (Node 27.4, card 89). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The map of a measurable family of compact sets, read at the grid approximation of a measurable
real point. -/
theorem measurable_hullMap_approx {Ω : Type} [MeasurableSpace Ω] {K : Ω → Set ℂ}
    (hKm : Restart.IsDyadicHitMeasurable K) (hKc : ∀ ω, IsCompact (K ω))
    (hKp : ∀ ω, IsPreconnected (K ω ∪ Restart.lowerHalf)) {z : Ω → ℝ} (hz : Measurable z) (n : ℕ) :
    Measurable fun ω => hullMap (K ω) (approxPt (z ω) n) := by
  have hS : (Set.range (gridPt n)).Countable := countable_range_gridPt n
  haveI := hS.to_subtype
  let g : Ω → Set.range (gridPt n) := fun ω => ⟨gridPt n (z ω : ℂ), mem_range_self _⟩
  have hg : Measurable g :=
    ((measurable_gridPt n).comp (Complex.measurable_ofReal.comp hz)).subtype_mk
  let H₁ : Set.range (gridPt n) × Ω → ℂ := fun p =>
    hullMap (K p.2) ((p.1.1.re : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
  have hH₁ : Measurable H₁ := measurable_from_prod_countable_right fun w =>
    measurable_hullMap hKm hKc hKp
      ((w.1.re : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
  have h3 : Measurable fun ω => H₁ (g ω, ω) := hH₁.comp (hg.prodMk measurable_id)
  have h4 : (fun ω => hullMap (K ω) (approxPt (z ω) n)) = fun ω => H₁ (g ω, ω) := by
    funext ω
    change _ = hullMap (K ω) (((gridPt n (z ω : ℂ)).re : ℂ) +
      ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
    unfold approxPt
    rfl
  rw [h4]
  exact h3

theorem measurable_returnRead {Ω : Type} [MeasurableSpace Ω] {Q : Ω → Stage}
    (hQ : Measurable Q) (sq : ℝ≥0) {z : Ω → ℝ} (hz : Measurable z) :
    ∃ sel : Ω → ℝ, Measurable sel ∧ ∀ ω, Continuous (Q ω).η → (Q ω).η 0 = 0 →
      sel ω = boundaryRead ((Q ω).track sq) ((Q ω).W sq) (z ω) := by
  classical
  set G : Set Ω := {ω | Continuous (Q ω).η ∧ (Q ω).η 0 = 0} with hG
  have hGm : MeasurableSet G := by
    have h1 : MeasurableSet {ω | Continuous (Q ω).η} := by
      have h2 : MeasurableSet ((fun ω => decide (Continuous (Q ω).η)) ⁻¹' {true}) :=
        (N2_8Transfer.measurable_etaFlag.comp hQ) (measurableSet_singleton true)
      have h3 : (fun ω => decide (Continuous (Q ω).η)) ⁻¹' {true} =
          {ω | Continuous (Q ω).η} := by
        ext ω
        simp
      rwa [h3] at h2
    have h4 : MeasurableSet {ω | (Q ω).η 0 = 0} :=
      ((PathMeasurable.measurable_eta_at 0).comp hQ) (measurableSet_singleton (0 : ℂ))
    exact h1.inter h4
  set η : Ω → ℝ≥0 → ℂ := fun ω t => if ω ∈ G then (Q ω).η t else 0 with hη
  have hηm : ∀ t, Measurable fun ω => η ω t := fun t =>
    Measurable.ite hGm ((PathMeasurable.measurable_eta_at t).comp hQ) measurable_const
  have hηG : ∀ ω ∈ G, η ω = (Q ω).η := fun ω hω => funext fun t => if_pos hω
  have hηc : ∀ ω, Continuous (η ω) := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [hηG ω hω]
      exact hω.1
    · have : η ω = fun _ => (0 : ℂ) := funext fun t => if_neg hω
      rw [this]
      exact continuous_const
  have hη0 : ∀ ω, η ω 0 = 0 := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [hηG ω hω]
      exact hω.2
    · exact if_neg hω
  set K : Ω → Set ℂ := fun ω => η ω '' Icc 0 sq with hK
  have hKc : ∀ ω, IsCompact (K ω) := fun ω => isCompact_Icc.image (hηc ω)
  have hKp : ∀ ω, IsPreconnected (K ω ∪ Restart.lowerHalf) := by
    intro ω
    have h1 : IsPreconnected (K ω) := isPreconnected_Icc.image _ (hηc ω).continuousOn
    have h2 : IsPreconnected Restart.lowerHalf :=
      (convex_halfSpace_le Complex.imLm.isLinear (0 : ℝ)).isPreconnected
    exact h1.union 0 ⟨0, ⟨le_rfl, zero_le⟩, hη0 ω⟩ Restart.zero_mem_lowerHalf h2
  have hKm : Restart.IsDyadicHitMeasurable K := by
    intro n k
    have h1 := measurableSet_path_hits (η := η) (T := fun _ => sq) hηc hηm measurable_const
      (Restart.isCompact_dyadicSquare n k)
    simpa only [hK, inter_comm] using h1
  have hstep : ∀ n : ℕ, Measurable fun ω =>
      (hullMap (K ω) (approxPt (z ω) n)).re - (Q ω).W sq := by
    intro n
    exact (Complex.measurable_re.comp (measurable_hullMap_approx hKm hKc hKp hz n)).sub
      ((N1_1.measurable_stage_W sq).comp hQ)
  refine ⟨fun ω => boundaryRead (K ω) ((Q ω).W sq) (z ω), ?_, fun ω hc h0 => ?_⟩
  · exact (StronglyMeasurable.limUnder (l := atTop)
      (f := fun n ω => (hullMap (K ω) (approxPt (z ω) n)).re - (Q ω).W sq)
      fun n => (hstep n).stronglyMeasurable).measurable
  · have hω : ω ∈ G := ⟨hc, h0⟩
    have : K ω = (Q ω).track sq := by
      change η ω '' Icc 0 sq = (Q ω).η '' Icc 0 sq
      rw [hηG ω hω]
    change boundaryRead (K ω) ((Q ω).W sq) (z ω) = _
    rw [this]

end IGBlueprint.Lib.N27_4
