import IGBlueprint.Lib.N17_1FinGlue
import IGBlueprint.Lib.N17_1FinMix

/-!
# Node 17.1: independence on both sides of the cut

`glue_pieces`: when the past and the future are independent, the pieces of the glued path in the gaps of the past
and in the images of the gaps of the future are independent with the critical law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin

variable {K : ℝ}

/-- Independence of the pieces of a finite family. -/
theorem pieces_prod {μ : Measure Curve} {D₀ : Set Chamber}
    (h : ∀ n : ℕ, ∀ f : Fin n → Chamber, Function.Injective f → (∀ i, f i ∈ D₀) →
      iIndepFun (fun i => (f i).piece) μ) {ι : Type} (T : Finset ι) (g : ι → Chamber) (hg : InjOn g T)
    (hm : ∀ i ∈ T, g i ∈ D₀) (s : ι → Set Curve) (hs : ∀ i ∈ T, MeasurableSet (s i)) :
    μ (⋂ i ∈ T, (g i).piece ⁻¹' s i) = ∏ i ∈ T, μ ((g i).piece ⁻¹' s i) := by
  let e := T.equivFin.symm
  have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (h T.card (fun j => g (e j))
    (fun i j hij => e.injective (Subtype.ext (hg (e i).2 (e j).2 hij))) fun j => hm _ (e j).2))
    Finset.univ (sets := fun j => s (e j)) fun j _ => hs _ (e j).2
  have e1 : (⋂ i ∈ T, (g i).piece ⁻¹' s i) = ⋂ j ∈ (Finset.univ : Finset (Fin T.card)),
      (g (e j)).piece ⁻¹' s (e j) := by
    ext c
    simp only [mem_iInter]
    exact ⟨fun h j _ => h _ (e j).2, fun h i hi => by
      have := h (e.symm ⟨i, hi⟩) (Finset.mem_univ _)
      rwa [e.apply_symm_apply] at this⟩
  rw [e1, h1, ← Finset.prod_coe_sort T fun i => μ ((g i).piece ⁻¹' s i)]
  exact Equiv.prod_comp e fun i : T => μ ((g i).piece ⁻¹' s i)

/-- The glued path. -/
def glued (A : Curve) (z : Curve × Curve) : Curve := z.1.join (glue (A, z.2))

theorem measurable_glued (A : Curve) : Measurable (glued A) :=
  CurveMeas.measurable_join.comp (measurable_fst.prodMk
    (measurable_glue.comp (measurable_const.prodMk measurable_snd)))

theorem gap_half {C : Chamber} {L R : Curve} (h : C.gap L R) : C.U ⊆ half := by
  obtain ⟨-, ⟨V, ⟨z, -, -, -, hV⟩, hU⟩, -⟩ := h
  rw [hU, hV]
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, (connectedComponentIn_subset _ _ hw).1, rfl⟩

/-- **Independence on both sides of the cut.** -/
theorem glue_pieces (hK : 0 < K) {A B : Curve} {μ ν : Measure Curve} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : independentPieces μ {C | C.gap (escaping A) (alongRay .right)} fun C => inChart C.chart (critical K))
    (hν : independentPieces ν {C | C.gap (wallB B) (alongRay .right)} fun C => inChart C.chart (critical K))
    (h : ∀ᵐ z ∂μ.prod ν, Fit A B z.1 z.2) :
    independentPieces ((μ.prod ν).map (glued A)) (pastGaps (A, inread (A, B)) ∪ actualFuture (A, inread (A, B)))
      fun C => inChart C.chart (critical K) := by
  classical
  obtain ⟨z₀, hz₀⟩ := h.exists
  set a : Arms := (A, inread (A, B)) with ha
  have hl : landed a.1 := hz₀.past.1
  have hfut : actualFuture a = (fun D : Chamber => D.image (undo a)) '' {D | D.gap (wallB B) (alongRay .right)} := by
    unfold actualFuture
    rw [unroll_eq hl]
    congr 1
    show {C : Chamber | C.gap (pathL a) (alongRay .right)} = _
    rw [pathL_eq hz₀.shape]
  have hgl : Measurable fun c : Curve => glue (A, c) := measurable_glue.comp measurable_prodMk_left
  have hJ := measurable_glued A
  -- the two kinds of pieces
  have k1 : ∀ C ∈ pastGaps a, C.piece ∘ glued A =ᵐ[μ.prod ν] C.piece ∘ Prod.fst := fun C hC =>
    h.mono fun z hz => piece_past hz hC
  have k2 : ∀ D : Chamber, D.gap (wallB B) (alongRay .right) →
      (D.image (undo a)).piece ∘ glued A =ᵐ[μ.prod ν] (fun c => glue (A, D.piece c)) ∘ Prod.snd := fun D hD =>
    h.mono fun z hz => piece_future hz hD _
  rw [hfut]
  refine ⟨?_, ?_⟩
  · rintro C (hC | ⟨D, hD, rfl⟩)
    · refine ⟨(measurable_piece C).aemeasurable, ?_⟩
      rw [Measure.map_map (measurable_piece C) hJ, Measure.map_congr (k1 C hC),
        ← Measure.map_map (measurable_piece C) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      exact (hμ.1 C hC).2
    · refine ⟨(measurable_piece _).aemeasurable, ?_⟩
      have hgD : Measurable fun c => glue (A, D.piece c) := hgl.comp (measurable_piece D)
      show Measure.map (D.image (undo a)).piece _ = _
      rw [Measure.map_map (measurable_piece _) hJ, Measure.map_congr (k2 D hD),
        ← Measure.map_map hgD measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul]
      refine Eq.trans ?_ (chart_future hK hl hD.1 (gap_half hD) (inread (A, B)))
      have e : ν.map D.piece = inChart D.chart (critical K) := (hν.1 D hD).2
      rw [← e]
      exact (Measure.map_map hgl (measurable_piece D)).symm
  · intro n g hg hmem
    have hch : ∀ i, ∃ D : Chamber, g i ∉ pastGaps a → D.gap (wallB B) (alongRay .right) ∧ D.image (undo a) = g i := by
      intro i
      rcases hmem i with h1 | ⟨D, hD, he⟩
      · exact ⟨default, fun h2 => absurd h1 h2⟩
      · exact ⟨D, fun _ => ⟨hD, he⟩⟩
    choose D hD using hch
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T s hs
    have hm : ∀ i ∈ T, MeasurableSet ((g i).piece ⁻¹' s i) := fun i hi => measurable_piece _ (hs i hi)
    set T₁ := T.filter fun i => g i ∈ pastGaps a with hT₁
    set T₂ := T.filter fun i => ¬ g i ∈ pastGaps a with hT₂
    have r1 : ∀ i ∈ T₁, (μ.prod ν).map (glued A) ((g i).piece ⁻¹' s i) = μ ((g i).piece ⁻¹' s i) := by
      intro i hi
      obtain ⟨hi, hp⟩ := Finset.mem_filter.1 hi
      rw [Measure.map_apply hJ (hm i hi)]
      have e : glued A ⁻¹' ((g i).piece ⁻¹' s i) =ᵐ[μ.prod ν] (((g i).piece ⁻¹' s i) ×ˢ (univ : Set Curve)) := by
        filter_upwards [k1 _ hp] with z hz
        refine propext ⟨fun hx => ⟨?_, mem_univ _⟩, fun hx => ?_⟩
        · change (g i).piece (glued A z) ∈ s i at hx
          show (g i).piece z.1 ∈ s i
          exact (show (g i).piece (glued A z) = (g i).piece z.1 from hz) ▸ hx
        · show (g i).piece (glued A z) ∈ s i
          rw [show (g i).piece (glued A z) = (g i).piece z.1 from hz]; exact hx.1
      rw [measure_congr e, Measure.prod_prod, measure_univ, mul_one]
    have r2 : ∀ i ∈ T₂, (μ.prod ν).map (glued A) ((g i).piece ⁻¹' s i) =
        ν ((D i).piece ⁻¹' ((fun c => glue (A, c)) ⁻¹' s i)) := by
      intro i hi
      obtain ⟨hi, hp⟩ := Finset.mem_filter.1 hi
      obtain ⟨d1, d2⟩ := hD i hp
      rw [Measure.map_apply hJ (hm i hi)]
      have e : glued A ⁻¹' ((g i).piece ⁻¹' s i) =ᵐ[μ.prod ν]
          ((univ : Set Curve) ×ˢ ((D i).piece ⁻¹' ((fun c => glue (A, c)) ⁻¹' s i))) := by
        filter_upwards [k2 _ d1] with z hz
        have hz' : (g i).piece (glued A z) = glue (A, (D i).piece z.2) := by rw [← d2]; exact hz
        refine propext ⟨fun hx => ⟨mem_univ _, ?_⟩, fun hx => ?_⟩
        · change (g i).piece (glued A z) ∈ s i at hx
          show glue (A, (D i).piece z.2) ∈ s i
          exact hz' ▸ hx
        · show (g i).piece (glued A z) ∈ s i
          rw [hz']; exact hx.2
      rw [measure_congr e, Measure.prod_prod, measure_univ, one_mul]
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun i => g i ∈ pastGaps a), Finset.prod_congr rfl r1,
      Finset.prod_congr rfl r2, ← pieces_prod hμ.2 T₁ g hg.injOn (fun i hi => (Finset.mem_filter.1 hi).2) s
        (fun i hi => hs i (Finset.mem_filter.1 hi).1),
      ← pieces_prod hν.2 T₂ D (fun i hi j hj he => hg (by
          rw [← (hD i (Finset.mem_filter.1 hi).2).2, ← (hD j (Finset.mem_filter.1 hj).2).2, he]))
        (fun i hi => (hD i (Finset.mem_filter.1 hi).2).1) _ (fun i hi => hgl (hs i (Finset.mem_filter.1 hi).1)),
      ← Measure.prod_prod, Measure.map_apply hJ (Finset.measurableSet_biInter T hm)]
    refine measure_congr ?_
    have h1 : ∀ᵐ z ∂μ.prod ν, ∀ i ∈ T₁, (g i).piece (glued A z) = (g i).piece z.1 :=
      (Finset.eventually_all T₁).2 fun i hi => k1 _ (Finset.mem_filter.1 hi).2
    have h2 : ∀ᵐ z ∂μ.prod ν, ∀ i ∈ T₂, (g i).piece (glued A z) = glue (A, (D i).piece z.2) :=
      (Finset.eventually_all T₂).2 fun i hi => by
        obtain ⟨d1, d2⟩ := hD i (Finset.mem_filter.1 hi).2
        filter_upwards [k2 _ d1] with z hz
        rw [← d2]; exact hz
    filter_upwards [h1, h2] with z h1 h2
    refine propext ⟨fun hx => ⟨?_, ?_⟩, fun hx => ?_⟩
    · refine mem_iInter₂.2 fun i hi => ?_
      have h3 : (g i).piece (glued A z) ∈ s i := mem_iInter₂.1 hx i (Finset.mem_filter.1 hi).1
      rw [h1 i hi] at h3; exact h3
    · refine mem_iInter₂.2 fun i hi => ?_
      have h3 : (g i).piece (glued A z) ∈ s i := mem_iInter₂.1 hx i (Finset.mem_filter.1 hi).1
      rw [h2 i hi] at h3; exact h3
    · refine mem_iInter₂.2 fun i hi => ?_
      show (g i).piece (glued A z) ∈ s i
      by_cases hp : g i ∈ pastGaps a
      · have hi' : i ∈ T₁ := Finset.mem_filter.2 ⟨hi, hp⟩
        rw [h1 i hi']; exact mem_iInter₂.1 hx.1 i hi'
      · have hi' : i ∈ T₂ := Finset.mem_filter.2 ⟨hi, hp⟩
        rw [h2 i hi']; exact mem_iInter₂.1 hx.2 i hi'

end IGBlueprint.Lib.N17_1Fin
