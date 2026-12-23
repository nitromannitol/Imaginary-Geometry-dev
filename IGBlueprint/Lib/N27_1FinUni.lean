import IGBlueprint.Lib.N25_6FinCmp
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N27_1FinTps
import IGBlueprint.Lib.N21_2FinCE

/-!
# Node 27.1: uniqueness of conditional laws on almost standard spaces

`given_unique`, `fibre_record` (on almost every fibre the record is the given one), `past_absolute`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N21_2Fin

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

theorem given_congr {P : Measure Ω} {F F' : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    (hF : F =ᵐ[P] F') : Given P F' G K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm : P.map F = P.map F' := Measure.map_congr hF
  refine ⟨h1.congr hF, h2, hm ▸ h3, hm ▸ h4, fun A B hA hB => ?_⟩
  have e1 : P {ω | F' ω ∈ A ∧ G ω ∈ B} = P {ω | F ω ∈ A ∧ G ω ∈ B} := measure_congr (by
    filter_upwards [hF] with x hx
    show (F' x ∈ A ∧ _) = (F x ∈ A ∧ _)
    rw [hx])
  have e2 : F ⁻¹' A =ᵐ[P] F' ⁻¹' A := by
    filter_upwards [hF] with x hx
    show (F x ∈ A) = (F' x ∈ A)
    rw [hx]
  rw [e1, h5 A B hA hB, setLIntegral_congr e2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hF] with x hx
  rw [hx]

/-- Pulling a disintegration back along a map. -/
theorem given_pull {Ω' : Type} [MeasurableSpace Ω'] {P : Measure Ω'} {R : Ω' → Ω} (hR : Measurable R)
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given (P.map R) F G K) :
    Given P (F ∘ R) (G ∘ R) K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm : P.map (F ∘ R) = (P.map R).map F := (AEMeasurable.map_map_of_aemeasurable h1 hR.aemeasurable).symm
  refine ⟨h1.comp_measurable hR, h2.comp_measurable hR, hm ▸ h3, hm ▸ h4, fun A B hA hB => ?_⟩
  have hs : NullMeasurableSet {ω | F ω ∈ A ∧ G ω ∈ B} (P.map R) :=
    (h1.nullMeasurable hA).inter (h2.nullMeasurable hB)
  have e1 := h5 A B hA hB
  rw [Measure.map_apply₀ hR.aemeasurable hs] at e1
  refine e1.trans ?_
  have hKB : AEMeasurable (fun ω => K (F ω) B) (P.map R) := by
    have h6 : AEMeasurable (fun x => K x B) ((P.map R).map F) := (Measure.measurable_coe hB).comp_aemeasurable h3
    exact h6.comp_aemeasurable h1
  have hA' : NullMeasurableSet (F ⁻¹' A) (P.map R) := h1.nullMeasurable hA
  rw [← lintegral_indicator₀ hA', lintegral_map' (hKB.indicator₀ hA') hR.aemeasurable]
  exact lintegral_indicator₀ (hA'.preimage ⟨hR, Measure.AbsolutelyContinuous.rfl⟩) fun ω => K (F (R ω)) B

/-- **Uniqueness of the conditional law.** -/
theorem given_unique {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K K' : X → Measure Y}
    (h : Given P F G K) (h' : Given P F G K') (hs : StdAe (P.map G)) :
    ∀ᵐ ω ∂P, K (F ω) = K' (F ω) := by
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨-, -, h3', h4', h5'⟩ := h'
  have hfin : ∀ (K : X → Measure Y), AEMeasurable K (P.map F) → ∀ B, MeasurableSet B →
      AEMeasurable (fun ω => K (F ω) B) P := fun K hK B hB =>
    ((Measure.measurable_coe hB).comp_aemeasurable hK).comp_aemeasurable h1
  -- equality on one event
  have key : ∀ B, MeasurableSet B → ∀ᵐ x ∂P.map F, K x B = K' x B := fun B hB => by
    have a1 : AEMeasurable (fun x => K x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable h3
    have a2 : AEMeasurable (fun x => K' x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable h3'
    refine AEMeasurable.ae_eq_of_forall_setLIntegral_eq a1 a2 ?_ ?_ fun A hA _ => ?_
    · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp))
      filter_upwards [h4] with x hx; exact prob_le_one
    · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp))
      filter_upwards [h4'] with x hx; exact prob_le_one
    · have hA' : NullMeasurableSet (F ⁻¹' A) P := h1.nullMeasurable hA
      have e : ∀ (K : X → Measure Y), AEMeasurable (fun x => K x B) (P.map F) →
          ∫⁻ x in A, K x B ∂P.map F = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P := fun K hK => by
        rw [← lintegral_indicator hA, lintegral_map' (hK.indicator hA) h1, ← lintegral_indicator₀ hA']
        rfl
      rw [e K a1, e K' a2, ← h5 A B hA hB, ← h5' A B hA hB]
  -- all events of the code
  obtain ⟨C, hcount, hπ, -, hCm, hgen⟩ := N21_2Fin.exists_countable_pi S
  have hall : ∀ᵐ x ∂P.map F, ∀ B ∈ C, K x (c ⁻¹' B) = K' x (c ⁻¹' B) :=
    (ae_ball_iff hcount).2 fun B hB => key _ (hc (hCm B hB))
  -- the code is decoded on almost every fibre
  have hdec : ∀ (K : X → Measure Y), Given P F G K → ∀ᵐ x ∂P.map F, ∀ᵐ y ∂K x, d (c y) = y := by
    intro K hK
    obtain ⟨g1, g2, g3, g4, g5⟩ := hK
    set N := toMeasurable (P.map G) {y | ¬ d (c y) = y} with hN
    have hN0 : P.map G N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hdc
    have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
    have e1 := g5 univ N MeasurableSet.univ hNm
    have e2 : P {ω | F ω ∈ univ ∧ G ω ∈ N} = 0 := by
      rw [Measure.map_apply_of_aemeasurable g2 hNm] at hN0
      refine measure_mono_null (fun ω hω => ?_) hN0
      exact hω.2
    rw [e2, preimage_univ, Measure.restrict_univ] at e1
    have a1 : AEMeasurable (fun x => K x N) (P.map F) := (Measure.measurable_coe hNm).comp_aemeasurable g3
    rw [← lintegral_map' a1 g1] at e1
    filter_upwards [(lintegral_eq_zero_iff' a1).1 e1.symm] with x hx
    exact measure_mono_null (subset_toMeasurable _ _) hx
  refine ae_of_ae_map (p := fun x => K x = K' x) h1 ?_
  filter_upwards [hall, h4, h4', hdec K ⟨h1, h2, h3, h4, h5⟩, hdec K' ⟨h1, h2, h3', h4', h5'⟩]
    with x x1 x2 x3 x4 x5
  have e : (K x).map c = (K' x).map c := by
    have := Measure.isFiniteMeasure_map (K x) c
    refine ext_of_generate_finite _ hgen hπ (fun B hB => ?_) ?_
    · have hBm : MeasurableSet B := hCm B hB
      rw [Measure.map_apply hc hBm, Measure.map_apply hc hBm]; exact x1 B hB
    · rw [Measure.map_apply hc MeasurableSet.univ, Measure.map_apply hc MeasurableSet.univ, preimage_univ,
        measure_univ, measure_univ]
  have e' : ∀ {n : Measure Y}, (∀ᵐ y ∂n, d (c y) = y) → (n.map c).map d = n := fun {n} hn => by
    rw [Measure.map_map hd hc]
    exact (Measure.map_congr hn).trans Measure.map_id
  rw [← e' x4, ← e' x5, e]

/-- On almost every fibre the record is the given one. -/
theorem fibre_record {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} (hF : AEMeasurable F P) {κ : Kernel X Ω}
    [IsMarkovKernel κ] (h : GivenL P F id κ) (hs : StdAe (P.map F)) :
    ∀ᵐ x ∂P, ∀ᵐ x' ∂κ (F x), F x' = F x := by
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := hs
  have hE : MeasurableSet {z : X × Ω | c z.1 = c (hF.mk F z.2)} :=
    measurableSet_eq_fun (hc.comp measurable_fst) (hc.comp (hF.measurable_mk.comp measurable_snd))
  have h1 := N25_6Fin.fibre h hE (by
    filter_upwards [hF.ae_eq_mk] with x hx
    show c (F x) = c (hF.mk F x)
    rw [hx])
  have h2 := N25_6Fin.fibre' h (ae_of_ae_map hF hdc)
  have h3 := N25_6Fin.fibre' h hF.ae_eq_mk
  refine ae_of_ae_map (p := fun y => ∀ᵐ x' ∂κ y, F x' = y) hF ?_
  filter_upwards [h1, h2, h3, hdc] with y a1 a2 a4 a3
  filter_upwards [a1, a2, a4] with x b1 b2 b4
  have b3 : c y = c (F x) := by
    have b5 : c y = c (hF.mk F x) := b1
    rwa [← b4] at b5
  rw [← b2, ← b3, a3]

theorem past_absolute {V : Window} {γ : Ray} (h : N25_6Fin.Walks V γ) {i j : ℕ} (hij : i ≤ j) {t : ℝ}
    (ht : t ≤ Ray.endTime V γ i) : (γ i).absolute t = (γ j).absolute t := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [ih]
    set τ := (γ (j + 1)).exitTime (exhauster V j)
    have he : (γ (j + 1)).absolute τ = γ j := (h.cons j).2
    have hτ : Ray.endTime V γ j ≤ τ := by
      by_contra! hlt
      have h1 := (h.cons j).1.2.1 τ hlt
      have h2 : ∀ u, (γ j).η u = (γ (j + 1)).η (min τ u) := fun u =>
        (congrArg (fun a : PlaneRay => a.η u) he).symm
      apply (h.cons j).1.1
      change (γ j).η (Ray.endTime V γ j) ∈ _
      rw [h2, min_eq_left hlt.le, ← min_self τ, ← h2]
      exact h1
    have h3 : t ≤ τ := (ht.trans (h.past hij).1).trans hτ
    rw [← he]
    show PlaneRay.mk _ _ _ = PlaneRay.mk _ _ _
    congr 1 <;> funext u <;> simp only [Function.comp_apply, PlaneRay.absolute, ← min_assoc, min_eq_right h3]

end IGBlueprint.Lib.N27_1Fin
