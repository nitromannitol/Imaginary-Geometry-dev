import IGBlueprint.Lib.PrintedP4BdryTipCopy
import IGBlueprint.Lib.PrintedP4BdryTipCanon
import IGBlueprint.Lib.PrintedP4BdryTipStop
import IGBlueprint.Lib.N30_4FinCurDec
import IGBlueprint.Lib.N30_4FinCurChr
import IGBlueprint.Lib.N30_4FinRing
import IGBlueprint.Lib.N30_4FinOwL
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.PrintedP4Parts
import IGBlueprint.Lib.N4_6Kernel
import IGBlueprint.Lib.N4_6LandingStop
import InteractingSLE.Spec.Sec4.Aux25Term

/-!
# The germ of a line from the boundary at a stop read from the field far away

Fix a disk above the line and a test of the field outside it together with the past of the line.
The first rational time at which the test holds is, on the event that no other observation enters
the disk, a stop of the line. The germ of the line at that time is read from the field near the tip.
Comparing the two observations of the field shows that the germ holds there almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal NNRat

namespace IGBlueprint.PrintedIV.BdryTip

open InteractingSLE IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N2_3KK (stageOfC)
open QuantumZipper (H)

/-- A stage with the force points forgotten. -/
def unforced (a : Stage) : Stage := ⟨⟨a.W, fun _ _ _ => 0, a.life⟩, a.η⟩

/-- **The germ at a stop read from the field away from a disk.** -/
theorem ae_not_bad {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (hlaw : HasLawOn P h b.law) (x θ : ℝ) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : IsFlowLine k b.value b.changes x θ P h η ζ) (c : ℂ) (δ : ℝ) (hδ : 0 < δ)
    (q0 : ℚ≥0) (M : ℝ≥0)
    (F : ℝ≥0∞ → Set (Fld (win (points hWin \ closedBall c (δ / 3))) × Past))
    (hF : ∀ u, MeasurableSet (F u))
    (G : Set (((ℝ≥0∞ × Past) × ℝ≥0) × Fld (win (H ∩ ball c (δ / 4))))) (hGm : MeasurableSet G)
    (hG : ∀ (q : (ℝ≥0∞ × Past) × ℝ≥0) (h : HField),
      (∀ᶠ m : ℕ in atTop, ∀ z ∈ halfDisk (2 * (1 / 2 : ℝ) ^ m),
        (aFam x q.1).unzip q.2 z + (x : ℂ) ∈ closedBall c (3 * δ / 16)) →
      ((q, restrictField (win (H ∩ ball c (δ / 4))) h) ∈ G ↔
        ∀ᶠ m : ℕ in atTop,
          (Curve.ofRaw (PathMeasurable.raw (N62_4.futureStage (aFam x q.1) q.2)),
            (aFam x q.1).active k (back (-x) (-(θ * QuantumZipper.chiC k)) h) q.2)
              ∈ capSet k ((1 / 2 : ℝ) ^ m))) :
    ∀ᵐ ω ∂P, (lamZ q0 c (δ / 8) M (linePast η ζ ⊤ ω),
      restrictField (win (H ∩ ball c (δ / 4))) (h ω),
      restrictField (win (points hWin \ closedBall c (δ / 3))) (h ω)) ∉ badSet q0 x F G := by
  obtain ⟨Ω', mΩ', sΩ', P', hP', Fi, W, VL, VR, Bm, ζ', g, hC, hη₀, hh₀, hlaw₀, hm, hmap₀⟩ :=
    exists_copy P k hk.1 b hb h hlaw x θ η ζ hη
  have hL : (b.word k x θ).left.length = flowLineNL b.value b.changes x :=
    N5_2.word_left_length b k x θ
  have hR : (b.word k x θ).right.length = flowLineNR b.value b.changes x :=
    N5_2.word_right_length b k x θ
  have hord : (b.word k x θ).ordered := FlowLineLaw.ordered_reindex hL hR
    (FlowLineLaw.wordOf_xL _ _ _ _) (FlowLineLaw.wordOf_xR _ _ _ _)
    (Theorem15.isOrderedForceWord_flowLine b.value b.changes x)
  obtain ⟨X, hXdef⟩ : ∃ X : Ω' → Stage, X = fun ω => stageOfC (b.word k x θ) W VL VR ζ' ω :=
    ⟨_, rfl⟩
  obtain ⟨η', hη'def⟩ : ∃ η' : Ω' → ℝ≥0 → ℂ, η' = fun ω t => (X ω).η t + x := ⟨_, rfl⟩
  obtain ⟨H', hH'def⟩ : ∃ H' : Ω' → HField,
      H' = fun ω => back x (θ * QuantumZipper.chiC k) (g ω) := ⟨_, rfl⟩
  have hη'' : IsFlowLine k b.value b.changes x θ P' H' η' ζ' := by
    rw [hη'def, hH'def, hXdef]; exact hη₀
  have hh' : IsGFFWithBoundaryData P' H' b.value b.changes := by rw [hH'def]; exact hh₀
  have hlaw' : HasLawOn P' H' b.law := by rw [hH'def]; exact hlaw₀
  have hmap : P'.map (fun ω => (linePast η' ζ' ⊤ ω, H' ω))
      = P.map (fun ω => (linePast η ζ ⊤ ω, h ω)) := by
    rw [hη'def, hH'def, hXdef]; exact hmap₀
  let B : Window := win (H ∩ ball c (δ / 4))
  let O : Window := win (points hWin \ closedBall c (δ / 3))
  have hBle : B ≤ hWin := fun z hz => (interior_subset hz).1
  have hOle : O ≤ hWin := fun z hz => (interior_subset hz).1
  have hBp : points B = H ∩ ball c (δ / 4) := by
    show interior (H ∩ ball c (δ / 4)) = _
    exact (QuantumZipper.isOpen_H.inter isOpen_ball).interior_eq
  have hOp : points O ⊆ points hWin \ closedBall c (δ / 3) := by
    show interior (points hWin \ closedBall c (δ / 3)) ⊆ _
    exact interior_subset
  -- the stops on the copy
  have hcs := coupled_stage hk.1 hord hC
  have hηc : ∀ᵐ ω ∂P', ContinuousOn (η' ω) {t | (t : ℝ≥0∞) ≤ ζ' ω} := by
    filter_upwards [hcs] with ω ⟨gW, _, _, _, h4, _, _⟩
    rw [hη'def, hXdef]
    exact (h4.add continuous_const).continuousOn
  have hXm : Measurable X := by
    rw [hXdef]; exact IGBlueprint.Lib.N4_6.measurable_stageOfC hC
  have hζm : Measurable ζ' := by
    have e : (fun ω => (X ω).life) = ζ' := by rw [hXdef]; rfl
    rw [← e]
    exact N2_8Transfer.measurable_life.comp hXm
  have hηm : ∀ t, Measurable fun ω => η' ω t := fun t => by
    rw [hη'def]
    exact ((N2_8Transfer.measurable_eta_at t).comp hXm).add_const _
  obtain ⟨T, hTdef⟩ : ∃ T : Ω' → ℝ≥0∞,
      T = fun ω => min (tipExit q0 c (δ / 8) η' ζ' ω) (M : ℝ≥0∞) := ⟨_, rfl⟩
  have hTle : ∀ ω, T ω ≤ ζ' ω := fun ω => by
    rw [hTdef]; exact (min_le_left _ _).trans tipExit_le
  have hTM : ∀ ω, T ω ≤ (M : ℝ≥0∞) := fun ω => by rw [hTdef]; exact min_le_right _ _
  have hTex : ∀ ω, T ω ≤ tipExit q0 c (δ / 8) η' ζ' ω := fun ω => by
    rw [hTdef]; exact min_le_left _ _
  have hstart : Measurable (tipStart q0 ζ') := measurable_const.min hζm
  have hTm : AEMeasurable T P' := by
    rw [hTdef]
    exact (aemeasurable_tipExit (q0 := q0) (c := c) (r := δ / 8) (η := η') (ζ := ζ') hζm η' hηm
      (ae_of_all _ fun _ _ _ => rfl) hηc).min aemeasurable_const
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ : Fin 1 → Ω' → ℝ≥0∞, σ = ![tipStart q0 ζ'] := ⟨_, rfl⟩
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ : Fin 2 → Ω' → ℝ≥0∞, σ = ![tipStart q0 ζ', T] := ⟨_, rfl⟩
  have kS : ∀ {C : Type} [MeasurableSpace C] (R : Ω' → C) (t : ℝ≥0∞),
      Known P' (observed (fun ω => (R ω, linePast η' ζ' t ω)))
        {ω | tipStart q0 ζ' ω ≤ t} := by
    intro C _ R t
    refine ⟨{ω | tipStart q0 ζ' ω ≤ t}, ⟨Prod.snd ⁻¹' startSet q0 t,
      measurable_snd (measurableSet_startSet t), ?_⟩, ae_of_all _ fun _ => Iff.rfl⟩
    ext ω
    exact (tipStart_le_iff_past t).symm
  have kT : ∀ {C : Type} [MeasurableSpace C] (R : Ω' → C) (t : ℝ≥0∞),
      Known P' (observed (fun ω => (R ω, linePast η' ζ' t ω))) {ω | T ω ≤ t} := by
    intro C _ R t
    refine ⟨(fun ω => (R ω, linePast η' ζ' t ω)) ⁻¹' (Prod.snd ⁻¹'
      {p | (M : ℝ≥0∞) ≤ t ∨ p ∈ exitSet q0 c (δ / 8) t}),
      ⟨_, measurable_snd ((MeasurableSet.const _).union
        (measurableSet_exitSet (q0 := q0) (c := c) (r := δ / 8) t)), rfl⟩, ?_⟩
    filter_upwards [hηc] with ω hω
    show T ω ≤ t ↔ (M : ℝ≥0∞) ≤ t ∨ linePast η' ζ' t ω ∈ exitSet q0 c (δ / 8) t
    rw [hTdef]
    show min _ _ ≤ t ↔ _
    rw [min_le_iff, tipExit_le_iff_past hω, or_comm]
  have hσa₁ : ∀ j, AEMeasurable (σ₁ j) P' := fun j => by
    rw [hσ₁]; fin_cases j; exact hstart.aemeasurable
  have hσa₂ : ∀ j, AEMeasurable (σ₂ j) P' := fun j => by
    rw [hσ₂]; fin_cases j
    · exact hstart.aemeasurable
    · exact hTm
  have hσζ₁ : ∀ j, ∀ᵐ ω ∂P', σ₁ j ω ≤ ζ' ω := fun j => by
    rw [hσ₁]; fin_cases j; exact ae_of_all _ fun ω => min_le_right _ _
  have hσζ₂ : ∀ j, ∀ᵐ ω ∂P', σ₂ j ω ≤ ζ' ω := fun j => by
    rw [hσ₂]; fin_cases j
    · exact ae_of_all _ fun ω => min_le_right _ _
    · exact ae_of_all _ hTle
  obtain ⟨haem₁, Mf₁, hMa₁, hMf₁, hharm₁, hgreen₁⟩ :=
    line_obs P' k x θ hk b hb H' hh' hlaw' η' ζ' hη'' σ₁ hσa₁ hσζ₁ (fun j t => by
      rw [hσ₁]; fin_cases j; exact kS _ t)
  obtain ⟨haem₂, Mf₂, hMa₂, hMf₂, hharm₂, hgreen₂⟩ :=
    line_obs P' k x θ hk b hb H' hh' hlaw' η' ζ' hη'' σ₂ hσa₂ hσζ₂ (fun j t => by
      rw [hσ₂]; fin_cases j
      · exact kS _ t
      · exact kT _ t)
  -- measurable versions of the two records
  obtain ⟨Rm₁, hRm₁, hRe₁⟩ : ∃ R : Ω' → (Fin 1 → StopValue),
      Measurable R ∧ lineRec η' ζ' σ₁ =ᵐ[P'] R :=
    ⟨haem₁.mk _, haem₁.measurable_mk, haem₁.ae_eq_mk⟩
  obtain ⟨Rm₂, hRm₂, hRe₂⟩ : ∃ R : Ω' → (Fin 2 → StopValue),
      Measurable R ∧ lineRec η' ζ' σ₂ =ᵐ[P'] R :=
    ⟨haem₂.mk _, haem₂.measurable_mk, haem₂.ae_eq_mk⟩
  obtain ⟨Mm₁, hMm₁, hMe₁⟩ : ∃ N : Ω' → HField, Measurable N ∧ Mf₁ =ᵐ[P'] N :=
    ⟨hMa₁.mk _, hMa₁.measurable_mk, hMa₁.ae_eq_mk⟩
  obtain ⟨Mm₂, hMm₂, hMe₂⟩ : ∃ N : Ω' → HField, Measurable N ∧ Mf₂ =ᵐ[P'] N :=
    ⟨hMa₂.mk _, hMa₂.measurable_mk, hMa₂.ae_eq_mk⟩
  have h12 : ∀ ω, lineRec η' ζ' σ₁ ω = fun _ => lineRec η' ζ' σ₂ ω 0 := by
    intro ω
    funext j
    rw [Subsingleton.elim j 0, hσ₁, hσ₂]
    rfl
  have hF₁ : ∀ χ : HTest, ∃ F₀ : (Fin 1 → StopValue) → ℝ, Measurable F₀ ∧
      ∀ᵐ ω ∂P', Mm₁ ω χ = F₀ (Rm₁ ω) := by
    intro χ
    obtain ⟨F₀, hF₀, he⟩ := hMf₁ χ
    refine ⟨F₀, hF₀, ?_⟩
    filter_upwards [he, hRe₁, hMe₁] with ω e1 e2 e3
    rw [← e3, ← e2, e1]
  have hF₂ : ∀ χ : HTest, ∃ F₀ : (Fin 2 → StopValue) → ℝ, Measurable F₀ ∧
      ∀ᵐ ω ∂P', Mm₂ ω χ = F₀ (Rm₂ ω) := by
    intro χ
    obtain ⟨F₀, hF₀, he⟩ := hMf₂ χ
    refine ⟨F₀, hF₀, ?_⟩
    filter_upwards [he, hRe₂, hMe₂] with ω e1 e2 e3
    rw [← e3, ← e2, e1]
  have hF₁₂ : ∀ χ : HTest, ∃ F₀ : (Fin 2 → StopValue) → ℝ, Measurable F₀ ∧
      ∀ᵐ ω ∂P', Mm₁ ω χ = F₀ (Rm₂ ω) := by
    intro χ
    obtain ⟨F₀, hF₀, he⟩ := hF₁ χ
    refine ⟨fun z => F₀ fun _ => z 0,
      hF₀.comp (measurable_pi_iff.2 fun _ => measurable_pi_apply 0), ?_⟩
    filter_upwards [he, hRe₁, hRe₂] with ω e1 e2 e3
    rw [e1, ← e2, h12, e3]
  obtain ⟨R₁, hR₁⟩ : ∃ R : Ω' → (Fin 1 → StopValue) × HField, R = fun ω => (Rm₁ ω, Mm₁ ω) :=
    ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R : Ω' → ((Fin 2 → StopValue) × HField) × HField,
      R = fun ω => ((Rm₂ ω, Mm₂ ω), Mm₁ ω) := ⟨_, rfl⟩
  have hR₁m : Measurable R₁ := by rw [hR₁]; exact hRm₁.prodMk hMm₁
  have hR₂m : Measurable R₂ := by rw [hR₂]; exact (hRm₂.prodMk hMm₂).prodMk hMm₁
  have hr₁ : readSigma P' R₁ = readSigma P' (lineRec η' ζ' σ₁) := by
    rw [hR₁, readSigma_record_pair P' Rm₁ Mm₁ hF₁]
    exact IGBlueprint.Lib.N21_1Pair.disk_readSigma_congr hRe₁.symm
  have hr₂ : readSigma P' R₂ = readSigma P' (lineRec η' ζ' σ₂) := by
    rw [hR₂, readSigma_record_pair P' (fun ω => (Rm₂ ω, Mm₂ ω)) Mm₁ (fun χ => by
      obtain ⟨F₀, hF₀, he⟩ := hF₁₂ χ
      exact ⟨fun p => F₀ p.1, hF₀.comp measurable_fst, he⟩),
      readSigma_record_pair P' Rm₂ Mm₂ hF₂]
    exact IGBlueprint.Lib.N21_1Pair.disk_readSigma_congr hRe₂.symm
  have hne : hWin = ⊤ → ∀ (A : Ω' → Window), ∀ᵐ ω ∂P', (points (A ω)).Nonempty := by
    intro e
    have h0 : (0 : ℂ) ∈ hWin := by rw [e]; trivial
    have h1 : 0 < (0 : ℂ).im := h0
    simp at h1
  have hc1 : N30_4Fin.Chr P' R₁ H' (fun z => z.2) (fun z => recWin z.1) := by
    refine N30_4Fin.chr_of (U := hWin)
      (Or.inr (LQGMetric.zbAdmissible_of_subset_H fun z hz => hz)) (N := Mf₁)
      (A := fun ω => recWin (lineRec η' ζ' σ₁ ω)) (by rw [hr₁]; exact hgreen₁)
      (ae_of_all _ fun ω => ⟨recWin_le _,
        LQGMetric.zbAdmissible_of_subset_H fun z hz => hz.1⟩)
      (fun e => hne e _) ?_ ?_
    · filter_upwards [hMe₁] with ω e
      rw [hR₁]; exact e.symm
    · filter_upwards [hRe₁] with ω e
      rw [hR₁]
      show recWin (Rm₁ ω) = _
      rw [← e]
  have hc2 : N30_4Fin.Chr P' R₂ H' (fun z => z.1.2) (fun z => recWin z.1.1) := by
    refine N30_4Fin.chr_of (U := hWin)
      (Or.inr (LQGMetric.zbAdmissible_of_subset_H fun z hz => hz)) (N := Mf₂)
      (A := fun ω => recWin (lineRec η' ζ' σ₂ ω)) (by rw [hr₂]; exact hgreen₂)
      (ae_of_all _ fun ω => ⟨recWin_le _,
        LQGMetric.zbAdmissible_of_subset_H fun z hz => hz.1⟩)
      (fun e => hne e _) ?_ ?_
    · filter_upwards [hMe₂] with ω e
      rw [hR₂]; exact e.symm
    · filter_upwards [hRe₂] with ω e
      rw [hR₂]
      show recWin (Rm₂ ω) = _
      rw [← e]
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hsP : N22_1Fin.StdAe P' :=
    ⟨Ω', mΩ', sΩ', id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have hs₁ : N22_1Fin.StdAe (P'.map R₁) := by
    refine stdAe_of_retract hR₁m (e := fun z => (encRec z.1, z.2))
      (d := fun s => (decRec s.1, s.2))
      ((measurable_encRec.comp measurable_fst).prodMk measurable_snd)
      ((measurable_decRec.comp measurable_fst).prodMk measurable_snd)
      (A := Prod.fst ⁻¹' {z | ∀ l, z l ∈ range Sum.inl})
      (measurable_fst measurableSet_records) (fun z hz => Prod.ext (dec_enc hz) rfl) ?_
    filter_upwards [hRe₁] with ω e
    rw [hR₁]
    show ∀ l, Rm₁ ω l ∈ range Sum.inl
    rw [← e]
    exact fun l => ⟨_, rfl⟩
  have hs₂ : N22_1Fin.StdAe (P'.map R₂) := by
    refine stdAe_of_retract hR₂m (e := fun z => ((encRec z.1.1, z.1.2), z.2))
      (d := fun s => ((decRec s.1.1, s.1.2), s.2))
      (((measurable_encRec.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      (((measurable_decRec.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      (A := (fun z => z.1.1) ⁻¹' {z | ∀ l, z l ∈ range Sum.inl})
      ((measurable_fst.comp measurable_fst) measurableSet_records)
      (fun z hz => Prod.ext (Prod.ext (dec_enc hz) rfl) rfl) ?_
    filter_upwards [hRe₂] with ω e
    rw [hR₂]
    show ∀ l, Rm₂ ω l ∈ range Sum.inl
    rw [← e]
    exact fun l => ⟨_, rfl⟩
  have hϖ : Measurable fun z : ((Fin 2 → StopValue) × HField) × HField =>
      ((fun _ => z.1.1 0 : Fin 1 → StopValue), z.2) :=
    Measurable.prodMk (measurable_pi_iff.2 fun _ => (measurable_pi_apply 0).comp
      (measurable_fst.comp measurable_fst)) measurable_snd
  have hϖR : ∀ᵐ ω ∂P', (fun z : ((Fin 2 → StopValue) × HField) × HField =>
      ((fun _ => z.1.1 0 : Fin 1 → StopValue), z.2)) (R₂ ω) = R₁ ω := by
    filter_upwards [hRe₁, hRe₂] with ω e1 e2
    rw [hR₁, hR₂]
    refine Prod.ext ?_ rfl
    show (fun _ => Rm₂ ω 0) = Rm₁ ω
    rw [← e1, ← e2, h12]
  have hHm : AEMeasurable (fun ω => (linePast η' ζ' ⊤ ω, H' ω)) P' := by
    have hm' : Measurable fun ω => (X ω, g ω) := by
      rw [hXdef]; exact (N4_6.measurable_stageOfC hC).prodMk hC.2.1
    have hrec : ∀ᵐ ω ∂P', rec0 x (θ * QuantumZipper.chiC k) (X ω, g ω)
        = (linePast η' ζ' ⊤ ω, H' ω) := by
      filter_upwards [coupled_stage hk.1 hord hC] with ω ⟨gW, h1, h2, h3, h4, h5, h6⟩
      simp only [hXdef, hη'def, hH'def]
      unfold rec0 linePast
      refine Prod.ext (Prod.ext ?_ (funext fun q => ?_)) rfl
      · show (stageOfC (b.word k x θ) W VL VR ζ' ω).life = if ζ' ω ≤ ⊤ then ζ' ω else ⊤
        rw [if_pos le_top]
        rfl
      · show StageLaw.creg (fun v => (stageOfC (b.word k x θ) W VL VR ζ' ω).η v) _ + (x : ℂ)
          = (stageOfC (b.word k x θ) W VL VR ζ' ω).η _ + x
        rw [StageLaw.creg_eq h4, min_eq_left (le_top : ((q : ℝ≥0) : ℝ≥0∞) ≤ ⊤)]
        rfl
    exact ((measurable_rec0 x _).comp hm').aemeasurable.congr hrec
  have hH : AEMeasurable H' P' := hHm.snd
  have hw1 : ∀ᵐ ω ∂P', recWin (R₁ ω).1 ≤ hWin ∧ LQGMetric.ZBAdmissible (recWin (R₁ ω).1) ∧
      HarmonicDist (R₁ ω).2 (points (recWin (R₁ ω).1)) := by
    filter_upwards [hRe₁, hMe₁, hharm₁] with ω e1 e2 e3
    rw [hR₁]
    show recWin (Rm₁ ω) ≤ hWin ∧ LQGMetric.ZBAdmissible (recWin (Rm₁ ω)) ∧
      HarmonicDist (Mm₁ ω) (points (recWin (Rm₁ ω)))
    rw [← e1, ← e2]
    exact ⟨recWin_le _, LQGMetric.zbAdmissible_of_subset_H fun z hz => hz.1, e3⟩
  have hw2 : ∀ᵐ ω ∂P', recWin (R₂ ω).1.1 ≤ recWin (R₁ ω).1 ∧
      LQGMetric.ZBAdmissible (recWin (R₂ ω).1.1) ∧
      points (recWin (R₁ ω).1) \ closedBall c (δ / 8) ⊆ points (recWin (R₂ ω).1.1) ∧
      HarmonicDist (R₂ ω).1.2 (points (recWin (R₂ ω).1.1)) := by
    filter_upwards [hRe₁, hRe₂, hMe₂, hharm₂, hηc, ae_all_iff.2 hσζ₁, ae_all_iff.2 hσζ₂]
      with ω e1 e2 e3 e4 e5 e6 e7
    rw [hR₁, hR₂]
    show recWin (Rm₂ ω) ≤ recWin (Rm₁ ω) ∧ LQGMetric.ZBAdmissible (recWin (Rm₂ ω)) ∧
      points (recWin (Rm₁ ω)) \ closedBall c (δ / 8) ⊆ points (recWin (Rm₂ ω)) ∧
      HarmonicDist (Mm₂ ω) (points (recWin (Rm₂ ω)))
    rw [← e1, ← e2, ← e3]
    have p1 := points_recWin_lineRec η' ζ' σ₁ ω e6 e5
    have p2 := points_recWin_lineRec η' ζ' σ₂ ω e7 e5
    refine ⟨?_, LQGMetric.zbAdmissible_of_subset_H fun z hz => hz.1, ?_, e4⟩
    · show points (recWin (lineRec η' ζ' σ₂ ω)) ⊆ points (recWin (lineRec η' ζ' σ₁ ω))
      rw [p1, p2]
      refine sdiff_subset_sdiff_right (iUnion_subset fun j => ?_)
      have e : lineSeen η' (σ₁ j) ω = lineSeen η' (σ₂ 0) ω := by
        rw [Subsingleton.elim j 0, hσ₁, hσ₂]; rfl
      rw [e]
      exact subset_iUnion (fun l => lineSeen η' (σ₂ l) ω) 0
    · rw [p1, p2]
      rintro z ⟨⟨hz, hz1⟩, hzc⟩
      refine ⟨hz, fun hz2 => ?_⟩
      have h10 : lineSeen η' (σ₂ 0) ω = lineSeen η' (σ₁ 0) ω := by
        rw [hσ₁, hσ₂]; rfl
      have hsub : lineSeen η' (σ₂ 1) ω ⊆ lineSeen η' (σ₁ 0) ω ∪ closedBall c (δ / 8) := by
        refine closure_minimal ?_ (isClosed_closure.union isClosed_closedBall)
        rintro _ ⟨s, hs, rfl⟩
        have hs' : (s : ℝ≥0∞) ≤ T ω := by rw [hσ₂] at hs; exact hs
        rcases le_tipStart_or_mem_closedBall e5 (hs'.trans (hTex ω)) with h | h
        · exact Or.inl (subset_closure ⟨s, by rw [hσ₁]; exact h, rfl⟩)
        · exact Or.inr h
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz2
      have hj' : z ∈ lineSeen η' (σ₁ 0) ω ∨ z ∈ closedBall c (δ / 8) := by
        fin_cases j
        · exact Or.inl (h10.subset hj)
        · exact hsub hj
      rcases hj' with h | h
      · exact hz1 (mem_iUnion.2 ⟨0, h⟩)
      · exact hzc h
  -- the two observations
  have key := N30_4Fin.decouple (U := hWin) (P := P') N30_4Fin.ringAc N30_4Fin.ownLocal
    (c := c) (s₀ := δ / 8) (s := δ / 4) (t := δ / 3) (by linarith) (by linarith) (B := B) (O := O)
    hBle hOle (by rw [hBp]; exact inter_subset_right.trans ball_subset_closedBall)
    (by rw [hBp]; exact subset_rfl)
    (disjoint_left.2 fun z hz h => (hOp hz).2 (ball_subset_closedBall h)) hsP
    hR₁m.aemeasurable hR₂m.aemeasurable hs₁ hs₂ hϖ hϖR hH
    (M₁ := fun z => z.2) (W₁ := fun z => recWin z.1) (M₂ := fun z => z.1.2)
    (W₂ := fun z => recWin z.1.1) hc1 hc2 hw1 hw2
    (A := {p | (p.1.1.1, p.2.1, p.2.2) ∈ badSet q0 x F G})
    ((measurableSet_badSet q0 x hF hGm).preimage
      (((measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd))
  have hbad : ∀ᵐ ω ∂P', (lineRec η' ζ' σ₂ ω, restrictField B (H' ω), restrictField O (H' ω))
      ∉ badSet q0 x F G := by
    have h1 := key fun g₀ hg₀ => by
      have : StandardBorelSpace (Fld O) := LQGMetric.standardBorelSpace_distOn O
      have : Nonempty (Fld O) := by
        obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P'
        exact ⟨g₀ (R₁ ω₀)⟩
      obtain ⟨G₀, hG₀, hG₀e⟩ := record_factor P' Rm₁ hRm₁ Mm₁ hMm₁ hF₁ g₀ hg₀
      obtain ⟨E, hEdef⟩ : ∃ E : ℚ≥0 → Set (ℚ≥0 → ℂ), E = fun u => {p | q0 ≤ u ∧
          (G₀ (fun _ => .inl (((q0 : ℝ≥0) : ℝ≥0∞),
              (⊤, fun q => p (min q q0) + (x : ℂ)))), (⊤, fun q => p q + (x : ℂ)))
            ∈ F ((u : ℝ≥0) : ℝ≥0∞)} := ⟨_, rfl⟩
      have hEm : ∀ u, MeasurableSet (E u) := fun u => by
        rw [hEdef]
        refine (MeasurableSet.const _).inter ((hF _).preimage (Measurable.prodMk ?_ ?_))
        · refine hG₀.comp (measurable_pi_iff.2 fun _ => measurable_inl.comp ?_)
          exact measurable_const.prodMk (measurable_const.prodMk
            (measurable_pi_iff.2 fun q => (measurable_pi_apply _).add_const _))
        · exact measurable_const.prodMk
            (measurable_pi_iff.2 fun q => (measurable_pi_apply _).add_const _)
      have hgen := N4_6LandingStop.ae_stageOfC_gen hk.1 hord hC
      have hgood : ∀ᵐ ω ∂P', (stageOfC (b.word k x θ) W VL VR ζ' ω).generated ∧
          Continuous (stageOfC (b.word k x θ) W VL VR ζ' ω).W ∧
          (stageOfC (b.word k x θ) W VL VR ζ' ω).W 0 = 0 := by
        filter_upwards [hgen] with ω hω
        exact ⟨N4_6Gen.generated_of_mem hω, hω.1.1.1, hω.1.2.1⟩
      have hXk := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hC.1
      have hst := isStoppingTime_hitTime hk.1 hC hXk hgood E hEm M
      have hgerm := ae_germ_at_stop hk.1 hord hC hXk _ hst
      have hinj := Theorem15.aux25Statement k hk.1 hk.2 _ _ _ _ hord P' Fi W VL VR Bm ζ' hC.1
      filter_upwards [hG₀e, hRe₁, hRe₂, hηc, hcs, hgerm, hgood, hinj] with ω a1 a2 a3 a4
        ⟨gW, _, _, b3, _, b5, _⟩ a6 a7 a8
      intro hA
      rw [hR₂] at hA
      beta_reduce at a6
      have hXω : X ω = stageOfC (b.word k x θ) W VL VR ζ' ω := by rw [hXdef]
      rw [← hXω] at a6 a7 b5
      have hη'ω : ∀ t, η' ω t = (X ω).η t + x := fun t => by rw [hη'def]
      have hlife : (X ω).life = ζ' ω := by rw [hXω]; rfl
      change (Rm₂ ω, restrictField B (H' ω), g₀ (R₁ ω)) ∈ badSet q0 x F G at hA
      have ho : g₀ (R₁ ω) = G₀ (lineRec η' ζ' σ₁ ω) := by
        rw [hR₁, a2]; exact a1
      rw [← a3, ho] at hA
      have hrT : recT (lineRec η' ζ' σ₂ ω) = T ω := by rw [hσ₂]; rfl
      have hrY : recY (lineRec η' ζ' σ₂ ω) = linePast η' ζ' (T ω) ω := by rw [hσ₂]; rfl
      obtain ⟨hq, hlt, him, hnot⟩ := hA
      dsimp only at hq hlt him hnot
      set o := G₀ (lineRec η' ζ' σ₁ ω) with hodef
      set sF := stopAt F (lineRec η' ζ' σ₂ ω) o with hsF
      rw [hrT] at hlt him hnot
      rw [hrY] at him hnot
      have hsF' : sF = firstSat (fun u => (o, pastOf (linePast η' ζ' (T ω) ω) u)
          ∈ F ((u : ℝ≥0) : ℝ≥0∞)) (T ω) := by
        rw [hsF]; unfold stopAt; rw [hrT, hrY]
      have hTtop : T ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hTM ω)
      have hsFtop : sF ≠ ⊤ := ne_top_of_lt hlt
      have hq0T : ((q0 : ℝ≥0) : ℝ≥0∞) < T ω := hq.trans hlt
      have hq0ζ : ((q0 : ℝ≥0) : ℝ≥0∞) < ζ' ω := hq0T.trans_le (hTle ω)
      have hstartω : tipStart q0 ζ' ω = ((q0 : ℝ≥0) : ℝ≥0∞) := min_eq_left hq0ζ.le
      have hrec₁ : lineRec η' ζ' σ₁ ω = fun _ => .inl (((q0 : ℝ≥0) : ℝ≥0∞),
          (⊤, fun q : ℚ≥0 => η' ω (min (q : ℝ≥0) (q0 : ℝ≥0)))) := by
        funext j
        have e : σ₁ j ω = ((q0 : ℝ≥0) : ℝ≥0∞) := by
          rw [Subsingleton.elim j 0, hσ₁]; exact hstartω
        show Sum.inl (σ₁ j ω, linePast η' ζ' (σ₁ j ω) ω) = _
        rw [e, linePast_lt hq0ζ]
      have hkey : ∀ u : ℚ≥0, q0 ≤ u → ((u : ℝ≥0) : ℝ≥0∞) < T ω →
          ((fun q : ℚ≥0 => (X ω).η (min (q : ℝ≥0) (u : ℝ≥0))) ∈ E u ↔
            (o, pastOf (linePast η' ζ' (T ω) ω) u) ∈ F ((u : ℝ≥0) : ℝ≥0∞)) := by
        intro u hu huT
        have huζ : ((u : ℝ≥0) : ℝ≥0∞) < ζ' ω := huT.trans_le (hTle ω)
        have e1 : (fun _ => .inl (((q0 : ℝ≥0) : ℝ≥0∞),
              (⊤, fun q : ℚ≥0 => (X ω).η (min ((min q q0 : ℚ≥0) : ℝ≥0) (u : ℝ≥0))
                + (x : ℂ))) : Fin 1 → StopValue)
            = lineRec η' ζ' σ₁ ω := by
          have e : (fun q : ℚ≥0 => (X ω).η (min ((min q q0 : ℚ≥0) : ℝ≥0) (u : ℝ≥0)) + (x : ℂ))
              = fun q : ℚ≥0 => η' ω (min (q : ℝ≥0) (q0 : ℝ≥0)) := by
            funext q
            have hqu : min (q : ℝ≥0) (q0 : ℝ≥0) ≤ (u : ℝ≥0) :=
              (min_le_right _ _).trans (NNRat.cast_le.2 hu)
            rw [hη'ω, cast_min_rat, min_eq_left hqu]
          rw [hrec₁, e]
        have e2 : ((⊤, fun q : ℚ≥0 => (X ω).η (min (q : ℝ≥0) (u : ℝ≥0)) + (x : ℂ)) : Past)
            = pastOf (linePast η' ζ' (T ω) ω) u := by
          rw [pastOf_linePast huT.le, linePast_lt huζ]
          exact Prod.ext rfl (funext fun q => (hη'ω _).symm)
        rw [hEdef]
        simp only [mem_ofPred_eq]
        rw [e1, e2, ← hodef]
        exact and_iff_right hu
      have hhit : hitTime E (X ω) = sF := by
        rw [hsF']
        refine hitTime_eq_firstSat E (X ω) _ (q0 := q0) ?_ ?_ hkey (lt_of_lt_of_eq hq hsF')
          (lt_of_eq_of_lt hsF'.symm hlt)
        · rw [hlife]; exact hTle ω
        · intro u hu
          rw [hEdef] at hu
          exact hu.1
      have hstop : (min (hitTime E (X ω)) (M : ℝ≥0∞)).toNNReal = sF.toNNReal := by
        rw [hhit, min_eq_left (hlt.le.trans (hTM ω))]
      set s := sF.toNNReal with hsdef
      set Tn := (T ω).toNNReal with hTndef
      have hsc : (s : ℝ≥0∞) = sF := ENNReal.coe_toNNReal hsFtop
      have hTc : (Tn : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal hTtop
      have hq0s : (q0 : ℝ≥0) < s := ENNReal.coe_lt_coe.1 (lt_of_lt_of_eq hq hsc.symm)
      have hs0 : 0 < s := lt_of_le_of_lt zero_le hq0s
      have hsT : s < Tn :=
        ENNReal.coe_lt_coe.1 (lt_of_eq_of_lt hsc (lt_of_lt_of_eq hlt hTc.symm))
      have hXg : (unforced (X ω)).generated := a7.1
      have hXW : Continuous (unforced (X ω)).W := a7.2.1
      have hX0 : (unforced (X ω)).W 0 = 0 := a7.2.2
      have hXi : InjOn (unforced (X ω)).η {u : ℝ≥0 | (u : ℝ≥0∞) ≤ (unforced (X ω)).life} := by
        show InjOn (X ω).η {u : ℝ≥0 | (u : ℝ≥0∞) ≤ (X ω).life}
        rw [hlife]
        exact a8 _ (generating_congr b3 b5)
      have hTl : (Tn : ℝ≥0∞) ≤ (unforced (X ω)).life := by
        show (Tn : ℝ≥0∞) ≤ (X ω).life
        rw [hTc, hlife]; exact hTle ω
      have hy : ∀ q : ℚ≥0, (q : ℝ≥0) ≤ Tn →
          (linePast η' ζ' (T ω) ω).2 q - (x : ℂ) = (unforced (X ω)).η q := by
        intro q hqT
        have h1 : ((q : ℝ≥0) : ℝ≥0∞) ≤ T ω := hTc ▸ ENNReal.coe_le_coe.2 hqT
        have h2 : (min (min ((q : ℝ≥0) : ℝ≥0∞) (T ω)) (ζ' ω)).toNNReal = (q : ℝ≥0) := by
          rw [min_eq_left h1, min_eq_left (h1.trans (hTle ω)), ENNReal.toNNReal_coe]
        show η' ω (min (min ((q : ℝ≥0) : ℝ≥0∞) (T ω)) (ζ' ω)).toNNReal - (x : ℂ) = (X ω).η q
        rw [h2, hη'ω, add_sub_cancel_right]
      have hd : dist ((unforced (X ω)).η s + (x : ℂ)) c < 3 * δ / 16 := by
        show dist ((X ω).η s + (x : ℂ)) c < 3 * δ / 16
        rw [← hη'ω]
        have h1 : dist (η' ω s) c < δ / 8 := by
          by_contra hfar
          have hmem : s ∈ farTimes q0 c (δ / 8) η' ζ' ω :=
            ⟨hq0s.le, (hsc.le.trans hlt.le).trans (hTle ω), not_lt.1 hfar⟩
          have h2 := (hTex ω).trans (tipExit_le_of_mem hmem)
          exact absurd (lt_of_eq_of_lt hsc hlt) (not_lt.2 h2)
        linarith
      have hiff := germ_iff (a := unforced (X ω)) hXg hXW hX0 rfl hXi (k := k) (x := x)
        (a' := θ * QuantumZipper.chiC k) (c := c) (δ := δ) (G := G) hG (s := s) (T := Tn) hs0 hsT
        hTl (y := linePast η' ζ' (T ω) ω) hy hd (H' ω)
      rw [hTc] at hiff
      have heta : recEta x (linePast η' ζ' (T ω) ω).2 Tn s = (X ω).η s := by
        have h1 := recStage_eq (a := unforced (X ω)) hXg hXW hX0 rfl hXi hTl (x := x)
          (y := linePast η' ζ' (T ω) ω) hy
        have h2 := congrArg (fun d : Stage => d.η s) h1
        refine h2.trans ?_
        show (X ω).η (min Tn s) = (X ω).η s
        rw [min_eq_right hsT.le]
      have hH : (X ω).η s ∈ H := by
        show 0 < ((X ω).η s).im
        rw [← heta]
        exact him
      have hg' : back (-x) (-(θ * QuantumZipper.chiC k)) (H' ω) = g ω := by
        rw [hH'def]
        exact (eq_back (translate_symm (translate_back x _ (g ω)))).symm
      have h3 := a6
      rw [hstop] at h3
      have h4 := h3 (lt_of_eq_of_lt hsc (hlt.trans_le (hTle ω))) hH
      refine hnot (hiff.2 ?_)
      rw [hg']
      exact h4
    filter_upwards [h1, hRe₂] with ω h2 e
    intro hA
    refine h2 ?_
    rw [hR₂]
    show (Rm₂ ω, restrictField B (H' ω), restrictField O (H' ω)) ∈ badSet q0 x F G
    rw [← e]
    exact hA
  -- back to the given space
  have hlam : ∀ᵐ ω ∂P', lamZ q0 c (δ / 8) M (linePast η' ζ' ⊤ ω) = lineRec η' ζ' σ₂ ω := by
    filter_upwards [hηc] with ω hω
    rw [lamZ_past hω, hσ₂, hTdef]
  have hΦ : Measurable fun z : Past × HField =>
      (lamZ q0 c (δ / 8) M z.1, restrictField B z.2, restrictField O z.2) :=
    ((measurable_lamZ q0 c (δ / 8) M).comp measurable_fst).prodMk
      (((N2_3R.measurable_restrictField hBle).comp measurable_snd).prodMk
        ((N2_3R.measurable_restrictField hOle).comp measurable_snd))
  have hS : MeasurableSet {z : Past × HField |
      (lamZ q0 c (δ / 8) M z.1, restrictField B z.2, restrictField O z.2) ∉ badSet q0 x F G} :=
    (hΦ (measurableSet_badSet q0 x hF hGm)).compl
  have h1 : ∀ᵐ z ∂P'.map (fun ω => (linePast η' ζ' ⊤ ω, H' ω)),
      (lamZ q0 c (δ / 8) M z.1, restrictField B z.2, restrictField O z.2) ∉ badSet q0 x F G := by
    refine (ae_map_iff hHm hS).2 ?_
    filter_upwards [hbad, hlam] with ω a1 a2
    rw [a2]
    exact a1
  rw [hmap] at h1
  exact (ae_map_iff hm hS).1 h1

end IGBlueprint.PrintedIV.BdryTip
