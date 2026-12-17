import IGBlueprint.Lib.N2_3Couple
import IGBlueprint.Lib.N5_2U
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N6_3Open
import InteractingSLE.Spec.Exist.CanonicalMain

/-!
# Node 7.1: flow lines at `κ = 4` and their completed traces

* `exists_isFlowLine_pos`: Leo's `Exist.exists_isFlowLine_of_thm12_thm13_only` with the package's
  Theorems 1.2 and 1.3 (`N2_3.theorem12`, `N2_3.theorem13`); its proof does not use `κ < 4`, so it
  is replayed here for every `κ > 0`.
* `aemeasurable_ct`: the completed trace of a legal flow line, moved to its root, is almost surely
  measurable (the first half of `N5_2.pathOf_boundary`).
* `boundaryLine_of`: a legal flow line from `0` gives a boundary line whose law is the chordal law
  of its word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_1L

section Exist

open InteractingSLE InteractingSLE.Exist LQGMetric InteractingSLE.Sec2.Assembly
  InteractingSLE.WholeField

/-- **Flow lines exist for every `κ > 0`** (replay of
`Exist.exists_isFlowLine_of_thm12_thm13_only`, which never uses `κ < 4`). -/
theorem exists_isFlowLine_pos {κ : ℝ} (hκ : 0 < κ)
    {b : ℝ → ℝ} {jumps : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b jumps)
    {x θ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
    (hh : IsGFFWithBoundaryData P h b jumps) :
    ∃ (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞), IsFlowLine κ b jumps x θ P h η ζ := by
  have h12 : Theorem12Statement.{0} := IGBlueprint.Lib.N2_3.theorem12
  have h13 : Theorem13Statement.{0} := IGBlueprint.Lib.N2_3.theorem13
  have hF := Theorem15.isOrderedForceWord_flowLine b jumps x
  obtain ⟨Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀, VL₀, VR₀, B₀, ζ₀, h₀, hcoup⟩ :=
    Spec.Provider.exists_isOptionalHullCoupling.{0} (κ := κ) (xL := flowLineXL b jumps x)
      (xR := flowLineXR b jumps x) (ρL := flowLineRhoL κ b jumps x θ) (ρR := flowLineRhoR κ b jumps x θ) hκ hF
  obtain ⟨Ψ, S, ηf, hΨm, hSm, hae, htr, hreal⟩ := exists_fieldDetermination_realization h12 h13 hκ hF hcoup
  set h' : Ω → LQGMetric.DistOn upperHalfPlaneOpens :=
    fun ω => flowField x (θ * QuantumZipper.chiC κ) (h ω) with hh'def
  have hh' := isGFFWithBoundaryData_flowField hκ hb x θ hh
  obtain ⟨u, hu, -⟩ := Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData (κ := κ)
    (ρL := flowLineRhoL κ b jumps x θ) (ρR := flowLineRhoR κ b jumps x θ) (vL := flowLineXL b jumps x)
    (vR := flowLineXR b jumps x)
  have hh₀ : IsGFFWithBoundaryData P₀ h₀
      (forceBoundaryData κ (flowLineRhoL κ b jumps x θ) (flowLineRhoR κ b jumps x θ) (flowLineXL b jumps x)
        (flowLineXR b jumps x)) (forceJumpSet (flowLineXL b jumps x) (flowLineXR b jumps x)) :=
    ⟨hcoup.2.1, hcoup.2.2.1⟩
  have hlaw : P.map h' = P₀.map h₀ := map_eq_of_isGFFWithBoundaryData hh' hh₀ hu
  obtain ⟨𝓕, B, hE⟩ := hreal P h' hh'.1 hlaw
  have hdet : ∀ᵐ ω ∂P₀, (pathsOfCode (Ψ (h₀ ω))).1 = ζ₀ ω ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ₀ ω →
      (pathsOfCode (Ψ (h₀ ω))).2.1 t = W₀ t ω ∧ (∀ i, (pathsOfCode (Ψ (h₀ ω))).2.2.1 i t = VL₀ i t ω) ∧
        ∀ j, (pathsOfCode (Ψ (h₀ ω))).2.2.2 j t = VR₀ j t ω := by
    filter_upwards [hae] with ω hω
    exact ⟨hω.2.1, hω.2.2⟩
  have hdatum : IsFieldRealizationDatum κ (flowLineXL b jumps x) (flowLineXR b jumps x)
      (flowLineRhoL κ b jumps x θ) (flowLineRhoR κ b jumps x θ) (pathsOfCode ∘ Ψ) P h' :=
    ⟨hκ, hF, measurable_pathsOfCode.comp hΨm, hh'.1, Ω₀, mΩ₀, P₀, hP₀, 𝓕₀, W₀, VL₀, VR₀, B₀, ζ₀, h₀, hcoup,
      hdet, hlaw⟩
  have hcoupΩ := hullClauseTransferStatement κ _ _ _ _ (pathsOfCode ∘ Ψ) P h' hdatum 𝓕 B hE
  have hS₀ : ∀ᵐ f ∂(P₀.map h₀), f ∈ S :=
    (ae_map_iff hcoup.2.1.aemeasurable hSm).2 (hae.mono fun ω hω => hω.1)
  rw [← hlaw] at hS₀
  have hSΩ : ∀ᵐ ω ∂P, h' ω ∈ S := (ae_map_iff hh'.1.aemeasurable hSm).1 hS₀
  refine ⟨fun ω t => ηf (h' ω) t + x, fun ω => cζ (Ψ (h' ω)), h', 𝓕, _, _, _, B,
    fun ω => isTranslateAddConst_flowField x _ (h ω), hcoupΩ, ?_⟩
  filter_upwards [hSΩ] with ω hω
  have e : (fun t => ηf (h' ω) t + (x : ℂ) - x) = ηf (h' ω) := by
    funext t; ring
  rw [e]
  exact htr _ hω

end Exist

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2

/-- **The completed trace of a legal flow line, moved to its root, is almost surely measurable.**
(The first half of `N5_2.pathOf_boundary`.) -/
theorem aemeasurable_ct {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    AEMeasurable (fun ω => (completedTrace (η ω) (ζ ω)).map (translate (-x))) P := by
  have hlt := ae_life_top hk hleg hF
  have htr := ae_transient hk hleg.1 hF
  have hco := ae_continuousOn hF
  obtain ⟨h', F, W, VL, VR, B, hT, hC, hgen⟩ := hF
  have hS := signed_flow hC hgen
  have hmk : ∀ᵐ ω ∂P, N61_1.mkStage ((flowDrive W VL VR ζ ω).killed (b.word k x θ)) =
      flowStage W VL VR ζ η x ω := by
    filter_upwards [hC.1.2.2.2.2, hgen, hlt] with ω hp hg hζ
    exact flowStage_eq_mkStage hg hp.2.2.2.1 hp.1 hζ
  have hXm : AEMeasurable (flowStage W VL VR ζ η x) P :=
    (N61_1.measurable_mkStage.comp_aemeasurable
      (N2_1.aemeasurable_killed hk (evolves_flow hC.1))).congr hmk
  have hfg : ∀ᵐ ω ∂P, (flowStage W VL VR ζ η x ω).toDrive.frozen (b.word k x θ) ∧
      (flowStage W VL VR ζ η x ω).generated := by
    filter_upwards [hC.1.2.2.2.2, hgen, hlt, htr] with ω hp hg hζ ht
    exact frozen_generated_flow hp hg hζ (ht hζ)
  have hlaw := N5_2.coupledByLaw hk hleg.1 F _ B h' hXm hS hfg
  have hg : AEMeasurable (fun a : Stage × HField => a.1.path)
      (P.map fun ω => (flowStage W VL VR ζ η x ω, h' ω)) := by
    refine ⟨fun a => Curve.ofRaw (PathMeasurable.raw a.1),
      PathMeasurable.measurable_path'.comp measurable_fst, ?_⟩
    have hG : ∀ᵐ a ∂(P.map fun ω => (flowStage W VL VR ζ η x ω, h' ω)), a ∈ N37_3.Good2 :=
      (ae_map_iff hlaw.1 N37_3.measurableSet_Good2).2
        (hfg.mono fun ω hω => N37_3.good2_of_generated hω.2 (h' ω))
    filter_upwards [hG] with a ha
    rw [PathMeasurable.path_eq_raw ha.1]
  have heq : (fun ω => (completedTrace (η ω) (ζ ω)).map (translate (-x))) =ᵐ[P]
      (fun a : Stage × HField => a.1.path) ∘
        (fun ω => (flowStage W VL VR ζ η x ω, h' ω)) := by
    filter_upwards [hlt, hco, htr] with ω hζ hc ht
    have hr : Regular (η ω) ⊤ := by
      rw [hζ] at hc ht
      exact ⟨hc, ht⟩
    show (completedTrace (η ω) (ζ ω)).map (translate (-x)) = (flowStage W VL VR ζ η x ω).path
    rw [hζ, map_translate_completedTrace hr x]
    exact (path_eq_completedTrace (a := flowStage W VL VR ζ η x ω) hζ).symm
  exact (hg.comp_aemeasurable hlaw.1).congr heq.symm

theorem translate_zero : translate (-((0 : ℝ) : ℂ)) = id := by
  funext p
  rcases p with _ | z
  · rfl
  · simp only [translate, atInfinity, Complex.ofReal_zero, neg_zero, add_zero]
    rfl

theorem map_translate_zero (c : Curve) : c.map (translate (-((0 : ℝ) : ℂ))) = c := by
  rw [translate_zero]
  exact N1_1.map_id c

/-- **A legal flow line from `0` gives a boundary line with the chordal law of its word.** -/
theorem boundaryLine_of {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    (hb : b.valid) (hleg : (b.word k 0 0).legal) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) :
    ∃ X : Ω → Curve, BoundaryLine k b 0 0 P h X ∧ AEMeasurable X P ∧
      P.map X = chordal k (b.word k 0 0) := by
  obtain ⟨η, ζ, hF⟩ := exists_isFlowLine_pos hk hb (x := 0) (θ := 0) hh
  have hm := aemeasurable_ct hk hleg hF
  simp only [map_translate_zero] at hm
  have hX : BoundaryLine k b 0 0 P h (fun ω => completedTrace (η ω) (ζ ω)) :=
    ⟨hm, η, ζ, hF, Eventually.of_forall fun _ => rfl⟩
  refine ⟨_, hX, hm, ?_⟩
  obtain ⟨h', -, hpath⟩ := pathOf_boundary' hk hleg hX
  have hpath' : HasLawOn P (fun ω => (completedTrace (η ω) (ζ ω), h' ω)) (paired k (b.word k 0 0)) := by
    have e : (fun ω => ((completedTrace (η ω) (ζ ω)).map (translate (-((0 : ℝ) : ℂ))), h' ω)) =
        fun ω => (completedTrace (η ω) (ζ ω), h' ω) := by
      funext ω
      rw [map_translate_zero]
    have := hpath
    unfold PathOf at this
    rw [e] at this
    exact this
  rw [← N6_3.paired_fst hk hleg.1, ← hpath'.2,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpath'.1]
  rfl

end IGBlueprint.Lib.N7_1L
