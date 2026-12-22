import IGBlueprint.Lib.N6_3FinMeet
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2FinE
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N14_1Pair
import InteractingSLE.Spec.Sec5.CfRegQ

/-!
# Node 6.3, final assembly: the two flow lines of one field

* `paired_gff`: under `paired k (b.word k 0 0)` the field is a GFF with the data `b`;
* `rootLine k b y h`: the flow line from the root `y`, as a measurable function of the field;
* **`exists_lines`**: under this law the first curve and `rootLine` are completed traces of two
  available flow lines of the same field, which agree as curves after each contact
  (IG.tex 2343-2350).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

theorem isProb_paired {k : ℝ} (hk : 0 < k) (b : Steps) (x θ : ℝ) :
    IsProbabilityMeasure (paired k (b.word k x θ)) :=
  N4_1.isProbabilityMeasure_paired hk (word_ordered b k x θ)

/-- **The field of the word of `b` at the root `0` is a GFF with the data `b`.** -/
theorem paired_gff {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) :
    InteractingSLE.IsGFFWithBoundaryData (paired k (b.word k 0 0)) Prod.snd b.value b.changes := by
  set w := b.word k 0 0 with hw
  have h1 : InteractingSLE.IsGFFWithBoundaryData (paired k w) Prod.snd (w.heights k) w.marks := by
    refine InteractingSLE.Sec5.CfRegQ.isGFFWithBoundaryData_of_map_eq (N7_1F.gff_word k w)
      measurable_snd ?_
    rw [N37_3.paired_snd hk (word_ordered b k 0 0), Measure.map_id]
  refine ⟨measurable_snd, fun u hu => ?_⟩
  have hm := N7_1F.mean_spec k w
  have hS : (w.marks ∪ (b.changes : Set ℝ)).Finite :=
    (N7_1H.finite_marks w).union b.changes.finite_toSet
  have hm' : InteractingSLE.IsBoundedHarmonicExtension b.value (w.marks ∪ (b.changes : Set ℝ))
      (w.mean k) := by
    refine ⟨hm.1, hm.2.1, fun x hx => ?_⟩
    have h2 := hm.2.2 x fun h => hx (Or.inl h)
    rw [word_heights hk hb 0 0 fun h => hx (Or.inl h), zero_mul, add_zero, add_zero,
      (lim_eq_of_notMem hb fun h => hx (Or.inr h)).2] at h2
    exact h2
  have hu' : InteractingSLE.IsBoundedHarmonicExtension b.value (w.marks ∪ (b.changes : Set ℝ)) u :=
    ⟨hu.1, hu.2.1, fun x hx => hu.2.2 x fun h => hx (Or.inr h)⟩
  have he : EqOn u (w.mean k) QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension hS hm' hu'
  have e : (fun φ (ω : Curve × HField) => ω.2 φ - ∫ z, u z * φ z) =
      fun φ (ω : Curve × HField) => ω.2 φ - ∫ z, w.mean k z * φ z := by
    funext φ ω
    rw [N7_1F.integral_congr_H he φ]
  rw [e]
  exact h1.2 _ hm

/-- The flow line from the root `y`, read off the field. -/
def rootLine (k : ℝ) (b : Steps) (y : ℝ) (h : HField) : Curve :=
  (graphPath k (b.word k y 0) (shiftField y h)).map (translate y)

theorem translate_self (a h : HField) (c : ℝ) (e : h = a) :
    InteractingSLE.IsTranslateAddConst 0 (0 * c) a h := by
  intro φ φ' hφ
  have : φ' = φ := DFunLike.ext _ _ fun z => by
    have := hφ z
    simpa using this
  rw [this, zero_mul, zero_mul, add_zero, e]

theorem ae_graph {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} (hk : 0 < k) {w : Word}
    (hw : w.ordered) {h : Ω → HField} {c : Ω → Curve} (hc : PathOf k w P h c) :
    ∀ᵐ ω ∂P, graphPath k w (h ω) = c ω := by
  have h1 := (N15_6.fieldGraph_graphPath hk hw).2
  rw [← hc.2] at h1
  exact ae_of_ae_map hc.1 h1

theorem map_translate_back (c : Curve) (y : ℝ) :
    (c.map (translate (-(y : ℂ)))).map (translate (y : ℂ)) = c := by
  rw [N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
    (continuous_translate _).continuousOn (mapsTo_univ _ _) (continuous_translate _).continuousOn]
  have : translate (y : ℂ) ∘ translate (-(y : ℂ)) = id := by
    funext z
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show ((z + -(y : ℂ) + (y : ℂ) : ℂ) : Sph) = (z : Sph)
      rw [neg_add_cancel_right]
  rw [this]
  exact N1_1.map_id c

/-- **The two flow lines of one field.** -/
theorem exists_lines {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (y : ℝ) :
    ∃ (η₁ η₂ : Curve × HField → ℝ≥0 → ℂ) (ζ₁ ζ₂ : Curve × HField → ℝ≥0∞),
      ∀ᵐ ω ∂paired k (b.word k 0 0), Regular (η₁ ω) (ζ₁ ω) ∧ Regular (η₂ ω) (ζ₂ ω) ∧
        ω.1 = completedTrace (η₁ ω) (ζ₁ ω) ∧
        rootLine k b y ω.2 = completedTrace (η₂ ω) (ζ₂ ω) ∧
        ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζ₁ ω → (t : ℝ≥0∞) ≤ ζ₂ ω → η₁ ω s = η₂ ω t →
          InteractingSLE.AgreeAsCurvesAfter (η₁ ω) (ζ₁ ω) s (η₂ ω) (ζ₂ ω) t := by
  have := isProb_paired hk.1 b 0 0
  have hG := paired_gff hk.1 hb
  obtain ⟨η₁, ζ₁, h₁⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := 0) hG
  obtain ⟨η₂, ζ₂, h₂⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := y) (θ := 0) hG
  obtain ⟨g₁, hT₁, -, hP₁⟩ := flow_path hk.1 h₁ (Eventually.of_forall fun _ => rfl)
  obtain ⟨g₂, hT₂, -, hP₂⟩ := flow_path hk.1 h₂ (Eventually.of_forall fun _ => rfl)
  refine ⟨η₁, η₂, ζ₁, ζ₂, ?_⟩
  filter_upwards [ae_continuousOn h₁, ae_continuousOn h₂,
    ae_transient hk.1 (word_ordered b k 0 0) h₁, ae_transient hk.1 (word_ordered b k y 0) h₂,
    ae_graph hk.1 (word_ordered b k 0 0) hP₁, ae_graph hk.1 (word_ordered b k y 0) hP₂,
    (N15_6.fieldGraph_graphPath hk.1 (word_ordered b k 0 0)).2, ae_agree hk hb hG h₁ h₂]
    with ω a1 a2 a3 a4 a5 a6 a7 a8
  have hself := translate_self ω.2 ω.2 (QuantumZipper.chiC k) rfl
  have e1 : g₁ ω = ω.2 := by
    have := eq_shiftField hself (hT₁ ω)
    have h3 := eq_shiftField hself hself
    exact this.trans h3.symm
  have e2 : g₂ ω = shiftField y ω.2 := by
    have := eq_shiftField hself (hT₂ ω)
    rwa [sub_zero] at this
  refine ⟨⟨a1, a3⟩, ⟨a2, a4⟩, ?_, ?_, a8⟩
  · rw [← a7, ← e1, a5]
    exact N7_1L.map_translate_zero _
  · show (graphPath k (b.word k y 0) (shiftField y ω.2)).map (translate y) = _
    rw [← e2, a6]
    exact map_translate_back _ y

end IGBlueprint.Lib.N6_3Fin
