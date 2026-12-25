import IGBlueprint.Lib.PrintedP4BdryTipCanon
import InteractingSLE.Spec.Sec4.Aux25Term

/-!
# A flow line from the boundary, moved to zero, is a generated and simple stage
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.BdryTip

open InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N2_3KK (stageOfC)

/-- **The line and its stage.** For every driver which generates the line moved to zero, the stage
is generated and the trace is injective up to the lifetime. -/
theorem ae_bdry_base {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (h : Ω → HField) (x θ : ℝ) (η : Ω → ℝ≥0 → ℂ)
    (ζ : Ω → ℝ≥0∞) (hη : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} ∧ η ω 0 = x ∧
      ∀ Wc : ℝ≥0 → ℝ, IsGeneratingTrace Wc (ζ ω) (fun t => η ω t - x) →
        (bdryStage Wc (η ω) (ζ ω) x).generated ∧
          InjOn (bdryStage Wc (η ω) (ζ ω) x).η {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ζ ω} := by
  set w := b.word k x θ with hwdef
  have hL : w.left.length = flowLineNL b.value b.changes x := N5_2.word_left_length b k x θ
  have hR : w.right.length = flowLineNR b.value b.changes x := N5_2.word_right_length b k x θ
  have hxL : ∀ i, w.xL i = flowLineXL b.value b.changes x (Fin.cast hL i) :=
    FlowLineLaw.wordOf_xL _ _ _ _
  have hxR : ∀ i, w.xR i = flowLineXR b.value b.changes x (Fin.cast hR i) :=
    FlowLineLaw.wordOf_xR _ _ _ _
  have hρL : ∀ i, w.ρL i = flowLineRhoL k b.value b.changes x θ (Fin.cast hL i) :=
    FlowLineLaw.wordOf_ρL _ _ _ _
  have hρR : ∀ i, w.ρR i = flowLineRhoR k b.value b.changes x θ (Fin.cast hR i) :=
    FlowLineLaw.wordOf_ρR _ _ _ _
  have hord : w.ordered := FlowLineLaw.ordered_reindex hL hR hxL hxR
    (Theorem15.isOrderedForceWord_flowLine b.value b.changes x)
  obtain ⟨h₁, F₁, W₁, VL₁, VR₁, B₁, _, hC₁, hgen⟩ := hη
  have hC₁w := coupling_word hL hR hxL hxR hρL hρR hC₁
  have hinj := Theorem15.aux25Statement k hk.1 hk.2 _ _ _ _ hord P F₁ W₁ _ _ B₁ ζ hC₁w.1
  filter_upwards [coupled_stage hk.1 hord hC₁w, hgen, hinj] with ω
    ⟨gW, h1, h2, h3, h4, h5, h6⟩ hg hi
  have hg' : IsGeneratingTrace gW (ζ ω) (fun t => η ω t - x) :=
    generating_congr (fun u hu => (h3 u hu).symm) hg
  obtain ⟨X, hX⟩ : ∃ X : Stage, X = stageOfC w W₁ (fun i => VL₁ (Fin.cast hL i))
      (fun j => VR₁ (Fin.cast hR j)) ζ ω := ⟨_, rfl⟩
  rw [← hX] at h4 h5 h6
  have hlife : X.life = ζ ω := by rw [hX]; rfl
  have hXη : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ ζ ω → X.η u = η ω u - x :=
    fun u hu => trace_unique h1 h2 h5 hg' hu
  have hfun : (fun t : ℝ≥0 => η ω (min (t : ℝ≥0∞) (ζ ω)).toNNReal - (x : ℂ)) = X.η := by
    funext t
    have hm : ((min (t : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0∞) = min (t : ℝ≥0∞) (ζ ω) :=
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
    rw [← hXη _ (hm.le.trans (min_le_right _ _))]
    rcases le_total (t : ℝ≥0∞) (ζ ω) with ht | ht
    · rw [min_eq_left ht, ENNReal.toNNReal_coe]
    · rw [min_eq_right ht]
      have h7 := h6.2.2.1 t (hlife.le.trans ht)
      rw [hlife] at h7
      exact h7.symm
  refine ⟨(hg.2.1.add (continuousOn_const (c := (x : ℂ)))).congr
      fun t _ => (sub_add_cancel _ _).symm,
    sub_eq_zero.1 hg.1, fun Wc hWc => ?_⟩
  have e : bdryStage Wc (η ω) (ζ ω) x = ⟨⟨Wc, fun _ _ _ => 0, ζ ω⟩, X.η⟩ := by
    unfold bdryStage
    rw [← hfun]
  rw [e]
  refine ⟨⟨⟨h5.1, h5.2.1, fun t ht => ?_⟩, fun t ht => ?_, fun t ht => ?_, fun ht => ?_⟩,
    hi _ (generating_congr h3 h5)⟩
  · have e' : EqOn X.η (fun t => η ω t - (x : ℂ)) (Icc 0 t) := fun u hu =>
      hXη u ((ENNReal.coe_le_coe.2 hu.2).trans ht.le)
    have h7 := hWc.2.2 t ht
    rw [← e'.image_eq] at h7
    exact h7
  · exact h6.2.1 t (le_of_le_of_eq ht hlife.symm)
  · have h7 := h6.2.2.1 t (hlife.le.trans ht)
    rw [hlife] at h7
    exact h7
  · exact h6.2.2.2 (hlife.trans ht)

end IGBlueprint.PrintedIV.BdryTip
