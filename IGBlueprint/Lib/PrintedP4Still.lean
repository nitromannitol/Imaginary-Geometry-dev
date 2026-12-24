import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.RayFamilies
import IGBlueprint.Traversals
import IGBlueprint.QuotientField
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N27_4Fin
import IGBlueprint.Lib.N37_3Opening

/-!
# A boundary line which starts at the continuation threshold

Such a line does not move.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin

/-- A word which starts at the continuation threshold gives no time in the half-plane. -/
theorem line_threshold_still (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid) (x θ : ℝ)
    (hw : ¬ (b.word k x θ).ready) :
    ∀ᵐ h ∂b.law, ∀ r ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ (b.line k x θ h)).pos r ∉ H := by
  have := IGBlueprint.Lib.N42_1Fin.prob_law hk hb
  obtain ⟨Γ, ζ, hF⟩ := IGBlueprint.Lib.N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ)
    (IGBlueprint.Lib.N27_4Fin.gff_law hb)
  obtain ⟨h', X, hT, -, -, hlaw, -, hae⟩ := IGBlueprint.Lib.N5_2Fin.flow_stage hk.1 hF
  have hord : (b.word k x θ).ordered := IGBlueprint.Lib.N5_2.word_ordered b k x θ
  have a1 : ∀ᵐ y ∂coupled k (b.word k x θ), graphPath k (b.word k x θ) y.2 = y.1.path :=
    ae_of_ae_map (IGBlueprint.Lib.N37_3.aemeasurable_pathPair hk.1 hord)
      (IGBlueprint.Lib.N15_6.fieldGraph_graphPath hk.1 hord).2
  rw [← hlaw.2] at a1
  filter_upwards [ae_of_ae_map hlaw.1 a1, hae] with h h1 ⟨_, hgen, _, _, β, hpath⟩ r _
  -- the lifetime is zero
  have hlife : (X h).life = 0 := by
    by_contra hne
    have ht : (((0 : ℝ≥0) : ℝ≥0∞)) < (X h).life := by
      rw [ENNReal.coe_zero]; exact pos_iff_ne_zero.2 hne
    obtain ⟨hw0, hl, hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn, -⟩ := id hpath
    refine hw ⟨hord, ?_⟩
    have h2 := hn 0 ht
    simp only [hw0, hl, hr] at h2
    exact h2
  have h0 : (X h).η 0 = 0 := by
    obtain ⟨⟨h0, -, -⟩, -⟩ := hgen
    simpa using h0
  have hstop : ∀ t : ℝ≥0, (X h).η t = 0 := fun t => by
    obtain ⟨-, -, hs, -⟩ := hgen
    rw [hs t (by rw [hlife]; exact bot_le), hlife]
    exact h0
  have hfun : (X h).fromTime = fun _ => pt 0 := by
    funext u
    unfold Stage.fromTime Stage.endPoint
    split
    · rw [hstop]
    · rw [ite_eq_right (by rw [hlife]; exact ENNReal.zero_ne_top), hstop]
  have hX : (X h).path = Curve.const (pt 0) := congrArg Curve.ofFun hfun
  -- the line stands at its start
  have he : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) h = h' h :=
    IGBlueprint.Lib.N27_4Fin.translate_eq (hT h)
  have hline : b.line k x θ h = Curve.const (translate (x : ℂ) (pt 0)) := by
    unfold Steps.line
    dsimp only
    rw [he, h1, hX]
    refine congrArg Curve.ofFun (funext fun u => ?_)
    rw [Function.comp_apply, IGBlueprint.Lib.N7_3Base.curve_const_run]
  have hpos : (boundaryPassage k θ (b.line k x θ h)).pos r = (x : ℂ) := by
    show value ((b.line k x θ h).run r) = (x : ℂ)
    rw [hline, IGBlueprint.Lib.N7_3Base.curve_const_run]
    show (0 : ℂ) + (x : ℂ) = (x : ℂ)
    rw [zero_add]
  rw [hpos]
  intro hH
  have : 0 < ((x : ℂ)).im := hH
  simp at this

end IGBlueprint.PrintedIV
