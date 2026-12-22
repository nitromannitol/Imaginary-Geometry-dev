import IGBlueprint.Lib.N27_1_CutOrder
import IGBlueprint.Lib.N27_1_RecordShore
import IGBlueprint.S25Bank

/-! Node 27.1, piece 8.08: the two cut means differ by an odd reflection on one patch. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2
namespace Items

section
variable {U V : Window} {k : ℝ} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    {τ t : PlaneRay → ℝ} {M M₁ : ExitPair U → Fld U}

theorem onePatch (h : CutMean k m J τ M) (q : ℚ)
    (h₁ : CutMean k m J (fun b => min (q:ℝ) (τ b)) M₁)
    (c r : ℚ) (E : Set (ExitPair U))
    (he : MeasurableSet[cutG J (fun b => min (q:ℝ) (τ b))] E)
    (hp : 0 < J E) (hf : J E < ⊤)
    (hb : ∀ᵐ x ∂J, x ∈ E →
      bankChart (points (remWin (fun b => min (q:ℝ) (τ b)) x)) r
        (seenShore (fun b => min (q:ℝ) (τ b)) c x)) :
    ∀ᵐ x ∂J, x ∈ E → PatchOdd τ (fun b => min (q:ℝ) (τ b)) M M₁ c r x := by
  have hord := cutOrder h q
  dsimp only at hord
  have hE : MeasurableSet E := hord.2.1 _ (hord.1 _ he)
  have hac : onPatch J E ≪ J :=
    Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
  have hprob : IsProbabilityMeasure (onPatch J E) := by
    refine ⟨?_⟩
    simp only [onPatch, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp.ne' hf.ne
  have hm := h.2.2.2.2.2 E (hord.1 _ he) hp hf
  have hm₁ := h₁.2.2.2.2.2 E he hp hf
  have hrec := recordShore h₁ c
  have hc : Recorded (onPatch J E) (cutG J (fun b => min (q:ℝ) (τ b)))
      (seenShore (U := U) (fun b => min (q:ℝ) (τ b)) c) := by
    refine ⟨hrec.1.mono_ac hac, fun B hB => ?_⟩
    obtain ⟨A, hA, hAe⟩ := hrec.2 B hB
    exact ⟨A, hA, hac.ae_le hAe⟩
  have hbank : ∀ᵐ x ∂(onPatch J E),
      bankChart (points (remWin (fun b => min (q:ℝ) (τ b)) x)) r
        (seenShore (fun b => min (q:ℝ) (τ b)) c x) := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_of_ae (s := E) hb, ae_restrict_mem hE] with x hx hxE
    exact hx hxE
  have H := IGBlueprint.n25_5 (cutG J (fun b => min (q:ℝ) (τ b))) (cutG J τ) (onPatch J E)
    (Background.proper U m) Prod.snd M₁ M
    (remWin (fun b => min (q:ℝ) (τ b))) (remWin τ)
    (seenShore (fun b => min (q:ℝ) (τ b)) c) r hprob hord.1 hord.2.1
    (ae_of_all _ fun x => hord.2.2 x) hm₁ hm hc hbank
  have h0 : (J E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hf.ne
  unfold onPatch at H
  rw [Measure.ae_ennreal_smul_measure_iff h0, ae_restrict_iff' hE] at H
  filter_upwards [H] with x hx hxE
  exact hx hxE

end

end Items
end IGBlueprint.Lib.N27_1.Q025
