import IGBlueprint.Lib.N27_4_GateProfile
import IGBlueprint.Lib.N27_4_MatchedTip

/-! The mean of a slot has plain boundary values near its root (Node 27.4, card 193). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_mean {a : Stage} (ha : InnerStage a) {s : ℝ≥0} (hs : 0 < s)
    {g : GatePair} {k x θ c d : ℝ} (hk : 0 < k) (hg : g.steps.valid)
    (hw : g.freeAt k x θ) (hc : c + d = -θ * chi k)
    {w : Word} {M J : HField} (hm : SlitRead k w s a M c) (ho : ExposedRead a s M J)
    {K : Set ℂ} {f : ℂ → ℂ}
    (hb : SlotBoundary a s x f (fun z => -(Restart.canonDerivLog K (f z)).im)) :
    ∃ ε > 0, ∀ t ∈ Ioo (x - ε) (x + ε),
      Tendsto (fun z => (hvalue J (f z) + d) - chi k * (-(Restart.canonDerivLog K (f z)).im) -
        (g.steps.word k 0 0).mean k z) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨r, hr, -, hv⟩ := gate_profile hk hg hw hc
  obtain ⟨hf, hx, δ, hδ, τ, he, ht, hz, ha₀⟩ := hb
  refine matched_tip ha hs hm ho hr hv hf hx (u := a.W s) he hδ ht hz fun t ht' => ?_
  have hu : t - x ∈ Ioo (-δ) δ := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  refine ((ha₀ (t - x) hu).comp (link_shift (x := -x) (u := t) (sub_eq_add_neg t x))).congr
    fun z => ?_
  have hzz : z + ((-x : ℝ) : ℂ) + (x : ℂ) = z := by
    push_cast
    ring
  simp only [postCutArg, Function.comp, hzz]
  ring

end IGBlueprint.Lib.N27_4
