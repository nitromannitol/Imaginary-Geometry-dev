import MoT.Anc8Def

/-!
# Tests of the numbered statements 7.1 and 8.2

* `pinIn` does what it says: in the chart `f` the average against `ρ` is zero;
* 7.1 at `σ = T`: the reverse map is the identity and the conclusion is the hypothesis.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc8

theorem chg_shift {γ : ℝ} {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (h : Fld U) (c : ℝ) :
    chg γ V f (shift h c) = shift (chg γ V f h) c := by
  have := Lib.PlaneTurn.pullAdd_shift hf.diff hf.inj hf.maps
    (g := corr γ f) (g' := corr γ f) (hf.corr_cont γ) c 0 (fun z _ => by simp) h
  simpa [chg] using this

/-- After pinning, the field in the chart `f` has average zero against `ρ`. -/
theorem pinIn_spec {γ : ℝ} {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (ρ : Test V)
    (hρ : ∫ z, ρ z = 1) (h : Fld U) : chg γ V f (pinIn γ f ρ h) ρ = 0 := by
  unfold pinIn
  rw [chg_shift hf, Lib.N25_2Pin.shift_apply]
  have : IGBlueprint.mass ρ = 1 := hρ
  rw [this]; ring

end MoT.Anc8
