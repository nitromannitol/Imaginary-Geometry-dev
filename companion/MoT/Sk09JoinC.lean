import MoT.S09B2B
import MoT.S09D1

/-!
# Section 9, the join, part C: the assemblies 9b2 and 9d

`n9b2`: from `S09B2A.cut_at_zero` (Lemma 6.2 at the cut) and `S09B2B.to_wedge` (convergence), the limit with the observed pin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk09

open Anc Anc6 Anc7 Anc8

theorem conf_slit {a : PlaneRay} {ψ : ℂ → ℂ} (h : S08G.SlitChart a ψ) : Conf ψ quantumStrip ⊤ :=
  ⟨h.diff, h.bij.injOn, fun _ _ => trivial⟩

theorem shift_shift {U : Window} (h : Fld U) (s t : ℝ) : shift (shift h s) t = shift h (s + t) := by
  refine DFunLike.ext _ _ fun φ => ?_
  simp only [S03F1.shift_eval]; ring

theorem shift_zero {U : Window} (h : Fld U) : shift h 0 = h := by
  refine DFunLike.ext _ _ fun φ => ?_
  simp only [S03F1.shift_eval]; ring

/-- **9b2, the limit with the observed pin** (`12-inward.tex` lines 31 to 86), `w ≥ k/2`: there is a pin `c` such that the slit plane with the
field `h + c - b`, in its area-one chart, converges in law to the wedge of weight `w` in its area-one chart. Proved from `S09B2A.cut_at_zero`, `S09B2B.to_wedge`, `S09D1.slit_reads`. -/
theorem n9b2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 ≤ w) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PlaneRay} {h : Ω → PlaneField} (E : InwardPair γ w P a h) :
    ∃ c : Ω → ℝ, AEMeasurable c P ∧ ∀ φ : Test hWin,
      Tendsto (fun b : ℝ => ∫ ω, cis (slitOne γ (a ω) (shift (h ω) (c ω - b)) φ) ∂P) atTop
        (𝓝 (∫ k, cis (k φ) ∂unitWedge γ w .area)) := by
  obtain ⟨c, H, hc, hH, hC⟩ := MoT.S09B2A.cut_at_zero hγ hw E
  have conv : ∀ φ : Test hWin, Tendsto (fun b : ℝ => ∫ ω, cis (unitChart γ .area (ofStrip γ (shift (H ω) (-b))) φ) ∂P) atTop
      (𝓝 (∫ k, cis (k φ) ∂unitWedge γ w .area)) := by
    obtain ⟨𝒪, C⟩ := hC
    exact fun φ => @MoT.S09B2B.to_wedge γ w hγ hw Ω 𝒪 mΩ P H C φ
  refine ⟨c, hc, fun φ => (conv φ).congr fun b => integral_congr_ae ?_⟩
  filter_upwards [hH, ((MoT.S09D1.slit_reads hγ hw).1 E).chart] with ω ⟨ψ, hψ, e⟩ ⟨_, hch⟩
  have h1 : shift (H ω) (-b) = chg γ quantumStrip ψ (shift (h ω) (c ω - b)) := by
    rw [e, ← chg_shift (conf_slit hψ), shift_shift, sub_eq_add_neg]
  simp only [h1, hch ψ hψ]

end MoT.Sk09
