import IGBlueprint.Lib.G19Growth
import IGBlueprint.Lib.N21_2
import IGBlueprint.S30MarkedData

/-!
Almost surely on a positive record the mean field of a marked plane run has at most the growth of the Koebe bound on
every open set where it is represented by a harmonic function.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InnerProductSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.G19

open IGBlueprint IGBlueprint.Lib.N29_7 IGBlueprint.Lib.N29_7.Growth

theorem ae_growth_marked {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {mb : ℂ → ℝ} {gb : Gauge}
    {p : Seed} {z : Fin n → ℂ} {θ : Fin n → ℝ} (P : Measure Ω)
    (r : SurveyRun (⟨⟨⊤, mb, gb⟩, p, z, θ⟩ : Survey n) m Ω) (hr : r.legal P)
    (M : Ω → PlaneField) (hM : r.marked P M) :
    ∀ᵐ x ∂P.restrict r.positive, ∀ S : Set ℂ, IsOpen S → ∀ mm : ℂ → ℝ, HarmonicOnNhd mm S →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ S → M x ψ = ∫ z, mm z * ψ z) → Growth S mm := by
  obtain ⟨-, -, -, -, -, -, hgg, -⟩ := hM
  obtain ⟨hMm, hknown, hce⟩ := hgg
  have fam := hr.1.2.2.2
  have : IsProbabilityMeasure P := fam.2.1
  have hlaw := fam.2.2.1
  -- the background is the whole plane field
  have hfit := fam.1
  have hplane : mb = 0 ∧ gb.plane := by
    rcases hfit.1 with h | h
    · exact absurd rfl h.2.1
    · exact ⟨h.2.1, h.2.2⟩
  have hgb : gb = .turns p.r := hfit.2.2 rfl
  have hr0 : 0 < p.r := by
    have h := hplane.2
    rw [hgb] at h
    exact h
  have hlaw' : HasLawOn P r.h (Background.plane p.r).law := by
    have hb : (⟨⊤, mb, gb⟩ : Background) = Background.plane p.r := by
      rw [hplane.1, hgb]; rfl
    rw [← hb]
    exact hlaw
  refine ae_growth hMm fun ρ h0 => ?_
  set P₁ := P.restrict r.positive with hP₁
  have hF : readSigma P₁ r.R ≤ (inferInstance : MeasurableSpace Ω) :=
    MeasurableSpace.generateFrom_le fun A hA => hA.1
  have hfield : ∀ (t : ℝ) (x : Ω), r.field x (t • ρ) = t * r.h x ρ := by
    intro t x
    have hm0 : mass (t • ρ) = 0 := by
      show ∫ z, (t • ρ) z = 0
      have h : ∫ z, (t • ρ) z = t * ∫ z, ρ z := integral_const_mul t fun z => ρ z
      rw [h, h0, mul_zero]
    show shift (r.h x) _ (t • ρ) = _
    rw [Lib.N21_2.shift_apply, hm0, mul_zero, add_zero]
    exact map_smul (r.h x) t ρ
  set Y : Ω → ℝ := fun x => r.h x ρ with hY
  have hYm : AEMeasurable Y P :=
    (LQGMetric.measurable_distOn_apply ρ).comp_aemeasurable hlaw'.1
  have hgauss : P.map Y = gaussianReal 0 (LQGMetric.logCov ρ ρ).toNNReal :=
    law_zero_mass hr0 hlaw' ρ h0
  have hexpm : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp |y|) := by fun_prop
  have hbound : ∫⁻ x, ENNReal.ofReal (Real.exp |Y x|) ∂P₁ ≤
      ENNReal.ofReal (2 * Real.exp ((LQGMetric.logCov ρ ρ).toNNReal / 2)) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [← lintegral_map' hexpm.aemeasurable hYm, hgauss]
    exact lintegral_exp_abs_gaussian _
  have hYm₁ : AEMeasurable Y P₁ := hYm.restrict
  have hYi : Integrable Y P₁ := by
    refine ⟨hYm₁.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hbound.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))
  refine le_trans ?_ hbound
  refine lintegral_exp_abs_le (F := readSigma P₁ r.R) hF (Y := Y) (m := fun x => M x ρ)
    (v := fun t x => greenCov (points (r.complement x)) (t • ρ) (t • ρ)) hYi
    (fun B hB => hknown _ ((LQGMetric.measurable_distOn_apply ρ) hB)) fun t => ?_
  have h := hce (t • ρ)
  have hMs : ∀ x, M x (t • ρ) = t * M x ρ := fun x => map_smul (M x) t ρ
  simp only [hfield, hMs, Function.comp_apply] at h
  exact h

end IGBlueprint.Lib.G19
