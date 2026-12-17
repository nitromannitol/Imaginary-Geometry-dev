import IGBlueprint.Lib.N1_1Adapt
import IGBlueprint.Lib.N1_1Nonexplosion
import IGBlueprint.Lib.N1_1ScaleLaw

/-! The one-mark family on positive marks. Dilation fixes the two coefficients,
and for nonnegative log drift there is no exceptional clock endpoint. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_1
open IGBlueprint

theorem common_parameters {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) :
    ∃ m σ : ℝ, 0 ≤ σ ∧ ∀ x : ℝ, 0 < x →
      ∃ E : Set Curve, MeasurableSet E ∧ (∀ c ∈ E, GoodD c) ∧ (∀ᵐ c ∂G x, c ∈ E) ∧
        (σ = 0 → 0 ≤ m → Deterministic (G x) ∧
          ∀ᵐ c ∂G x, ∀ t : ℝ≥0, (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * m * t) ∧
        (0 < σ → 0 ≤ m → GapData (G x) E x σ (m + σ ^ 2 / 2 - 2)) := by
  let ν := (G 1).map (fun c => logGap univ 1 c 1)
  let b := ∫ y, y ∂ν
  let v := ∫ y, (y - b)^2 ∂ν
  refine ⟨b,Real.sqrt v,Real.sqrt_nonneg _,fun x hx => ?_⟩
  have hgood := ae_goodD_family hdil hR
  haveI := (hR x hx.le).1
  obtain ⟨E,hE,hE0,hEg⟩ := exists_measurable_ae (hgood x hx.le)
  have hEx : ∀ᵐ c ∂G x, c ∈ E := mem_ae_iff.mpr hE0
  obtain ⟨E',_,hE'x,hsub,hC,m,σ,hσ,⟨hm,hc,h0,hM,hQ⟩,hdet,hgap⟩ :=
    gapData_with_martingales hdil hR hx hE hEg hEx
  have he : procY E E' x 1 =ᵐ[G x] fun c => logGap univ x c 1 := by
    filter_upwards [hE'x] with c h
    rw [procY, indicator_of_mem h, logGap_univ (hsub h), ENNReal.coe_one]
  have hl : (G x).map (procY E E' x 1) = ν :=
    (Measure.map_congr he).trans (unit_log_law hdil hgood hx ((hm 1).aemeasurable.congr he))
  obtain ⟨hm',hv⟩ := unit_moments (hm 1) h0 hM hQ
  rw [hl] at hm' hv
  have hb : m = b := hm'
  subst m
  have hs : Real.sqrt v = σ := by
    change Real.sqrt (∫ y, (y - b)^2 ∂ν) = σ
    rw [← hv,Real.sqrt_sq hσ]
  rw [hs]
  refine ⟨E,hE,hEg,hEx,hdet,fun hp hnonneg => ?_⟩
  obtain ⟨S,hS,hS0,hSn⟩ := exists_measurable_ae
    (nonexplosion hx hE'x hC hc h0 hnonneg hM)
  exact hgap hp S hS (mem_ae_iff.mpr hS0) fun c h T _ => hSn c h T

end IGBlueprint.Lib.N1_1
