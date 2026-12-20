import IGBlueprint.Lib.N1_1CutPhysical
import IGBlueprint.Lib.N1_1Adapt
import IGBlueprint.Lib.N1_1Nonexplosion
import IGBlueprint.Lib.N1_1ScaleLaw

/-! The interior test martingales from the dilation and restart hypotheses of 1.1.
The log cut, including the full observed curve prefix, supplies the filtration. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
open IGBlueprint

theorem interior_tests {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) :
    ∃ m σ : ℝ, 0 ≤ σ ∧ ∀ x, 0 < x → ∀ E : Set Curve, MeasurableSet E →
      (∀ c ∈ E, GoodD c) → (∀ᵐ c ∂G x, c ∈ E) →
      ∃ (S : Set Curve) (Ψ : ℚ → Curve → ℝ≥0∞) (hv : ∀ ℓ, (passStop (envL Ψ) ℓ).Valid),
        MeasurableSet S ∧ (∀ᵐ c ∂G x, c ∈ S) ∧ S ⊆ E ∧ (∀ c ∈ S, ClockOK E x c) ∧
        (∀ c ∈ E, ∀ v ∈ unitInterval, envL Ψ (c.part 0 v) = sclk E x c v) ∧
        let Y := procY E S x
        let F := cutFilt (G x) (envL Ψ) (monotoneOn_envL Ψ) (fun l => (hv l).2.1)
        StronglyAdapted F Y ∧ (∀ c, Continuous (Y · c)) ∧
        ∀ (n : ℕ) (k : ℝ≥0),
          (Martingale (fun s c => logM Y n x m σ (min s (exitT Y k c)) c) F (G x) ∧
           Martingale (fun s c => logM Y n x m σ (min s (exitT Y k c)) c ^ 2 -
             logA Y n x σ (min s (exitT Y k c)) c) F (G x)) ∧
          ∀ c ∈ S, ∀ s : ℝ≥0, logM Y n x m σ s c =
              correctedTest (m + σ^2/2) σ n (gapR E x c) (invR E x c s) ∧
            logA Y n x σ s c = testClock σ n (gapR E x c) (invR E x c s) := by
  let ν := (G 1).map (fun c => logGap univ 1 c 1)
  let a := ∫ y, y ∂ν
  let v := ∫ y, (y - a)^2 ∂ν
  refine ⟨a,Real.sqrt v,Real.sqrt_nonneg _,fun x hx E hE hg hae => ?_⟩
  have hgood := ae_goodD_family hdil hR
  have hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y) := fun y hy => (hR y hy).1
  have := hprob x hx.le
  obtain ⟨S,hSm,hS,hsub,hC⟩ := exists_clockSet_ae hx hprob (hdil x hx.le) hgood
    (hR x hx.le) hE hg hae
  obtain ⟨Ψ,hv,hΨ,he⟩ := exists_sclk_stop_both hE hg x
  obtain ⟨ha,hc,h0,m,σ,hσ,hM,hQ⟩ := prefix_levy hx hprob (hdil x hx.le) hgood
    (hR x hx.le) hE hg hae hv hΨ he hSm hS hsub hC (fun l => (hv l).2.1)
  have hy : Measurable (procY E S x 1) := (ha 1).measurable.mono
    (cutFilt (G x) (envL Ψ) (monotoneOn_envL Ψ) (fun l => (hv l).2.1) |>.le 1) le_rfl
  have hu : procY E S x 1 =ᵐ[G x] fun c => logGap univ x c 1 := by
    filter_upwards [hS] with c h
    rw [procY,indicator_of_mem h,logGap_univ (hsub h),ENNReal.coe_one]
  have hl : (G x).map (procY E S x 1) = ν :=
    (Measure.map_congr hu).trans (unit_log_law hdil hgood hx (hy.aemeasurable.congr hu))
  obtain ⟨hm,hs⟩ := unit_moments hy h0 hM hQ
  rw [hl] at hm hs
  have hma : m = a := hm
  subst m
  have heq : Real.sqrt v = σ := by
    change Real.sqrt (∫ y, (y - a)^2 ∂ν) = σ
    rw [← hs,Real.sqrt_sq hσ]
  rw [heq]
  refine ⟨S,Ψ,hv,hSm,hS,hsub,hC,he,ha,hc,fun n k => ⟨log_martingales ha hc h0 hM hQ x n k,
    fun c h => log_to_physical hx h (hsub h) (hg c (hsub h)) (hC c h) n a σ⟩⟩

end IGBlueprint.Lib.N1_1.GapCutoff
