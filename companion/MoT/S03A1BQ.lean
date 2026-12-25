import MoT.S03A1BP
import MoT.S03A1BL
import MoT.S03A1BN

/-!
# A1b, part Q: the densities of a field have a mean rate
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [ν.IsAddHaarMeasure]

/-- **The densities with the profile `φ` have a mean rate**, and the densities with any other average `ψ` are close to them in mean.
The rate `r` depends on `lam`, `σ` and the dimension only. -/
theorem dn_exists {lam σ : ℝ} (hlam : lam ≠ 0) (hσ : 0 ≤ σ) (hd2 : Module.finrank ℝ X ≤ 2)
    (hb : lam ^ 2 * (1 + σ) < 2 * Module.finrank ℝ X) :
    ∃ r > 0, ∀ (U : Window) (g : ℂ → ℂ → ℝ) (ι : X → ℂ) (K : Set X) (Λ s₀ B : ℝ) (φ : ℂ → ℝ), Geo σ U g ι K Λ s₀ →
      RingEx σ U ι K s₀ B → Adm U ι K s₀ φ → Dns φ → (∀ z, φ z ≠ 0 → ‖z‖ ≤ 3) →
      (∃ N C, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U), IsGauss U (lk σ g) P h → Measurable h →
        Dn P ν K s₀ N C r fun ω s t => nc lam σ ι K s₀ φ (h ω) s t) ∧
      ∀ B₁, ∃ C, 0 ≤ C ∧ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld U), IsGauss U (lk σ g) P h → Measurable h →
        ∀ ψ, Adm U ι K s₀ ψ → Prof B₁ ψ → (∀ z, ψ z ≠ 0 → ‖z‖ ≤ 3) → ∀ s ≥ s₀, ∀ f : X → ℝ, Measurable f → (∀ t, |f t| ≤ 1) →
          ∫⁻ ω, ‖∫ t in K, f t * (nd lam σ ι K ψ (h ω) s t - nd lam σ ι K φ (h ω) s t) ∂ν‖ₑ ∂P ≤ ENNReal.ofReal (C * Real.exp (-(r * s))) := by
  obtain ⟨r, hr, H⟩ := star_one (X := X) (ν := ν) hlam hσ hd2 hb
  refine ⟨r, hr, fun U g ι K Λ s₀ B φ G hR ha pφ h3 => ?_⟩
  obtain ⟨B₂, hB₂, hsh⟩ := pφ.sh_prof
  have p0 : Prof B₂ φ := by
    have h1 := hsh 0 le_rfl zero_le_one
    have e : sh 0 φ = φ := by funext w; rw [sh_apply]; simp
    rwa [e] at h1
  have hR' : ∀ B', B ≤ B' → RingEx σ U ι K s₀ B' := fun B' hB s hs => by
    obtain ⟨χ, h1, h2, h4⟩ := hR s hs
    exact ⟨χ, h1, h2.mono hB, h4⟩
  constructor
  · obtain ⟨C, hC, hc⟩ := H U g ι K Λ s₀ (max B B₂) G (hR' _ (le_max_left _ _))
    refine ⟨cN lam Λ, C, fun Ω _ P h hG hm => ⟨hG.prob, G.comp.measurableSet, G.comp.measure_lt_top, by linarith [G.s1], hC, hr, ?_, ?_, ?_, ?_⟩⟩
    · exact (nc_meas ha G.iso.continuous G.comp.measurableSet).comp
        (((hm.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    · intro ω s t
      unfold nc; split_ifs
      · exact (nd_pos _ _ _).le
      · exact le_rfl
    · intro s hs t ht
      refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (G.mean (lam := lam) hG hm ha pφ ht hs)
      rw [nc_eq ht hs, ← ofReal_norm, Real.norm_of_nonneg (nd_pos _ _ _).le]
    · intro s hs τ h0 h1 f hf hf1
      refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (hc Ω _ P h hG hm (sh τ φ) φ (ha.sh h0) ha ((hsh τ h0 h1).mono (le_max_right _ _))
        (p0.mono (le_max_right _ _)) (sh_ne h0 h3) h3 s hs f hf hf1)
      congr 1
      refine setIntegral_congr_fun G.comp.measurableSet fun t ht => ?_
      rw [nc_eq ht hs, nc_eq ht (by linarith), nd_shift pφ]
  · intro B₁
    obtain ⟨C, hC, hc⟩ := H U g ι K Λ s₀ (max B (max B₂ B₁)) G (hR' _ (le_max_left _ _))
    exact ⟨C, hC, fun Ω _ P h hG hm ψ aψ pψ hψ3 s hs f hf hf1 => hc Ω _ P h hG hm ψ φ aψ ha
      (pψ.mono ((le_max_right _ _).trans (le_max_right _ _))) (p0.mono ((le_max_left _ _).trans (le_max_right _ _))) hψ3 h3 s hs f hf hf1⟩

end MoT.S03A1B
