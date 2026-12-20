import IGBlueprint.Lib.N4_1AmbientPointObservation
import IGBlueprint.Lib.N4_1AmbientProtectedClipTransfer
import IGBlueprint.Lib.N4_1AmbientBrownianStop

/-! Transfer each actual localized point comparison to the full
bounded clip, then pass to the closed observation on a restricted
sample law. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P ν : Measure Ω}
    [IsProbabilityMeasure P] [IsFiniteMeasure ν] {F : Filtration ℝ≥0 mΩ}
    [Approximable F P] {B : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
theorem ambient_clipped_point_observation
    (hν : ν≤P) (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    {g v : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    (hgSlab : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => g p.2 (min p.1 (t:ℝ))))
    (hgm : Measurable (fun p : Ω × ℝ => g p.1 p.2))
    (hvm : Measurable (fun p : Ω × ℝ => v p.1 p.2))
    (hvi : ∀ᵐ ω ∂P, IntegrableOn (v ω) (Ioi 0))
    {τ : ℕ → Ω → ℝ≥0} {ρ σ : Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime F (fun ω => (τ n ω:WithTop ℝ≥0)))
    (hρ : IsStoppingTime F ρ) (hσ : IsStoppingTime F σ)
    (hmono : Monotone τ) (hle : ∀ n ω, (τ n ω:ℝ≥0∞)≤ρ ω) (hρσ : ρ≤σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (ρ ω)))
    (hzg : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below σ ω∩Ioi 0)), u∉below ρ ω → g ω u=0)
    (hzv : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below σ ω∩Ioi 0)), u∉below ρ ω → v ω u=0)
    {gLocal : ℕ → Ω → ℝ → ℝ}
    (hLocal : ∀ n, ∀ᵐ ω ∂ν, ∀ᵐ u ∂volume.restrict (Ioi 0),
      (if u≤(τ n ω:ℝ) then g ω u else 0)=gLocal n ω u)
    {m : ℝ} {M : ℕ → Ω → ℝ} {A : Set Ω} {d : Ω → ℝ}
    (hprotected : ∀ n, TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (τ n ω:ℝ≥0∞))) (gLocal n)) atTop
      (fun ω => M n ω-m+∫ u in below (fun ω => (τ n ω:ℝ≥0∞)) ω∩Ioi 0,v ω u))
    (hactive : ∀ᵐ ω ∂ν, ω∈A → Tendsto (fun n => M n ω) atTop (𝓝 (d ω)))
    (hlost : ∀ᵐ ω ∂ν, ω∉A → Tendsto (fun n => M n ω) atTop (𝓝 0)) :
    TendstoInMeasure ν (predSum (stoppedProcess B σ) g) atTop
      (fun ω => A.indicator d ω-m+∫ u in below σ ω∩Ioi 0,v ω u) := by
  haveI := Girsanov.isFilteredPreBrownian_of_isFilteredBrownianReal hB
  have hBm := ProbabilityTheory.IsPreBrownianReal.isMartingale B F P
  have hX (n : ℕ) := ambient_continuous_brownian_sqMart hB hBc (hτ n)
  have hY := ambient_continuous_brownian_sqMart hB hBc hρ
  have hZ := ambient_continuous_brownian_sqMart hB hBc hσ
  apply ambient_point_observation_limit_of_ac (Measure.absolutelyContinuous_of_le hν) hBm hBc hg hgm hvm hvi
    hτ hρ hσ (fun n k hnk ω => ENNReal.coe_le_coe.2 (hmono hnk ω)) hle hρσ hlim hX hY hZ hzg hzv
    (m:=m) (M:=M) (A:=A) (d:=d) ?_ hactive hlost
  intro n
  exact ambient_protected_clip_transfer hν (hτ n) (hX n) hg hgSlab (hLocal n)
    (ambient_tendstoInMeasure_of_le hν (hprotected n))

end IGBlueprint.Lib.N4_1
