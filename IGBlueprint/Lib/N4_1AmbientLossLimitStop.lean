import IGBlueprint.Lib.N4_1AmbientCommonExhaust

/-! The supremum of the common finite protection sequence is a genuine
stopping time, and equals the actual truncated point loss almost surely. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {τ : ℕ → Ω → ℝ≥0} {σ : Ω → ℝ≥0}

theorem ambient_loss_limit_stop
    (hτ : ∀ n, IsStoppingTime F (fun ω => (τ n ω:WithTop ℝ≥0)))
    (hm : Monotone τ) (hle : ∀ n ω, τ n ω≤σ ω)
    {L : Ω → ℝ≥0∞}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (L ω))) :
    let ρ (ω : Ω) := ⨆ n, (τ n ω:ℝ≥0∞)
    IsStoppingTime F ρ ∧ (∀ n ω, (τ n ω:ℝ≥0∞)≤ρ ω) ∧
    (∀ ω, ρ ω≤(σ ω:ℝ≥0∞)) ∧ ρ=ᵐ[P] L ∧
    ∀ ω, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (ρ ω)) := by
  intro ρ
  have hstop : IsStoppingTime F ρ := by
    intro t
    have he : {ω | ρ ω≤(t:ℝ≥0∞)} = ⋂ n, {ω | (τ n ω:ℝ≥0∞)≤t} := by
      ext ω
      simp [ρ,iSup_le_iff]
    change MeasurableSet[F t] {ω | ρ ω≤(t:ℝ≥0∞)}
    rw [he]
    exact MeasurableSet.iInter fun n => hτ n t
  have hlim' (ω : Ω) : Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (ρ ω)) :=
    tendsto_atTop_iSup (fun n m hnm => ENNReal.coe_le_coe.2 (hm hnm ω))
  refine ⟨hstop,fun n ω => le_iSup (fun n => (τ n ω:ℝ≥0∞)) n,
    fun ω => iSup_le (fun n => ENNReal.coe_le_coe.2 (hle n ω)),?_,hlim'⟩
  filter_upwards [hlim] with ω hω
  exact tendsto_nhds_unique (hlim' ω) hω

end IGBlueprint.Lib.N4_1
