import IGBlueprint.Lib.N21_1RestartProbability

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Probability limits agree when the approximating sequences have
uniformly vanishing L² discrepancies and the selected limit converges
almost surely. -/
theorem restart_limit_eq_of_approx {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℕ → Ω → ℝ} {g : ℕ → ℕ → Ω → ℝ} {F M : Ω → ℝ} {G : ℕ → Ω → ℝ}
    (hf : ∀ n,AEStronglyMeasurable (f n) P) (hg : ∀ m n,AEStronglyMeasurable (g m n) P)
    (hF : TendstoInMeasure P f atTop F) (hG : ∀ m,TendstoInMeasure P (g m) atTop (G m))
    {C : ℕ → ℝ≥0∞} (hC : Tendsto C atTop (𝓝 0)) (hbound : ∀ m n,eLpNorm (f n-g m n) 2 P≤C m)
    (hM : ∀ᵐ ω ∂P,Tendsto (fun m => G m ω) atTop (𝓝 (M ω))) : F=ᵐ[P] M := by
  have hFm := hF.aestronglyMeasurable hf
  have hGm (m : ℕ) := (hG m).aestronglyMeasurable (hg m)
  have h (m : ℕ) : eLpNorm (F-G m) 2 P≤C m :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall (hbound m))
      (restart_tendstoInMeasure_sub hf (hg m) hF (hG m)) (fun n => (hf n).sub (hg m n))
  have he : Tendsto (fun m => eLpNorm (G m-F) 2 P) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ => bot_le)
    intro m
    change eLpNorm (G m-F) 2 P ≤ C m
    rw [eLpNorm_sub_comm];exact h m
  have hL := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hGm hFm he
  exact tendstoInMeasure_ae_unique hL (tendstoInMeasure_of_tendsto_ae hGm hM)

end IGBlueprint.Lib.N21_1Pair
