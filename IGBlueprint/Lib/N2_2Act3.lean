import IGBlueprint.Lib.N2_2Act

/-!
# Node 2.2, item 4: the bracket of a bounded martingale with the stopped noise

A martingale `M` bounded almost surely, constant after time `N`, whose product with the stopped noise `Y` is a
martingale up to the drift `D` (`M Y − D` agrees a.s. with a martingale), has the tested bracket `D` with `Y`:
`E[c M_N (Y_t − Y_s)] = E[c (D_t − D_s)]` for bounded `c` known at `s ≤ t` (`integral_mul_cross`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_2Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-- **Tower property against a variable known at the earlier time.** -/
theorem integral_mul_martingale [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓗 P) {s t : ℝ≥0} (hst : s ≤ t)
    {f : Ω → ℝ} (hf : StronglyMeasurable[𝓗 s] f) (hfM : Integrable (fun ω => f ω * M t ω) P) :
    ∫ ω, f ω * M t ω ∂P = ∫ ω, f ω * M s ω ∂P := by
  have h1 : P[f * M t | 𝓗 s] =ᵐ[P] f * P[M t | 𝓗 s] :=
    condExp_mul_of_stronglyMeasurable_left hf hfM (hM.integrable t)
  have h2 := hM.condExp_ae_eq hst
  have e : ∫ ω, f ω * M t ω ∂P = ∫ ω, (f * M t) ω ∂P := rfl
  rw [e, ← integral_condExp (𝓗.le s)]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]

theorem integrable_bdd_mul_ae {f g : Ω → ℝ} (hf : Integrable f P) (hg : AEStronglyMeasurable g P) {C : ℝ}
    (hgC : ∀ᵐ ω ∂P, |g ω| ≤ C) : Integrable (fun ω => f ω * g ω) P := by
  have := hf.bdd_mul (c := C) hg (hgC.mono fun ω h => by rwa [Real.norm_eq_abs])
  refine this.congr (Eventually.of_forall fun ω => ?_)
  ring

variable [IsProbabilityMeasure P] {τ : Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → ℝ}

/-- **The tested bracket.** -/
theorem integral_mul_cross (hY : IsSqMart 𝓗 P Y (clockA τ)) {M M2 D : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓗 P) {C : ℝ} (hMC : ∀ r, ∀ᵐ ω ∂P, |M r ω| ≤ C) {N : ℝ≥0}
    (hMN : ∀ T, N ≤ T → M T =ᵐ[P] M N) (hM2 : Martingale M2 𝓗 P)
    (hrel : ∀ r, ∀ᵐ ω ∂P, M2 r ω = M r ω * Y r ω - D r ω) {s t : ℝ≥0} (hst : s ≤ t)
    {c : Ω → ℝ} (hc : StronglyMeasurable[𝓗 s] c) {Cc : ℝ} (hcC : ∀ ω, |c ω| ≤ Cc) :
    ∫ ω, c ω * (M N ω * (Y t ω - Y s ω)) ∂P = ∫ ω, c ω * (D t ω - D s ω) ∂P := by
  have hcm : AEStronglyMeasurable c P := (hc.mono (𝓗.le s)).aestronglyMeasurable
  have hcae : ∀ᵐ ω ∂P, |c ω| ≤ Cc := Eventually.of_forall hcC
  have hYi : ∀ r, Integrable (Y r) P := fun r => (hY.memLp r).integrable one_le_two
  have hMm : ∀ r, AEStronglyMeasurable (M r) P := fun r => (hM.integrable r).aestronglyMeasurable
  -- `c Y_r M_r'` is integrable
  have hcY : ∀ r, Integrable (fun ω => Y r ω * c ω) P := fun r => integrable_bdd_mul_ae (hYi r) hcm hcae
  have hcYM : ∀ r r', Integrable (fun ω => (Y r ω * c ω) * M r' ω) P := fun r r' =>
    integrable_bdd_mul_ae (hcY r) (hMm r') (hMC r')
  -- `E[c Y_r M_N] = E[c Y_r M_r]`
  have hstep : ∀ r, s ≤ r → ∫ ω, (Y r ω * c ω) * M N ω ∂P = ∫ ω, (Y r ω * c ω) * M r ω ∂P := by
    intro r hsr
    have hT := hMN (max r N) (le_max_right r N)
    have hf : StronglyMeasurable[𝓗 r] fun ω => Y r ω * c ω :=
      (hY.mart.1 r).mul (hc.mono (𝓗.mono hsr))
    rw [← integral_mul_martingale hM (le_max_left r N) hf (hcYM r _)]
    refine integral_congr_ae ?_
    filter_upwards [hT] with ω hω
    rw [hω]
  have hcM2 : ∀ r, Integrable (fun ω => c ω * M2 r ω) P := fun r =>
    (integrable_bdd_mul_ae (hM2.integrable r) hcm hcae).congr
      (Eventually.of_forall fun ω => by simp only; ring)
  have hcD : ∀ r, Integrable (fun ω => c ω * D r ω) P := fun r => by
    refine ((hcYM r r).sub (hcM2 r)).congr ?_
    filter_upwards [hrel r] with ω h
    simp only [Pi.sub_apply]
    rw [h]; ring
  have hkey : ∀ r, ∫ ω, (Y r ω * c ω) * M r ω ∂P =
      ∫ ω, c ω * M2 r ω ∂P + ∫ ω, c ω * D r ω ∂P := fun r => by
    rw [← integral_add (hcM2 r) (hcD r)]
    refine integral_congr_ae ?_
    filter_upwards [hrel r] with ω h
    rw [h]; ring
  calc ∫ ω, c ω * (M N ω * (Y t ω - Y s ω)) ∂P
      = ∫ ω, (Y t ω * c ω) * M N ω ∂P - ∫ ω, (Y s ω * c ω) * M N ω ∂P := by
        rw [← integral_sub (hcYM t N) (hcYM s N)]
        congr 1 with ω; ring
    _ = ∫ ω, (Y t ω * c ω) * M t ω ∂P - ∫ ω, (Y s ω * c ω) * M s ω ∂P := by
        rw [hstep t hst, hstep s le_rfl]
    _ = (∫ ω, c ω * M2 t ω ∂P + ∫ ω, c ω * D t ω ∂P) -
          (∫ ω, c ω * M2 s ω ∂P + ∫ ω, c ω * D s ω ∂P) := by rw [hkey, hkey]
    _ = ∫ ω, c ω * D t ω ∂P - ∫ ω, c ω * D s ω ∂P := by
        rw [integral_mul_martingale hM2 hst hc (hcM2 t)]; ring
    _ = ∫ ω, c ω * (D t ω - D s ω) ∂P := by
        rw [← integral_sub (hcD t) (hcD s)]
        congr 1 with ω; ring

end IGBlueprint.Lib.N2_2Ito
