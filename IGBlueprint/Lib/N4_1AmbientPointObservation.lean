import IGBlueprint.Lib.N4_1AmbientLossDrift

/-! Pass from protected common-clock point means to the full observed
innovation, using the actual vanishing coefficient after point loss. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} [Approximable F P] {B : ℝ≥0 → Ω → ℝ}

theorem ambient_point_observation_limit_of_ac {Q : Measure Ω} [IsFiniteMeasure Q] (hQP : Q ≪ P) (hB : Martingale B F P) (hBc : ∀ ω, Continuous (B · ω))
    {g v : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    (hgm : Measurable fun p : Ω × ℝ => g p.1 p.2)
    (hvm : Measurable fun p : Ω × ℝ => v p.1 p.2)
    (hvi : ∀ᵐ ω ∂P, IntegrableOn (v ω) (Ioi 0))
    {τ : ℕ → Ω → ℝ≥0∞} {ρ σ : Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime F (τ n)) (hρ : IsStoppingTime F ρ) (hσ : IsStoppingTime F σ)
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ ρ) (hρσ : ρ ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (ρ ω)))
    (hX : ∀ n, IsSqMart F P (stoppedProcess B (τ n)) (clockA (τ n)))
    (hY : IsSqMart F P (stoppedProcess B ρ) (clockA ρ))
    (hZ : IsSqMart F P (stoppedProcess B σ) (clockA σ))
    (hzg : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below σ ω ∩ Ioi 0)),
      u ∉ below ρ ω → g ω u = 0)
    (hzv : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below σ ω ∩ Ioi 0)),
      u ∉ below ρ ω → v ω u = 0)
    {m : ℝ} {M : ℕ → Ω → ℝ} {A : Set Ω} {d : Ω → ℝ}
    (hprotected : ∀ n, TendstoInMeasure Q (predSum (stoppedProcess B (τ n)) g) atTop
      (fun ω => M n ω-m+∫ u in below (τ n) ω ∩ Ioi 0,v ω u))
    (hactive : ∀ᵐ ω ∂Q, ω ∈ A → Tendsto (fun n => M n ω) atTop (𝓝 (d ω)))
    (hlost : ∀ᵐ ω ∂Q, ω ∉ A → Tendsto (fun n => M n ω) atTop (𝓝 0)) :
    TendstoInMeasure Q (predSum (stoppedProcess B σ) g) atTop
      (fun ω => A.indicator d ω-m+∫ u in below σ ω ∩ Ioi 0,v ω u) := by
  obtain ⟨I,J,hI,hJ,hIL,hJL,hIJ⟩ := ambient_announcing_integrals hB hBc hg hgm hτ hρ hmono hle hlim hX hY
  obtain ⟨L,hL,hLL,hLp⟩ := hZ.exists_limit_predSum hσ.measurable' hg
  have hJp : J =ᵐ[P] L := ambient_integral_frozen_at_loss hB hBc hg hρ hσ hρσ hzg hY hZ hJ hL hJL hLL
  let V (n : ℕ) (ω : Ω) := ∫ u in below (τ n) ω ∩ Ioi 0,v ω u
  let D (ω : Ω) := ∫ u in below ρ ω ∩ Ioi 0,v ω u
  have hVm (n : ℕ) : AEStronglyMeasurable (V n) P := by
    have hset : MeasurableSet {p : Ω × ℝ | p.2 ∈ below (τ n) p.1 ∩ Ioi 0} :=
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((hτ n).measurable'.comp measurable_fst)).inter (measurableSet_lt measurable_const measurable_snd)
    apply Measurable.aestronglyMeasurable
    convert (hvm.indicator hset).stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable using 1
    funext ω
    change (∫ u in below (τ n) ω ∩ Ioi 0,v ω u) = _
    rw [← integral_indicator ((measurableSet_below _ _).inter measurableSet_Ioi)]
    rfl
  have hV := ambient_drift_tendsto_loss hmono hle hlim hvi hVm
  have hD := ambient_drift_frozen_at_loss hρσ hzv
  have hEq (n : ℕ) : I n =ᵐ[Q] fun ω => M n ω-m+V n ω := by
    have hm := fun k => ((hX n).memLp_elemSum (hg.adapted k) (hg.abs_coef_le k)).aestronglyMeasurable
    exact tendstoInMeasure_ae_unique (ambient_tendstoInMeasure_of_ac hQP hm
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hm (hI n).aestronglyMeasurable (hIL n))) (hprotected n)
  have hEqall := ae_all_iff.2 hEq
  have hA : ∀ᵐ ω ∂Q, ω ∈ A → Tendsto (fun n => m+I n ω-V n ω) atTop (𝓝 (d ω)) := by
    filter_upwards [hEqall,hactive] with ω he ha hw
    refine (ha hw).congr fun n => ?_
    rw [he n]
    ring
  have hN : ∀ᵐ ω ∂Q, ω ∉ A → Tendsto (fun n => m+I n ω-V n ω) atTop (𝓝 0) := by
    filter_upwards [hEqall,hlost] with ω he ha hw
    refine (ha hw).congr fun n => ?_
    rw [he n]
    ring
  have hIm := fun n => (hI n).aestronglyMeasurable
  have hmean := ambient_mean_at_loss (fun n => (hIm n).mono_ac hQP) (fun n => (hVm n).mono_ac hQP)
    (ambient_tendstoInMeasure_of_ac hQP hIm hIJ) (ambient_tendstoInMeasure_of_ac hQP hVm hV) hA hN
  apply (ambient_tendstoInMeasure_of_ac hQP (fun k => ((hZ).memLp_elemSum (hg.adapted k) (hg.abs_coef_le k)).aestronglyMeasurable) hLp).congr_right
  filter_upwards [hQP.ae_le hJp,hQP.ae_le hD,hmean] with ω hj hd hm
  change m+J ω-D ω = A.indicator d ω at hm
  change D ω = _ at hd
  rw [← hj,← hd,← hm]
  ring

/-- Ordinary full-probability read of the same terminal limit. -/
theorem ambient_point_observation_limit (hB : Martingale B F P) (hBc : ∀ ω, Continuous (B · ω))
    {g v : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    (hgm : Measurable fun p : Ω × ℝ => g p.1 p.2)
    (hvm : Measurable fun p : Ω × ℝ => v p.1 p.2)
    (hvi : ∀ᵐ ω ∂P, IntegrableOn (v ω) (Ioi 0))
    {τ : ℕ → Ω → ℝ≥0∞} {ρ σ : Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime F (τ n)) (hρ : IsStoppingTime F ρ) (hσ : IsStoppingTime F σ)
    (hmono : Monotone τ) (hle : ∀ n, τ n ≤ ρ) (hρσ : ρ ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (ρ ω)))
    (hX : ∀ n, IsSqMart F P (stoppedProcess B (τ n)) (clockA (τ n)))
    (hY : IsSqMart F P (stoppedProcess B ρ) (clockA ρ))
    (hZ : IsSqMart F P (stoppedProcess B σ) (clockA σ))
    (hzg : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below σ ω ∩ Ioi 0)),
      u ∉ below ρ ω → g ω u = 0)
    (hzv : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below σ ω ∩ Ioi 0)),
      u ∉ below ρ ω → v ω u = 0)
    {m : ℝ} {M : ℕ → Ω → ℝ} {A : Set Ω} {d : Ω → ℝ}
    (hprotected : ∀ n, TendstoInMeasure P (predSum (stoppedProcess B (τ n)) g) atTop
      (fun ω => M n ω-m+∫ u in below (τ n) ω ∩ Ioi 0,v ω u))
    (hactive : ∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => M n ω) atTop (𝓝 (d ω)))
    (hlost : ∀ᵐ ω ∂P, ω ∉ A → Tendsto (fun n => M n ω) atTop (𝓝 0)) :
    TendstoInMeasure P (predSum (stoppedProcess B σ) g) atTop
      (fun ω => A.indicator d ω-m+∫ u in below σ ω ∩ Ioi 0,v ω u) :=
  ambient_point_observation_limit_of_ac (Q:=P) Measure.AbsolutelyContinuous.rfl hB hBc hg hgm hvm hvi
    hτ hρ hσ hmono hle hρσ hlim hX hY hZ hzg hzv hprotected hactive hlost

end IGBlueprint.Lib.N4_1
