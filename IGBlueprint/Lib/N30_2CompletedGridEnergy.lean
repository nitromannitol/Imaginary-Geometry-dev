import IGBlueprint.Lib.N30_2LocalGradient
import IGBlueprint.Lib.N30_2CompletedMultiplier

/-! Completed local gradient norms add over disjoint mesh cells and
agree with those of a cutoff multiplier wherever it is identically one.
Both facts are proved first on genuine smooth tests and then extended
by continuity to the energy completion. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CompletedGridEnergy

open N30_2LocalGradient N30_2CompletedMultiplier N30_2LocalEnergySpace N30_2MeshGrid N30_2PlanarSquare

/-- The gradient energy over a finite disjoint family of mesh cells
is bounded by the entire completed Dirichlet energy. -/
theorem sum_norm_localGrad_sq_le {U : TopologicalSpace.Opens ℂ} {a c l : ℝ} {N : ℕ}
    (hl : 0 < l) (S : Finset (Fin N × Fin N)) (v : gradClosure U (zeroSpace U)) :
    ∑ i ∈ S, ‖localGrad U (cell a c l i) v‖^2 ≤ ‖v‖^2 := by
  classical
  refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
  · exact isClosed_le (continuous_finsetSum S (fun i _ => ((localGrad U (cell a c l i)).continuous.norm).pow 2))
      (continuous_norm.pow 2)
  · simp_rw [localGrad_gradLin,norm_testGradOn_sq,norm_gradLin_sq,dirichletEnergyOn]
    rw [← Finset.mul_sum]
    have hpair : Set.Pairwise (↑S : Set (Fin N × Fin N)) (Disjoint on cell a c l) := by
      intro i hi j hj hij
      exact grid_pairwise_disjoint hl hij
    have hI : Integrable (fun z => ‖fderiv ℝ f.1 z‖^2) := by
      have h := (isDNSpace_on (U : Set ℂ) univ).energy _ f.2
      simpa only [integrableOn_univ] using h
    rw [← integral_biUnion_finset (s := cell a c l) (f := fun z => ‖fderiv ℝ f.1 z‖^2) S (fun i _ => measurableSet_meshSquare _ _ _) hpair (fun _ _ => hI.integrableOn),
      ← N30_2GridEnergy.derivative_sq_integral_eq f.2]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hI (ae_of_all _ fun _ => sq_nonneg _)) (by positivity)

/-- A smooth multiplier equal to one on a neighborhood preserves the
local completed gradient on the entire measured set. -/
theorem localGrad_mulGrad_eq {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l : ℝ} (hl : 0 < l) (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l)
    (hφone : ∫ z, φ z = 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    {P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hval : ∀ z, |ψ z| ≤ P)
    (hgrad : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) (hsupp : ∀ z ∉ meshSquare a c l, fderiv ℝ ψ z = 0)
    {K : Set ℂ} (hK : MeasurableSet K) (hone : ∀ z ∈ K, ψ =ᶠ[𝓝 z] fun _ => 1)
    (v : gradClosure U (zeroSpace U)) : localGrad U K (mulGrad U ψ hψ v) = localGrad U K v := by
  refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
  · exact isClosed_eq ((localGrad U K).continuous.comp (mulGrad U ψ hψ).continuous) (localGrad U K).continuous
  · rw [mulGrad_gradLin hU hl φ hφK hφone hψ hP hL hval hgrad hsupp,localGrad_gradLin,localGrad_gradLin]
    let g := testMul U ψ hψ f
    have hfM := memLp_gradVal ((isDNSpace_on U K).smooth _ f.2) ((isDNSpace_on U K).energy _ f.2)
    have hgM := memLp_gradVal ((isDNSpace_on U K).smooth _ g.2) ((isDNSpace_on U K).energy _ g.2)
    change gradFeat K g.1 = gradFeat K f.1
    rw [gradFeat,dif_pos hgM,gradFeat,dif_pos hfM]
    apply MemLp.toLp_congr
    have he : ∀ᵐ p ∂gradMeasure K, p.1 ∈ K := by
      apply (Measure.ae_prod_iff_ae_ae (hK.preimage measurable_fst)).2
      filter_upwards [ae_restrict_mem hK] with x hx
      exact Eventually.of_forall (fun _ => hx)
    filter_upwards [he] with p hp
    have hEq : g.1 =ᶠ[𝓝 p.1] f.1 := by
      filter_upwards [hone p.1 hp] with z hz
      change ψ z*f.1 z = f.1 z
      rw [hz,one_mul]
    unfold gradVal
    rw [hEq.fderiv_eq (𝕜 := ℝ)]

end IGBlueprint.Lib.N30_2CompletedGridEnergy
