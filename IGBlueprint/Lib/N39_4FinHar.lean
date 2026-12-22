import IGBlueprint.Lib.N39_3FinOp
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N26_1FinPlate

/-!
# Node 39.4: the harmonic part of the field as a Gaussian family

`har_iso`: if the zero boundary field `h` on `U` is `Z + K` on `W`, with a zero boundary field `Z` and a harmonic `K`, then `K φ` is the variable of the
vector `P (rz φ)`, where `P` projects to the vectors orthogonal to the tests of `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N39_3Fin

variable {U W : Window}

theorem as_val (hW : W ≤ U) (φ : Test W) (z : ℂ) : asTest U φ z = φ z := by
  rw [N2_3R.asTest_eq hW]
  simp [N2_3R.incl, TestFunction.monoCLM_apply, show W ≤ U from hW]

theorem as_sub (hW : W ≤ U) (φ ψ : Test W) : asTest U (φ - ψ : Test W) = asTest U φ - asTest U ψ := by
  rw [N2_3R.asTest_eq hW, N2_3R.asTest_eq hW, N2_3R.asTest_eq hW, map_sub]

theorem har_iso (hU : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) (hW : W ≤ U) (hnW : (points W).Nonempty) {Z K : Fld U → Fld W}
    (hZ : IsZeroBoundaryGFF W Z (gffLaw U 0)) (hK : ∀ᵐ T ∂gffLaw U 0, HarmonicDist (K T) (points W))
    (hs : ∀ T, restrictField W T = Z T + K T) (φ : Test W) :
    (fun T => K T φ) =ᵐ[gffLaw U 0] Iso (adm_bdd hU) hne ((sub hW)ᗮ.starProjection (rz (asTest U φ))) := by
  have hA := adm_bdd hU
  have hAW : ZBAdmissible W := InteractingSLE.GFF.zbAdmissible_mono hW hA
  have := prob_zero hA
  set P := gffLaw U 0
  obtain ⟨j, hj, hjr⟩ := exists_inc hW hA hnW
  have hjφ : ∀ ψ : Test W, j (rz ψ) = (sub hW).starProjection (rz (asTest U ψ)) := fun ψ => hjr ψ _ (as_val hW ψ)
  -- the variables of `Z`
  have hZ2 : ∀ ψ : Test W, MemLp (fun T => Z T ψ) 2 P := fun ψ => (hZ.process.gaussian.hasGaussianLaw_eval ψ).memLp_two
  have hZn : ∀ ψ : Test W, ‖(hZ2 ψ).toLp _‖ ^ 2 = ‖rz ψ‖ ^ 2 := fun ψ => by
    have h1 : ‖(rz ψ : EH W)‖ ^ 2 = greenCov (points W) ψ ψ := by rw [cov_eq hAW, real_inner_self_eq_norm_sq]
    rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine Eq.trans ?_ (InteractingSLE.Sobolev.integral_sq_eq_zeroGFFTestCov hZ ψ)
    refine integral_congr_ae ?_
    filter_upwards [(hZ2 ψ).coeFn_toLp] with T hT
    rw [hT, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  -- on the tests with a potential, `h = Z`
  have h1 : ∀ f : zsSub (W : Set ℂ), (hZ2 (cmTestOn f)).toLp _ = Iso hA hne (j (gradLin W f)) := by
    intro f
    refine Lp.ext ?_
    have e1 : j (gradLin W f) = rz (asTest U (cmTestOn f)) := by
      have h2 : rz (cmTestOn f) = gradLin W f := rz_cm hAW f
      rw [← h2, hjφ]
      refine Submodule.starProjection_eq_self_iff.2 ?_
      have h3 : asTest U (cmTestOn f : Test W) = cmTestOn (inc hW f) := TestFunction.ext fun z => as_val hW _ z
      rw [h3, rz_cm hA]
      exact inc_mem hW f
    rw [e1]
    filter_upwards [(hZ2 (cmTestOn f)).coeFn_toLp, iso_rz hA hne (asTest U (cmTestOn f)), hK] with T h2 h3 ⟨g, hg, hgT⟩
    rw [h2, h3]
    have h4 : K T (cmTestOn f) = 0 := by
      rw [hgT _ (cmTestOn f).tsupport_subset]
      exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic W.isOpen hg (zsTest f.2) f.2.2.2
    have h5 := congrArg (fun S : Fld W => S (cmTestOn f)) (hs T)
    change restrictField W T (cmTestOn f) = Z T (cmTestOn f) + K T (cmTestOn f) at h5
    rw [h4, add_zero, N2_3R.restrictField_apply hW] at h5
    exact h5.symm
  -- hence everywhere
  have h2 : (hZ2 φ).toLp _ = Iso hA hne (j (rz φ)) := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.1 (denseRange_gradLin W (rz φ)) (ε / 2) (by positivity)
    have h3 : dist ((hZ2 φ).toLp _) ((hZ2 (cmTestOn f)).toLp _) = dist (rz φ) (gradLin W f) := by
      have e2 : (hZ2 φ).toLp _ - (hZ2 (cmTestOn f)).toLp _ = (hZ2 (φ - cmTestOn f)).toLp _ := by
        rw [← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun T => (map_sub (Z T) φ (cmTestOn f)).symm)
      have e3 : (rz φ : EH W) - gradLin W f = rz (φ - cmTestOn f) := by
        rw [← rz_cm hAW f]
        exact (map_sub (rzL hAW hnW) φ (cmTestOn f)).symm
      rw [dist_eq_norm, dist_eq_norm, e2, e3]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hZn _)
    have h4 : dist (Iso hA hne (j (gradLin W f))) (Iso hA hne (j (rz φ))) = dist (gradLin W f) (rz φ) := by
      rw [(Iso hA hne).dist_map, j.dist_map]
    refine (dist_triangle _ ((hZ2 (cmTestOn f)).toLp _) _).trans ?_
    rw [h3, h1, h4, dist_comm (gradLin W f)]
    linarith
  have h3 : Iso hA hne ((sub hW)ᗮ.starProjection (rz (asTest U φ))) = Iso hA hne (rz (asTest U φ)) - Iso hA hne (j (rz φ)) := by
    rw [hjφ, ← map_sub]
    congr 1
    exact eq_sub_of_add_eq' (Submodule.starProjection_add_starProjection_orthogonal (K := sub hW) _)
  rw [h3, ← h2]
  filter_upwards [Lp.coeFn_sub (Iso hA hne (rz (asTest U φ))) ((hZ2 φ).toLp _), iso_rz hA hne (asTest U φ), (hZ2 φ).coeFn_toLp] with T e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3]
  have h5 := congrArg (fun S : Fld W => S φ) (hs T)
  change restrictField W T φ = Z T φ + K T φ at h5
  rw [N2_3R.restrictField_apply hW] at h5
  linarith

end IGBlueprint.Lib.N39_4Fin
