import IGBlueprint.Lib.N21_1DiskPointIntegrand
import IGBlueprint.Lib.N21_1DiskBumpMean
import IGBlueprint.Lib.N21_1DiskSurvivorCont

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Avg
open InteractingSLE.GFF (bumpTest bumpMass)

/-- On a protected surviving ball, the disk-test predictable sum is
exactly the negative point sum times the deterministic bump mass. -/
theorem disk_bump_predSum_eq {Ω : Type} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0}
    {N : ℕ} (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) {ω : Ω}
    (hg : radialValidityEvent N (X ω)) (hv : (X ω).valid) {T : ℝ≥0} (hT : (T:ℝ≥0∞)<(X ω).life)
    (hσ : σ ω=T) {z : ℂ} {δ : ℝ} (hδ : 0<δ) (hBD : closedBall z δ⊆(dWin:Set ℂ))
    (hB : closedBall z δ⊆(X ω).dom T) (n : ℕ) :
    predSum (stoppedProcess B (fun ω => min (T:ℝ≥0∞) (X ω).life)) (diskIntegrand N X (bumpTest z hδ hBD)) n ω=
      -(δ^2*bumpMass)*predSum (stoppedProcess B (fun ω => (σ ω:ℝ≥0∞))) (diskPointIntegrand X σ z) n ω := by
  unfold predSum elemSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hstop (t : ℝ≥0) : stoppedProcess B (fun ω => min (T:ℝ≥0∞) (X ω).life) t ω=B (min t T) ω := by
    unfold stoppedProcess
    have he : min (T:ℝ≥0∞) (X ω).life = (T:ℝ≥0∞) := min_eq_left hT.le
    change B (min (t:WithTop ℝ≥0) (min (T:ℝ≥0∞) (X ω).life : ℝ≥0∞)).untopA ω = _
    rw [he]
    change B (min (t:WithTop ℝ≥0) (T:WithTop ℝ≥0)).untopA ω = _
    rw [← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  have hstop' (t : ℝ≥0) : stoppedProcess B (fun ω => (σ ω:ℝ≥0∞)) t ω=B (min t T) ω := by
    unfold stoppedProcess
    change B (min (t:WithTop ℝ≥0) (σ ω:WithTop ℝ≥0)).untopA ω = _
    rw [hσ,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe]
  rw [hstop,hstop,hstop',hstop']
  by_cases ht : T≤gridT n i
  · rw [min_eq_right ht,min_eq_right (ht.trans (gridT_mono n (Nat.le_succ i))),sub_self,mul_zero,mul_zero,mul_zero]
  · have hlt := lt_of_not_ge ht
    have hcoef : coef (diskIntegrand N X (bumpTest z hδ hBD)) n i ω=-(δ^2*bumpMass)*coef (diskPointIntegrand X σ z) n i ω := by
      unfold coef avgB
      have he : (∫ u in grid n (i-1)..grid n i,diskIntegrand N X (bumpTest z hδ hBD) ω u)=
          ∫ u in grid n (i-1)..grid n i,-(δ^2*bumpMass)*diskPointIntegrand X σ z ω u := by
        rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1)),intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1))]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        have hu0 : 0<u := (grid_nonneg n (i-1)).trans_lt hu.1
        have huT : u<(T:ℝ) := hu.2.trans_lt (by exact_mod_cast hlt)
        have ht' : u.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 huT.le
        have hz' : z∈(X ω).dom u.toNNReal := radial_dom_subset_before ht' (hB (Metric.mem_closedBall_self hδ.le))
        have hsub : (X ω).dom u.toNNReal⊆(X ω).residual u.toNNReal := by
          change radialDomain (X ω).W u.toNNReal⊆D\(X ω).trace u.toNNReal
          rw [(hv.2 _ ((ENNReal.coe_le_coe.2 ht').trans_lt hT)).2.2.2.2.2]
          exact connectedComponentIn_subset _ _
        have hb' : closedBall z δ⊆(X ω).residual u.toNNReal := (hB.trans (radial_dom_subset_before ht')).trans hsub
        have huLive : ENNReal.ofReal u<(X ω).life := (ENNReal.coe_le_coe.2 ht').trans_lt hT
        change diskIntegrand N X (bumpTest z hδ hBD) ω u = -(δ^2*bumpMass)*diskPointIntegrand X σ z ω u
        rw [diskIntegrand_eq (hc ω).1 hg huLive,radial_poisson_bump (hc ω).1 hv huLive hδ hBD hb',
          diskPointIntegrand_eq (σ := σ) z hc ⟨hu0,by rwa [hσ]⟩ hz']
        ring
      rw [he,intervalIntegral.integral_const_mul]
      ring
    rw [hcoef]
    ring

end IGBlueprint.Lib.N21_1Pair
