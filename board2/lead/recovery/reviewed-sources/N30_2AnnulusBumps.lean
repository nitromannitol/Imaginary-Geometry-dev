import IGBlueprint.Lib.N30_2AnnulusEnergy
import InteractingSLE.GFF.LocalSets.PointVariance

/-! Normalized smooth compact probability bumps supported on disjoint
shrinking annuli. Averaging these gives test densities whose weighted
radial L² norm tends to zero without any curve regularity input. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open QuantumZipper LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N30_2AnnulusBumps

/-- A separated bump of radius `r/4` centered at `z+r` lies strictly
between distances `r/2` and `2r` from the seed. -/
theorem bump_annulus_subset {z : ℂ} {r : ℝ} (hr : 0 < r) :
    closedBall (z+(r:ℂ)) (r/4) ⊆ {w : ℂ | ‖w-z‖ ∈ Ioo (r/2) (2*r)} := by
  intro w hw
  have h1 : ‖w-(z+(r:ℂ))‖ ≤ r/4 := by rwa [mem_closedBall,dist_eq_norm] at hw
  have h2 : ‖z+(r:ℂ)-z‖ = r := by rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hupper : ‖w-z‖ ≤ ‖w-(z+(r:ℂ))‖+‖z+(r:ℂ)-z‖ := by
    rw [show w-z = (w-(z+(r:ℂ)))+(z+(r:ℂ)-z) by ring]
    exact norm_add_le _ _
  have hlower : ‖z+(r:ℂ)-z‖ ≤ ‖z+(r:ℂ)-w‖+‖w-z‖ := by
    rw [show z+(r:ℂ)-z = (z+(r:ℂ)-w)+(w-z) by ring]
    exact norm_add_le _ _
  rw [norm_sub_rev (z+(r:ℂ)) w] at hlower
  change r/2 < ‖w-z‖ ∧ ‖w-z‖ < 2*r
  constructor <;> linarith

/-- The actual normalized test in this annulus has unit mass. -/
def annulusBump {U : TopologicalSpace.Opens ℂ} (z : ℂ) (r : ℝ) (hr : 0 < r) (hB : closedBall z (2*r) ⊆ U) : TestOn U :=
  ((r/4)^2*bumpMass)⁻¹ • bumpTest (z+(r:ℂ)) (show 0 < r/4 by positivity)
    (fun w hw => hB (by rw [mem_closedBall,dist_eq_norm]; exact (bump_annulus_subset hr hw).2.le))

theorem annulusBump_nonneg {U : TopologicalSpace.Opens ℂ} (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hB : closedBall z (2*r) ⊆ U) (w : ℂ) : 0 ≤ annulusBump z r hr hB w := by
  change 0 ≤ ((r/4)^2*bumpMass)⁻¹ * bumpFun (z+(r:ℂ)) (r/4) w
  exact mul_nonneg (by positivity [bumpMass_pos]) (bumpFun_nonneg _ _ _)

theorem integral_annulusBump {U : TopologicalSpace.Opens ℂ} (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hB : closedBall z (2*r) ⊆ U) : ∫ w, annulusBump z r hr hB w = 1 := by
  change (∫ w, ((r/4)^2*bumpMass)⁻¹ * bumpFun (z+(r:ℂ)) (r/4) w) = 1
  rw [integral_const_mul,integral_bumpFun (show 0 < r/4 by positivity),inv_mul_cancel₀]
  positivity [bumpMass_pos]

theorem tsupport_annulusBump {U : TopologicalSpace.Opens ℂ} (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hB : closedBall z (2*r) ⊆ U) : tsupport (annulusBump z r hr hB : ℂ → ℝ) ⊆ {w : ℂ | ‖w-z‖ ∈ Ioo (r/2) (2*r)} := by
  change tsupport (fun w => ((r/4)^2*bumpMass)⁻¹ * bumpFun (z+(r:ℂ)) (r/4) w) ⊆ _
  exact (tsupport_smul_subset_right (fun _ : ℂ => ((r/4)^2*bumpMass)⁻¹) (bumpFun (z+(r:ℂ)) (r/4))).trans
    ((tsupport_bumpFun_subset (show 0 < r/4 by positivity)).trans (bump_annulus_subset hr))

/-- A single normalized separated bump has uniformly bounded weighted
radial square integral, independently of its scale. -/
theorem annulusBump_weighted_sq_le {U : TopologicalSpace.Opens ℂ} (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hB : closedBall z (2*r) ⊆ U) :
    ∫ w, (annulusBump z r hr hB w*‖w-z‖)^2 ≤ 64*expNegInvGlue 1/bumpMass := by
  let φ := annulusBump z r hr hB
  let C := 64*expNegInvGlue 1/bumpMass
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)) bumpMass_pos.le
  have hφ (w : ℂ) : 0 ≤ φ w := annulusBump_nonneg z r hr hB w
  have hφb (w : ℂ) : φ w ≤ ((r/4)^2*bumpMass)⁻¹ * expNegInvGlue 1 := by
    change ((r/4)^2*bumpMass)⁻¹ * bumpFun (z+(r:ℂ)) (r/4) w ≤ _
    exact mul_le_mul_of_nonneg_left (bumpFun_le _ _ _) (by positivity [bumpMass_pos])
  have hcont : Continuous fun w => (φ w*‖w-z‖)^2 := (φ.continuous.mul (continuous_id.sub continuous_const).norm).pow 2
  have hK₀ : HasCompactSupport (fun w => φ w*‖w-z‖) := φ.hasCompactSupport.mul_right
  have hK : HasCompactSupport (fun w => (φ w*‖w-z‖)^2) :=
    hK₀.comp_left (g := fun t : ℝ => t^2) (by simp)
  have hpoint (w : ℂ) : (φ w*‖w-z‖)^2 ≤ C*φ w := by
    by_cases hw : φ w = 0
    · simp [hw]
    · have hs := tsupport_annulusBump z r hr hB (subset_tsupport _ hw)
      have hb : ‖w-z‖^2 ≤ (2*r)^2 := pow_le_pow_left₀ (norm_nonneg _) hs.2.le 2
      calc
        _ = φ w * (φ w*‖w-z‖^2) := by ring
        _ ≤ φ w * ((((r/4)^2*bumpMass)⁻¹ * expNegInvGlue 1)*(2*r)^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hφb w) hb (sq_nonneg _) (mul_nonneg (by positivity [bumpMass_pos]) (expNegInvGlue.nonneg _))) (hφ w)
        _ = C*φ w := by dsimp [C]; field_simp [hr.ne',bumpMass_pos.ne']; ring
  calc
    _ ≤ ∫ w, C*φ w := integral_mono (hcont.integrable_of_hasCompactSupport hK)
      ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _) hpoint
    _ = _ := by rw [integral_const_mul,integral_annulusBump,mul_one]

end IGBlueprint.Lib.N30_2AnnulusBumps
