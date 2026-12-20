import IGBlueprint.Lib.N21_3CrossRateBounds
import IGBlueprint.Lib.N21_3Mixed

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Koebe

theorem pair_mode_center_bounds {p : Seed} {x : PlanePair p} (he : x.1.admissible)
    {δ T K : ℝ} (hT : 0 ≤ T) (hδ0 : 0 ≤ δ) (hδ : δ<koebeCovConst*Real.exp (-T)) (hK : 0 ≤ K)
    {a : ℂ  →  ℝ} (hac : Continuous a) (hsupp : ∀ x,δ<‖x‖ → a x=0) (hrad : ∀ (c : Circle) (z : ℂ),a (c*z)=a z)
    (bR bI ψ : LQGMetric.TestOn puncPlane) (hre : ∀ z,bR z=a z*z.re) (him : ∀ z,bI z=a z*z.im)
    (hψ0 : ∀ z,0 ≤ ψ z) (hψ1 : ∫ z,ψ z=1) (hψs : ∀ z,δ<‖z‖ → ψ z=0) (hψr : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z)
    (hInit : |modeRe p a 0 x| ≤ K ∧ |modeIm p a 0 x| ≤ K ∧ planeVar x.1 0 bR ≤ K ∧ planeVar x.1 0 bI ≤ K ∧
      |planeCross x.1 0 bR ψ| ≤ K ∧ |planeCross x.1 0 bI ψ| ≤ K ∧ |planeVar x.1 0 ψ| ≤ K) :
    let c := ∫ z,a z*‖z‖^2
    let K' := K+firstIncr p T*|c|+Real.exp T*|c| *T+T
    (∀ u ∈ Icc 0 T,|modeRe p a u x| ≤ K' ∧ |planeVar x.1 u bR| ≤ K' ∧ |planeCross x.1 u bR ψ| ≤ K' ∧ |planeVar x.1 u ψ| ≤ K') ∧
    (∀ u ∈ Icc 0 T,|modeIm p a u x| ≤ K' ∧ |planeVar x.1 u bI| ≤ K' ∧ |planeCross x.1 u bI ψ| ≤ K' ∧ |planeVar x.1 u ψ| ≤ K') := by
  intro c K'
  have hD : 0 ≤ Real.exp T*|c| := by positivity
  have hL : 0 ≤ firstIncr p T*|c| := mul_nonneg (firstIncr_nonneg p T) (abs_nonneg _)
  have hDT : 0 ≤ Real.exp T*|c| *T := mul_nonneg hD hT
  have hRateR (u : ℝ) (hu : u ∈ Icc 0 T) := planeCross_center_sub_eq_re he hu.1 hu.2 hδ0 hδ hac hsupp hrad bR ψ hre hψ1 hψs hψr
  have hRateI (u : ℝ) (hu : u ∈ Icc 0 T) := planeCross_center_sub_eq_im he hu.1 hu.2 hδ0 hδ hac hsupp hrad bI ψ him hψ1 hψs hψr
  have hψB (u : ℝ) (hu : u ∈ Icc 0 T) : |planeVar x.1 u ψ| ≤ K+T := by
    rw [planeVar_center_sub he hu.1 hδ0 hδ hu.2 ψ hψ0 hψ1 hψs hψr]
    exact (abs_sub _ _).trans (add_le_add hInit.2.2.2.2.2.2 (by simpa [abs_of_nonneg hu.1] using hu.2))
  have hR (u : ℝ) (hu : u ∈ Icc 0 T) : |modeRe p a u x| ≤ K+firstIncr p T*|c| := by
    have h := abs_modeRe_sub_le he a hu.1 hu.2
    have hh := abs_add_le (modeRe p a 0 x) (modeRe p a u x-modeRe p a 0 x)
    rw [show modeRe p a 0 x+(modeRe p a u x-modeRe p a 0 x)=modeRe p a u x by ring] at hh
    exact hh.trans (add_le_add hInit.1 h)
  have hI (u : ℝ) (hu : u ∈ Icc 0 T) : |modeIm p a u x| ≤ K+firstIncr p T*|c| := by
    have h := abs_modeIm_sub_le he a hu.1 hu.2
    have hh := abs_add_le (modeIm p a 0 x) (modeIm p a u x-modeIm p a 0 x)
    rw [show modeIm p a 0 x+(modeIm p a u x-modeIm p a 0 x)=modeIm p a u x by ring] at hh
    exact hh.trans (add_le_add hInit.2.1 h)
  have hVR (u : ℝ) (hu : u ∈ Icc 0 T) : |planeVar x.1 u bR| ≤ K := by
    have h := (modeVar_sub_le_re he hu.1 hu.2 hδ0 hδ hac hsupp hrad bR hre).1
    have hn := planeVar_nonneg (reciprocalDisk_inv he u) (isClosed_trace_of_admissible he u) bR
      ((tsupport_modeTest_subset hsupp bR hre).trans (closedBall_subset_of_le he hδ hu.2))
    rw [abs_of_nonneg hn]
    linarith [h,hInit.2.2.1]
  have hVI (u : ℝ) (hu : u ∈ Icc 0 T) : |planeVar x.1 u bI| ≤ K := by
    have h := (modeVar_sub_le_im he hu.1 hu.2 hδ0 hδ hac hsupp hrad bI him).1
    have hn := planeVar_nonneg (reciprocalDisk_inv he u) (isClosed_trace_of_admissible he u) bI
      ((tsupport_modeTest_subset hsupp bI him).trans (closedBall_subset_of_le he hδ hu.2))
    rw [abs_of_nonneg hn]
    linarith [h,hInit.2.2.2.1]
  constructor
  · intro u hu
    have hc := centerCross_initial_bound he hT Real.abs_cos_le_one Real.continuous_cos hRateR hInit.2.2.2.2.1 hu
    exact ⟨(hR u hu).trans (by dsimp [K'];linarith),(hVR u hu).trans (by dsimp [K'];linarith),
      hc.trans (by dsimp [K'];linarith),(hψB u hu).trans (by dsimp [K'];linarith)⟩
  · intro u hu
    have hc := centerCross_initial_bound he hT Real.abs_sin_le_one Real.continuous_sin hRateI hInit.2.2.2.2.2.1 hu
    exact ⟨(hI u hu).trans (by dsimp [K'];linarith),(hVI u hu).trans (by dsimp [K'];linarith),
      hc.trans (by dsimp [K'];linarith),(hψB u hu).trans (by dsimp [K'];linarith)⟩

end IGBlueprint.Lib.N21_3
