import IGBlueprint.Lib.N21_1PairChartClockCut
import IGBlueprint.Lib.OneStrong

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.WinDet IGBlueprint.Lib.ChartPath IGBlueprint.Lib.SW

/-- Canonical clamped chart parameters depend only on the observed driver
up to the end of the window. -/
theorem chart_parameters_congr {w v : ℝ → ℝ} (hw : Continuous w) (hv : Continuous v)
    {ε y A : ℝ} (hε : 0<ε) (hεπ : ε<π) {T : ℝ} (hT : 0≤T)
    (he : EqOn w v (Icc 0 T)) :
    EqOn (Yp ε y w) (Yp ε y v) (Icc 0 T) ∧
    EqOn (Zp ε y w) (Zp ε y v) (Icc 0 T) ∧
    EqOn (Ap A ε y w) (Ap A ε y v) (Icc 0 T) ∧
    EqOn (Cp A ε y w) (Cp A ε y v) (Icc 0 T) ∧
    EqOn (up A ε y w) (up A ε y v) (Icc 0 T) := by
  have h0 := he (left_mem_Icc.2 hT)
  have hY : EqOn (Yp ε y w) (Yp ε y v) (Icc 0 T) := by
    exact OneStrong.pathSol_congr (admissible_one hε hεπ) (continuous_shift hw) (continuous_shift hv) hT
      (fun r hr => by rw [he hr,h0])
  have hZ : EqOn (Zp ε y w) (Zp ε y v) (Icc 0 T) := fun r hr => by simp only [Zp,hY hr]
  have hA : EqOn (Ap A ε y w) (Ap A ε y v) (Icc 0 T) := by
    intro r hr
    unfold Ap
    congr 3
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.1] at hs
    dsimp only
    rw [hZ ⟨hs.1,hs.2.trans hr.2⟩]
  have hC : EqOn (Cp A ε y w) (Cp A ε y v) (Icc 0 T) := by
    intro r hr
    unfold Cp
    rw [hZ (left_mem_Icc.2 hT)]
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.1] at hs
    dsimp only
    rw [hA ⟨hs.1,hs.2.trans hr.2⟩,hZ ⟨hs.1,hs.2.trans hr.2⟩]
  have hu : EqOn (up A ε y w) (up A ε y v) (Icc 0 T) := by
    intro r hr
    unfold up
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hr.1] at hs
    dsimp only
    rw [hA ⟨hs.1,hs.2.trans hr.2⟩,hZ ⟨hs.1,hs.2.trans hr.2⟩]
  exact ⟨hY,hZ,hA,hC,hu⟩

/-- The entire canonical chordal driver (frozen at the window end) is
unchanged when the original driver is continued differently after that end. -/
theorem chart_driver_congr {w v : ℝ → ℝ} (hw : Continuous w) (hv : Continuous v)
    {ε y A : ℝ} (hε : 0<ε) (hεπ : ε<π) (hA : 0<A) {T : ℝ} (hT : 0≤T)
    (he : EqOn w v (Icc 0 T)) :
    chD A ε y w T=chD A ε y v T := by
  obtain ⟨_,hZ,hAp,hCp,hu⟩ := chart_parameters_congr (A := A) (y := y) hw hv hε hεπ hT he
  let u := up A ε y w
  let u' := up A ε y v
  have huc : ContinuousOn u (Icc 0 T) := fun r hr => (hasDerivWithinAt_up hw hε hεπ hT hr).continuousWithinAt
  have hu'c : ContinuousOn u' (Icc 0 T) := fun r hr => (hasDerivWithinAt_up hv hε hεπ hT hr).continuousWithinAt
  have hum : StrictMonoOn u (Icc 0 T) := (up_strictMonoOn (A0 := A) (y0 := y) hw hε hεπ hA).mono Icc_subset_Ici_self
  have hu'm : StrictMonoOn u' (Icc 0 T) := (up_strictMonoOn (A0 := A) (y0 := y) hv hε hεπ hA).mono Icc_subset_Ici_self
  have heT : u T=u' T := hu (right_mem_Icc.2 hT)
  have hie : invClock u T=invClock u' T := by
    funext r
    by_cases hr : r<0
    · simp [invClock,hr]
    by_cases hrT : r≤u T
    · obtain ⟨hs,hs'⟩ := invClock_spec hT huc up_zero ⟨not_lt.1 hr,hrT⟩
      obtain ⟨ht,ht'⟩ := invClock_spec hT hu'c up_zero ⟨not_lt.1 hr,heT ▸ hrT⟩
      exact hu'm.injOn hs ht ((hu hs).symm.trans (hs'.trans ht'.symm))
    · simp only [invClock,hr,if_false,← heT,hrT]
  funext r
  let s := max 0 (min T (invClock u T r))
  have hs : s∈Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  change Ap A ε y w s * Zp ε y w s + Cp A ε y w s =
    Ap A ε y v (max 0 (min T (invClock u' T r))) * Zp ε y v (max 0 (min T (invClock u' T r))) +
    Cp A ε y v (max 0 (min T (invClock u' T r)))
  rw [← hie]
  exact congrArg₂ (· + ·) (congrArg₂ (· * ·) (hAp hs) (hZ hs)) (hCp hs)

end IGBlueprint.Lib.N21_1Pair
