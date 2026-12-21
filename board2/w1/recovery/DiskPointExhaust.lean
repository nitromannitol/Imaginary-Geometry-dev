import IGBlueprint.Lib.N21_1DiskPointIdentify

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Ito
open IGBlueprint.Lib.N2_2Ito
open InteractingSLE.GFF (bumpTest bumpMass)

/-- Countably many compact localizations exhaust every surviving ball at
 a strictly live deterministic clock. -/
theorem ae_disk_bump_survivor {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω,Continuous (B · ω))
    (hB0 : ∀ ω,B 0 ω=0)
    (hnull : ∀ t (N : Set Ω),MeasurableSet N → P N=0 → MeasurableSet[F t] N)
    {X : Ω → Radial} (hX : Measurable X) (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {q b C : ℝ} (hq : 0<q) (a : CircleWord) {G : Set Ω} (hG : MeasurableSet[F 0] G)
    (hGa : ∀ᵐ ω ∂P,ω∈G) (hSol : ∀ ω ∈ G,(X ω).solves q (b/Real.sqrt q) a (B · ω))
    (hCert : ∀ᵐ ω ∂P,radialValidityEvent a.data.length (X ω))
    {T : ℝ≥0} {z : ℂ} {δ : ℝ} (hδ : 0<δ) (hBD : closedBall z δ⊆(dWin:Set ℂ))
    {J : Ω → ℝ} (hJ : TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X (bumpTest z hδ hBD))) atTop J) :
    ∀ᵐ ω ∂P,(T:ℝ≥0∞)<(X ω).life → closedBall z δ⊆(X ω).dom T →
      J ω= -(δ^2*bumpMass)*((X ω).survivorMean a q b C T z-a.harmonic q C z) := by
  letI : IsProbabilityMeasure P := hB.isProbabilityMeasure'
  have hz : z∈D := points_diskWin ▸ hBD (mem_closedBall_self hδ.le)
  have hzn : ‖z‖<1 := mem_ball_zero_iff.1 hz
  have hL (ρ : ℚ) (n : ℕ) : ∀ᵐ ω ∂P, (ρ:ℝ)<1 → ‖z‖≤(ρ:ℝ) →
      (T:ℝ≥0∞)<(X ω).life → diskPointClock G a q b X B z ρ n T ω=T →
      closedBall z δ⊆(X ω).dom T → ω∈G →
      J ω= -(δ^2*bumpMass)*((X ω).survivorMean a q b C T z-a.harmonic q C z) := by
    by_cases hρ : (ρ:ℝ)<1
    · by_cases hr : ‖z‖≤(ρ:ℝ)
      · have hp := diskPoint_local_limit (C := C) hB hBc hB0 hnull hX had hc hq a hG hSol hz hρ hr (Nat.cast_nonneg n) T
        have he := ae_disk_bump_limit_eq hc hδ hBD hJ hp
        filter_upwards [he,hCert] with ω he hg _ _ ht hs hb hgood
        simpa only [if_pos hgood,hs] using he hg ht hs hb
      · exact ae_of_all _ fun _ _ h => (hr h).elim
    · exact ae_of_all _ fun _ h => (hρ h).elim
  have hAll := ae_all_iff.2 (fun ρ : ℚ => ae_all_iff.2 (hL ρ))
  filter_upwards [hAll,hGa] with ω hall hg ht hb
  have hzT := hb (mem_closedBall_self hδ.le)
  have hrT : ‖(X ω).g T z‖<1 := mem_ball_zero_iff.1 (radialMap_mem hzT)
  obtain ⟨ρ,hρ,hρ1⟩ := exists_rat_btwn (max_lt hzn hrT)
  obtain ⟨L,hL⟩ := ((isCompact_Icc (a := (0:ℝ≥0)) (b := T)).image_of_continuousOn (hBc ω).abs.continuousOn).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (max L (∫ u in (0:ℝ)..T,‖diskCoordDensity a q b (X ω) z u‖))
  have hs : diskPointClock G a q b X B z ρ n T ω=T := by
    simp only [diskPointClock,if_pos hg]
    apply diskPointStop_eq_horizon hq (hSol ω hg) ht hzT ((le_max_right _ _).trans hρ.le) ((le_max_right _ _).trans hn.le)
    intro t hT
    exact (hL (mem_image_of_mem _ ⟨zero_le, hT⟩)).trans ((le_max_left _ _).trans hn.le)
  exact hall ρ n hρ1 ((le_max_left _ _).trans hρ.le) ht hs hb hg

end IGBlueprint.Lib.N21_1Pair
