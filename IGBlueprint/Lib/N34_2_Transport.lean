import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N33_2_WeakHarmonic
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N4_7
import IGBlueprint.DiskMean

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- Transport of a function on the disk along `F`, extended by zero. -/
def carryTest (F : ℂ → ℂ) (v : ℂ → ℝ) : ℂ → ℝ :=
  (F '' D).indicator fun z => v (Function.invFunOn F D z)

/-- Transport of a density on the disk along `F`, extended by zero. -/
def pushDensity (F : ℂ → ℂ) (φ : ℂ → ℝ) : ℂ → ℝ :=
  (F '' D).indicator fun z =>
    ‖deriv (Function.invFunOn F D) z‖ ^ 2 * φ (Function.invFunOn F D z)

theorem points_dWin : points dWin = D := by
  show interior D = D
  exact (show IsOpen D from Metric.isOpen_ball).interior_eq

theorem tsupport_negLap_subset (f : ℂ → ℝ) : tsupport (negLap f) ⊆ tsupport f := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
  by_contra h
  have h0 : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 h
  have h1 : ∀ v : ℂ, d2 f v z = 0 := by
    intro v
    have h2 : (fun w => fderiv ℝ f w v) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      refine (h0.fderiv (𝕜 := ℝ)).mono fun w hw => ?_
      show fderiv ℝ f w v = 0
      rw [hw]
      simp
    unfold d2
    rw [h2.fderiv_eq]
    simp
  exact hz (by simp [negLap, h1])

theorem energy_univ_eq {U : Set ℂ} {f : ℂ → ℝ} (hf : tsupport f ⊆ U) :
    energy univ f = energy U f := by
  unfold energy QuantumZipper.dirichletEnergyOn
  rw [Measure.restrict_univ, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hz (hf h))]
  simp

theorem dirPair_univ_eq {U : Set ℂ} {f g : ℂ → ℝ} (hf : tsupport f ⊆ U) (hg : tsupport g ⊆ U) :
    dirPair univ f g = dirPair U f g := by
  unfold dirPair
  rw [energy_univ_eq hf, energy_univ_eq hg,
    energy_univ_eq (f := f + g) ((tsupport_add f g).trans (union_subset hf hg))]

/-- The plane tests obtained by transporting disk tests along a conformal map of the disk. -/
theorem transport_tests {F : ℂ → ℂ} {U : Window} (hF : IsConformalBijection F D (points U))
    {n r : ℕ} (v : Fin n → Test dWin) (φ : Fin r → Test dWin) :
    ∃ (w : Fin n → PlaneTest) (ξ : Fin n → PlaneTest) (ψ : Fin r → PlaneTest),
      (∀ k, (w k : ℂ → ℝ) = carryTest F (v k)) ∧
      (∀ k, (ξ k : ℂ → ℝ) = pushDensity F (negLap (v k))) ∧
      (∀ l, (ψ l : ℂ → ℝ) = pushDensity F (φ l)) ∧
      (∀ k, ξ k = dirTest (w k)) ∧
      (∀ k, tsupport (w k : ℂ → ℝ) ⊆ F '' tsupport (v k : ℂ → ℝ)) ∧
      (∀ k, tsupport (ξ k : ℂ → ℝ) ⊆ F '' tsupport (v k : ℂ → ℝ)) ∧
      (∀ l, tsupport (ψ l : ℂ → ℝ) ⊆ F '' tsupport (φ l : ℂ → ℝ)) ∧
      (∀ i k, dirPair univ (w i) (w k) = dirPair (points dWin) (v i) (v k)) ∧
      (∀ k, mass (ξ k) = 0) ∧
      (∀ l, mass (ψ l) = mass (φ l)) ∧
      (∀ g : ℂ → ℝ, ContinuousOn g D → ∀ (h : PlaneField) (l : Fin r),
        pullAdd dWin F g h (φ l) = h (ψ l) + ∫ z, g z * φ l z) ∧
      (∀ g : ℂ → ℝ, ContinuousOn g D → ∀ (h : PlaneField) (k : Fin n),
        pullAdd dWin F g h (dirTest (v k)) = h (ξ k) + ∫ z, g z * dirTest (v k) z) ∧
      (∀ k l, (∫ z, w k z * ψ l z) = ∫ z, v k z * φ l z) := by
  have hDo : IsOpen D := Metric.isOpen_ball
  have hpD := points_dWin
  have hFd : DifferentiableOn ℂ F D := hF.1
  have hFi : InjOn F D := hF.2.injOn
  have himg : F '' D = points U := hF.2.image_eq
  have hF' : IsConformalBijection F (points dWin) (points U) := by rwa [hpD]
  obtain ⟨P, hPv, hPm, hPp⟩ := IGBlueprint.Lib.PlaneTurn.pullAdd_formula_with_testValues
    (U := (⊤ : Window)) (V := dWin) (f := F) (by rwa [hpD]) (by rwa [hpD])
    (fun _ _ => mem_univ _)
  have hPv' : ∀ (χ : Test dWin), (P χ : ℂ → ℝ) = pushDensity F χ := fun χ => by
    funext y
    rw [hPv]
    unfold pushDensity
    rw [hpD]
  -- the inverse map and the transported tests
  set G : ℂ → ℂ := Function.invFunOn F D with hG
  have hGl : ∀ z ∈ D, G (F z) = z := fun z hz => hFi.leftInvOn_invFunOn hz
  have hGd : DifferentiableOn ℂ G (points U) := by
    have h := SmallGammaGeodesics.CC.differentiableOn_leftInv hDo hFd hFi hGl
    rwa [himg] at h
  have hGm : MapsTo G (points U) D := hF.2.surjOn.mapsTo_invFunOn
  have hGr : ∀ y ∈ points U, F (G y) = y := fun y hy => hF.2.surjOn.rightInvOn_invFunOn hy
  have hGc : IsConformalBijection G (points U) (points dWin) := by
    rw [hpD]
    refine ⟨hGd, ⟨hGm, fun a ha b hb h => ?_, fun z hz => ⟨F z, hF.2.mapsTo hz, hGl z hz⟩⟩⟩
    rw [← hGr a ha, ← hGr b hb, h]
  let wU : Fin n → Test U := fun k => IGBlueprint.Lib.N24_1.confCompTest hGc (v k)
  have hUle : U ≤ (⊤ : Window) := le_top
  let w : Fin n → PlaneTest := fun k => asTest ⊤ (wU k)
  have hwv : ∀ k, (w k : ℂ → ℝ) = (wU k : ℂ → ℝ) := fun k =>
    funext fun z => N4_7.asTest_apply hUle _ z
  have hwc : ∀ k, (w k : ℂ → ℝ) = carryTest F (v k) := by
    intro k
    rw [hwv]
    funext y
    unfold carryTest
    by_cases hy : y ∈ points U
    · rw [indicator_of_mem (himg.symm ▸ hy)]
      exact IGBlueprint.Lib.N24_1.confCompTest_apply_of_mem hGc (v k) hy
    · rw [indicator_of_notMem (himg.symm ▸ hy)]
      exact image_eq_zero_of_notMem_tsupport fun h => hy ((wU k).tsupport_subset h)
  have hback : ∀ k, IGBlueprint.Lib.N24_1.confCompTest hF' (wU k) = v k := by
    intro k
    ext z
    by_cases hz : z ∈ points dWin
    · rw [IGBlueprint.Lib.N24_1.confCompTest_apply_of_mem hF' _ hz]
      have hzD : z ∈ D := hpD ▸ hz
      have hFz : F z ∈ points U := hF.2.mapsTo hzD
      change IGBlueprint.Lib.N24_1.confCompTest hGc (v k) (F z) = v k z
      rw [IGBlueprint.Lib.N24_1.confCompTest_apply_of_mem hGc (v k) hFz, hGl z hzD]
    · rw [image_eq_zero_of_notMem_tsupport
          (fun h => hz ((IGBlueprint.Lib.N24_1.confCompTest hF' (wU k)).tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (fun h => hz ((v k).tsupport_subset h))]
  have hpush_eq : ∀ (χ : Test dWin) (y : ℂ), P χ y = confPushTest hF' χ y := by
    intro χ y
    rw [hPv, show F '' points dWin = points U by rw [hpD, himg]]
    rfl
  have hξw : ∀ k, P (dirTest (v k)) = dirTest (w k) := by
    intro k
    have h1 : confPushTest hF' (dirTest (v k)) = dirTest (wU k) := by
      have := IGBlueprint.Lib.N24_1.confPushTest_dirTest hF' (wU k)
      rwa [hback k] at this
    ext y
    rw [hpush_eq, h1, IGBlueprint.Lib.N24_1.dirTest_apply, IGBlueprint.Lib.N24_1.dirTest_apply, hwv]
  have hξv : ∀ k, (P (dirTest (v k)) : ℂ → ℝ) = pushDensity F (negLap (v k)) := by
    intro k
    rw [hPv']
    congr 1
    funext z
    exact IGBlueprint.Lib.N24_1.dirTest_apply (v k) z
  have hws : ∀ k, tsupport (w k : ℂ → ℝ) ⊆ F '' tsupport (v k : ℂ → ℝ) := by
    intro k y hy
    rw [hwv] at hy
    have h := IGBlueprint.Lib.N24_1.confCompTest_tsupport hGc (v k) Subset.rfl hy
    exact ⟨G y, h.2, hGr y h.1⟩
  have hpush : ∀ χ : ℂ → ℝ, HasCompactSupport χ → tsupport χ ⊆ D →
      tsupport (pushDensity F χ) ⊆ F '' tsupport χ := by
    intro χ hχ hχD
    have hK : IsCompact (F '' tsupport χ) := hχ.image_of_continuousOn (hFd.continuousOn.mono hχD)
    refine closure_minimal (fun y hy => ?_) hK.isClosed
    have hyU : y ∈ F '' D := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    obtain ⟨z, hz, rfl⟩ := hyU
    refine ⟨z, subset_tsupport _ fun h0 => hy ?_, rfl⟩
    unfold pushDensity
    rw [indicator_of_mem (mem_image_of_mem F hz)]
    change _ * χ (G (F z)) = 0
    rw [hGl z hz, h0, mul_zero]
  have hξs : ∀ k, tsupport (P (dirTest (v k)) : ℂ → ℝ) ⊆ F '' tsupport (v k : ℂ → ℝ) := by
    intro k
    rw [hξv]
    have hs := tsupport_negLap_subset (v k : ℂ → ℝ)
    have hc : HasCompactSupport (negLap (v k)) :=
      (v k).hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hs
    exact (hpush _ hc (hs.trans (hpD ▸ (v k).tsupport_subset))).trans (image_mono hs)
  have hψs : ∀ l, tsupport (P (φ l) : ℂ → ℝ) ⊆ F '' tsupport (φ l : ℂ → ℝ) := by
    intro l
    rw [hPv']
    exact hpush _ (φ l).hasCompactSupport (hpD ▸ (φ l).tsupport_subset)
  have hdp : ∀ i k, dirPair univ (w i) (w k) = dirPair (points dWin) (v i) (v k) := by
    intro i k
    rw [hwv, hwv, dirPair_univ_eq (wU i).tsupport_subset (wU k).tsupport_subset]
    exact IGBlueprint.Lib.N24_1.dirPair_confCompTest hGc (v i) (v k)
  have hξm : ∀ k, mass (P (dirTest (v k))) = 0 := by
    intro k
    rw [hPm]
    have h1 : Harmonic (points dWin) (fun _ => (1 : ℝ)) :=
      fun z _ => InnerProductSpace.harmonicAt_const 1
    have h2 := IGBlueprint.Lib.N33_2.integral_harmonic_dirTest h1 (v k)
    rw [N25_2.regular_apply (W := dWin) (f := fun _ => (1 : ℝ))
      (locallyIntegrableOn_const (1 : ℝ))] at h2
    simpa [mass] using h2
  have hwψ : ∀ k l, (∫ z, w k z * P (φ l) z) = ∫ z, v k z * φ l z := by
    intro k l
    simp only [hpush_eq]
    rw [integral_mul_confPushTest hF' (φ l) (fun y => w k y)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ D
    · have hFz : F z ∈ points U := hF.2.mapsTo hz
      have e : w k (F z) = v k z := by
        rw [hwv]
        change IGBlueprint.Lib.N24_1.confCompTest hGc (v k) (F z) = v k z
        rw [IGBlueprint.Lib.N24_1.confCompTest_apply_of_mem hGc (v k) hFz, hGl z hz]
      simp only [e]
    · have e : φ l z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hz (hpD ▸ (φ l).tsupport_subset h)
      simp only [e, mul_zero]
  refine ⟨w, fun k => P (dirTest (v k)), fun l => P (φ l), hwc, hξv, fun l => hPv' (φ l), hξw,
    hws, hξs, hψs, hdp, hξm, fun l => hPm (φ l), ?_, ?_, hwψ⟩
  · intro g hg h l
    exact hPp g (by rwa [hpD]) h (φ l)
  · intro g hg h k
    exact hPp g (by rwa [hpD]) h (dirTest (v k))

/-- Passing to a restriction of the measure does not change a conditional expectation when the
larger σ-algebra has the same trace on the set. -/
theorem condExp_of_trace {Ω : Type*} {G₁ G₂ m0 : MeasurableSpace Ω} (h₁ : G₁ ≤ m0)
    (h₂ : G₂ ≤ m0) (h₁₂ : G₁ ≤ G₂) (ν : @Measure Ω m0) [IsFiniteMeasure ν] {C : Set Ω}
    (hC : MeasurableSet[G₁] C) (htr : ∀ s, MeasurableSet[G₂] s → MeasurableSet[G₁] (s ∩ C))
    {Y : Ω → ℂ} (hY : Integrable Y ν) :
    (ν.restrict C)[Y|G₂] =ᵐ[ν.restrict C] ν[Y|G₁] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq h₂ (hY.mono_measure Measure.restrict_le_self)
    (fun s _ _ => (integrable_condExp.mono_measure Measure.restrict_le_self).integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · rw [Measure.restrict_restrict (h₂ s hs), setIntegral_condExp h₁ hY (htr s hs)]
  · exact (stronglyMeasurable_condExp.mono h₁₂).aestronglyMeasurable

end IGBlueprint.Lib.N34_2
