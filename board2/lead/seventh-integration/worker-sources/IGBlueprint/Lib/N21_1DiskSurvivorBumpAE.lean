import IGBlueprint.Lib.N21_1DiskPointExhaust
import IGBlueprint.Lib.N21_1DiskCommonGeometry

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.GFF (bumpTest bumpMass coe_bumpTest integral_mul_bumpFun_of_harmonic)
open InteractingSLE.WangWu (ratPt)

/-- The common stopped distribution mean has the prescribed survivor bump
values at each deterministic clock. -/
theorem ae_diskCommon_bump {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ}
    {q b C : ℝ} (hq : 0<q) {a : CircleWord} (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    {J : DiskTest → Radial × ℝ≥0 → ℝ} {M : Radial × ℝ≥0 → DiskField}
    (hStop : ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt (hullFilt F P) P) (fun ω => (T ω:WithTop ℝ≥0)) →
      ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T ω)) ∧
        (∀ᵐ ω ∂P.restrict {ω | (T ω:ℝ≥0∞)<(X ω).life},M (X ω,T ω) φ=-J φ (X ω,T ω)))
    (T : ℝ≥0) (i : ℚ×ℚ×ℚ) :
    ∀ᵐ ω ∂P, (T:ℝ≥0∞)<(X ω).life → 0<(i.2.2:ℝ) →
      closedBall (ratPt i.1 i.2.1) i.2.2⊆(X ω).dom T →
      (M (X ω,T)+regular dWin (a.harmonic q C)) (diskRationalBump i)=
        (X ω).survivorMean a q b C T (ratPt i.1 i.2.1)*((i.2.2:ℝ)^2*bumpMass) := by
  letI : IsProbabilityMeasure P := hs.1
  let z := ratPt i.1 i.2.1
  let δ : ℝ := i.2.2
  by_cases hδ : 0<δ
  · by_cases hBD : closedBall z δ⊆(dWin:Set ℂ)
    · let φ := bumpTest z hδ hBD
      have hφ : diskRationalBump i=φ := dif_pos ⟨hδ,hBD⟩
      obtain ⟨B',hm,hBc,hB0,hB',he⟩ := QuantumZipper.RS.exists_good_version0 hs.2.2.1.1
      have hB := Ito.isFilteredBrownianReal_usualAugmentation (filteredBrownian_hull_version hs.2.2.1 hB' hm he)
      let G := (toMeasurable P {ω | ¬(X ω).solves q (b/Real.sqrt q) a (B' · ω)})ᶜ
      have hsol : ∀ᵐ ω ∂P,(X ω).solves q (b/Real.sqrt q) a (B' · ω) := by
        filter_upwards [hs.2.2.2.2,he] with ω hw hEq
        rw [show (B' · ω)=(B · ω) from funext hEq]
        exact hw
      have hGa : ∀ᵐ ω ∂P, ω ∈ G := by
        rw [ae_iff,show {ω | ω ∉ G}=toMeasurable P {ω | ¬(X ω).solves q (b/Real.sqrt q) a (B' · ω)} by ext ω; simp [G],measure_toMeasurable]
        exact ae_iff.1 hsol
      have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
      have hG : MeasurableSet[filt (hullFilt F P) P 0] G := by
        simpa only [compl_compl] using (Ito.measurableSet_usualAugmentation_of_null (𝓕 := hullFilt F P) hGm.compl (ae_iff.1 hGa) 0).compl
      have hgood (ω : Ω) (hw : ω∈G) : (X ω).solves q (b/Real.sqrt q) a (B' · ω) := by
        by_contra hn
        exact hw (subset_toMeasurable P _ hn)
      have had : Adapted (filt (hullFilt F P) P) (fun t ω => (X ω).past t) :=
        fun t => (hs.2.2.2.1 t).mono ((le_hullFilt F P t).trans (Ito.le_usualAugmentation _ _ t)) le_rfl
      have hCert := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
      obtain ⟨hJ,hM⟩ := hStop (fun _ => T) (isStoppingTime_const _ T) φ
      have hJ' : TendstoInMeasure P (predSum (stoppedProcess B' (fun ω => min (T:ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω,T)) := by
        apply hJ.congr_left
        intro n
        filter_upwards [he] with ω hω
        unfold predSum elemSum
        apply Finset.sum_congr rfl
        intro k hk
        simp only [stoppedProcess,hω]
      have hPoint := ae_disk_bump_survivor (C := C) hB hBc hB0
        (fun t N hN hn => Ito.measurableSet_usualAugmentation_of_null hN hn t) hs.2.1 had hc hq a hG hGa hgood hCert hδ hBD hJ'
      have hM' := (ae_restrict_iff' ((measurableSet_lt measurable_const (IGBlueprint.Lib.OneUnique.measurable_life.comp hs.2.1)))).1 hM
      filter_upwards [hPoint,hM'] with ω hp hm ht _ hb
      rw [hφ,ContinuousLinearMap.add_apply,hm ht,hp ht hb,
        IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrable_diskHarmonic a q C)]
      unfold φ
      have hBD' : closedBall z δ⊆D := points_diskWin ▸ hBD
      rw [coe_bumpTest,integral_mul_bumpFun_of_harmonic (V := D) IGBlueprint.Lib.RadGen.isOpen_D
        (IGBlueprint.Lib.N21_1.harmonic_harmonic a q C) hδ hBD']
      dsimp [z,δ]
      ring
    · exact ae_of_all _ fun ω _ _ hb => by
        apply (hBD _).elim
        rw [show (dWin:Set ℂ)=D from points_diskWin]
        exact hb.trans (fun _ hz => IGBlueprint.Lib.RadSew.radialDomain_subset_D hz)
  · exact ae_of_all _ fun _ _ h => (hδ h).elim

end IGBlueprint.Lib.N21_1Pair
