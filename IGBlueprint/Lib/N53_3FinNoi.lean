import IGBlueprint.Lib.N53_3FinLaw
import IGBlueprint.Lib.N62_1FinRes
import IGBlueprint.Lib.N62_2FinIdx

/-!
# Node 53.3: the field minus its mean has no boundary values

`noise`: almost surely the difference of the field and its conditional mean, seen in the half-plane through the chart of the target, is a good
field: all its thin averages at the real line tend to zero, for all bounded families of tests at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans)
open IGBlueprint.Lib.N46_3Fin (cy toH cy_bij)
open SupercriticalConformalCovariance (IsConformalBijection)

theorem hvalue_zero {U : Window} {w : ℂ} (hw : w ∈ points U) : hvalue (0 : PlaneField) w = 0 :=
  N26_2.hvalue_eq (g := fun _ => 0) U.isOpen (subset_univ _) (fun _ _ => InnerProductSpace.harmonicAt_const _) (fun φ _ => by simp) hw

theorem harmonicDist_zero (U : Window) : HarmonicDist (0 : PlaneField) (points U) :=
  ⟨fun _ => 0, fun _ _ => InnerProductSpace.harmonicAt_const _, fun φ _ => by simp⟩

/-- A circle word with harmonic function zero. -/
theorem word_zero {ζ : ℂ} : (CircleWord.reciprocal 0 0 (-2)).harmonic 1 0 ζ = 0 := by
  have h1 : (∑ i, (CircleWord.reciprocal 0 0 (-2)).ρ i * (CircleWord.reciprocal 0 0 (-2)).v i) = -2 * 0 :=
    Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.reciprocal 0 0 (-2)).ρ i * (CircleWord.reciprocal 0 0 (-2)).v i)
  have h2 : (∑ i, (CircleWord.reciprocal 0 0 (-2)).ρ i / √1 * (1 - ζ * cis (-(CircleWord.reciprocal 0 0 (-2)).v i)).arg) =
      -2 / √1 * (1 - ζ * cis (-0)).arg :=
    Fin.sum_univ_one (fun i : Fin 1 => (CircleWord.reciprocal 0 0 (-2)).ρ i / √1 * (1 - ζ * cis (-(CircleWord.reciprocal 0 0 (-2)).v i)).arg)
  unfold CircleWord.harmonic
  rw [h1, h2]
  simp only [CircleWord.reciprocal]
  ring

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i : ℕ} {o : WPField p.r → OuterView} {M : WPField p.r → PlaneField}

/-- The noise in the half-plane. -/
def noi (o : OuterView) (T : PlaneField) : HField := pullAdd hWin (localCoord o.f ∘ cy) (fun _ => 0) T

theorem toH_read {U : Window} {o : OuterView} (h : normalizedDisk U o.time o.f) (T : PlaneField) :
    toH (pullAdd dWin (localCoord o.f) (fun _ => 0) (-T)) = noi o T := by
  have hF := N46_3Fin.chart_conf h
  have hF' : IsConformalBijection (localCoord o.f) (points dWin) (points U) := by rw [N46_3Fin.dpts]; exact hF
  unfold toH noi
  have e : -(pullAdd dWin (localCoord o.f) (fun _ => 0) (-T)) = pullAdd dWin (localCoord o.f) (fun _ => 0) T := by
    obtain ⟨Q, hQ, -, hQ2⟩ := PlaneTurn.pullAdd_formula_with_testValues (U := ⊤) (V := dWin) hF'.1 hF'.2.injOn (mapsTo_univ _ _)
    refine N25_2.fld_ext fun φ => ?_
    show -(pullAdd dWin (localCoord o.f) (fun _ => 0) (-T) φ) = _
    rw [hQ2 (fun _ => 0) continuousOn_const, hQ2 (fun _ => 0) continuousOn_const]
    show -(-(T (Q φ)) + _) = T (Q φ) + _
    simp
  rw [e, N4_6FieldCompose.pullAdd_comp (U := ⊤) hF'.1 hF'.2.injOn (mapsTo_univ _ _) continuousOn_const cy_bij.1 cy_bij.2.injOn cy_bij.2.mapsTo
    continuousOn_const]
  simp only [add_zero]

/-- **The noise has no boundary values.** -/
theorem noise (E : Env K G p z) (ho : IsView K G p z i o) {X : Type} [MeasurableSpace X] {Z : WPField p.r → X} (hM : IsMean K G p z Z i M) :
    ∀ᵐ h ∂(lowVisits K G p z).event (wpField p.r) i, N62_1Fin.Good (noi (o h) ((lowVisits K G p z).realField i h - M h)) := by
  have := N42_4Fin.prob_wp E.sector
  set Q := (lowVisits K G p z).event (wpField p.r) i with hQ
  have hfQ : IsFiniteMeasure Q := by rw [hQ]; unfold ConeVisits.event; infer_instance
  by_cases h0 : Q univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0]; exact ae_zero.symm ▸ Filter.eventually_bot
  have hZ : AEMeasurable (fun g => (Z g, M g)) Q := hM.read.1.prodMk hM.green.1
  have hf1 : Recovers Q (fun g => (Z g, M g)) Z := rec_map hZ measurable_fst
  have hc : (Q univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc' : (Q univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  have hP : IsProbabilityMeasure ((Q univ)⁻¹ • Q) := ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
  have hac : (Q univ)⁻¹ • Q ≪ Q := Measure.smul_absolutelyContinuous
  have hrc {ζ : ℂ} (hζ : ζ ∈ D) := rec_ac (Recovers.trans hf1 (read_chart E ho hM hζ)) hac
  obtain ⟨g1, g2⟩ := N62_2Fin.green_residual (N21_3.readSigma_le _ _) (hM.fld.mono_ac hac) (N46_3Fin.green_smul hc hc' hM.fld hM.green)
  have key := N46_3Fin.given_disk (P := (Q univ)⁻¹ • Q) (M := fun _ => 0) g1 (hZ.mono_ac hac)
    (A := fun h => (lowVisits K G p z).target h i) (F := fun h => localCoord (o h).f) (β := fun _ _ => 0)
    (s := fun _ => (0 : ℝ)) (a := fun _ => CircleWord.reciprocal 0 0 (-2)) (q := 1) (C := 0) (ρ := -2)
    ((N46_3Fin.ae_smul hc _).2 ((disk_ae E ho).mono fun g h => N46_3Fin.chart_adm h)) g2
    (ae_of_all _ fun h => harmonicDist_zero _)
    ((N46_3Fin.ae_smul hc _).2 ((disk_ae E ho).mono fun g h => ⟨N46_3Fin.chart_conf h, continuousOn_const⟩))
    (fun ζ hζ => Recovers.trans (hrc hζ) (rec_map (N34_5Fin.Recovers.meas (hrc hζ)) measurable_fst))
    (fun ζ hζ => rec_map (hZ.mono_ac hac) measurable_const) (rec_map (hZ.mono_ac hac) measurable_const) measurable_const one_pos
    (ae_of_all _ fun _ => N34_5Fin.mem_rcp (by constructor <;> simp [Real.pi_pos.le]))
    ((N46_3Fin.ae_smul hc _).2 ((disk_ae E ho).mono fun g h ζ hζ => by
      rw [hvalue_zero ((N46_3Fin.chart_conf h).2.mapsTo hζ), word_zero]; simp))
  have e0 : (fun ζ => (CircleWord.reciprocal 0 0 (-2)).harmonic 1 0 ζ) = fun _ => 0 := funext fun _ => word_zero
  -- the law in the half-plane
  have h1 : ((Q univ)⁻¹ • Q).map (fun x => pullAdd dWin (localCoord (o x).f) (fun _ => 0) (-((lowVisits K G p z).realField i x - M x))) =
      gffLaw dWin fun _ => 0 := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply_of_aemeasurable key.2.1 hB]
    have h2 := key.2.2.2.2 univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ] at h2
    refine h2.trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact congrArg (fun m => gffLaw dWin m B) e0
  obtain ⟨S, hS, hS1, hS2⟩ := N28_3.exists_boundary_good_set
  have h3 : ∀ᵐ k ∂gffLaw hWin fun _ => 0, k ∈ S := by
    have g3 := ((N25_2.gff_iff ((locallyIntegrable_const 0).locallyIntegrableOn _)).1 (IGBlueprint.Lib.N27_1Q8.gff_const 0))
    have := g3.1
    have g4 := hS1 g3.2.2
    refine g4.mono fun k hk => ?_
    have h6 : regular hWin (fun _ => 0) = 0 := N25_2.fld_ext fun φ => by
      rw [N25_2.regular_apply ((locallyIntegrable_const 0).locallyIntegrableOn _)]; simp
    rw [h6, sub_zero] at hk
    exact hk
  have h4 : (gffLaw dWin fun _ => 0).map toH = gffLaw hWin fun _ => 0 := by
    rw [N46_3Fin.law_toH continuousOn_const]; simp
  rw [← h4, ← h1] at h3
  have h5 := (N46_3Fin.ae_smul hc _).1 (ae_of_ae_map key.2.1 (ae_of_ae_map N46_3Fin.meas_toH.aemeasurable h3))
  filter_upwards [h5, disk_ae E ho] with h a b
  rw [toH_read b] at a
  exact hS2 _ a

end IGBlueprint.Lib.N53_3Fin
