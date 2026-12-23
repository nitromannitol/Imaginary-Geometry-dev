import IGBlueprint.Lib.N79_1FgrWgt
import IGBlueprint.Lib.N79_1FobTxt
import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N79_1FogFib

/-!
# Node 79.1, `GrowStep`: conditional laws given a σ-algebra

`exists_ker`: conditional laws given an observation, with a finite mean of a weight. `law_of_countable`: when the characters are right for
the countable family of tests inside `A`, the field in `A` is a free field with the given mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Fgr

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N79_1Rul.Gro IGBlueprint.Lib.N21_1RestartMean
open IGBlueprint.Lib.N2_3R (incl)

theorem exists_ker {Ω X : Type} [MeasurableSpace Ω] [mX : MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X}
    (hF : Measurable F) {f : Ω → DiskField} (hf : Measurable f) {W : DiskField → ℝ≥0∞} (hW : Measurable W) (h : ∫⁻ x, W (f x) ∂P < ⊤) :
    ∃ K : X → Measure DiskField, (∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) ∧ ∫⁻ T, W T ∂K (F x) < ⊤) ∧
      ∀ g : DiskField → ℂ, Measurable g → (∀ T, ‖g T‖ ≤ 1) → condExp (mX.comap F) P (fun x => g (f x)) =ᵐ[P] fun x => ∫ T, g T ∂K (F x) :=
  ⟨condDistrib f F P, ae_of_ae_map hF.aemeasurable (given_fin (N21_2.given_condDistrib hF.aemeasurable hf.aemeasurable) hW h),
    fun g hg hb => condExp_ae_eq_integral_condDistrib hF hf.aemeasurable hg.stronglyMeasurable
      (Integrable.of_bound (hg.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _))⟩

/-- **The countable family of tests determines the law of the field in `V`.** -/
theorem law_of_countable {V : Window} (hV : V ≤ dWin) {m : ℂ → ℝ} (hm : Harmonic (points V) m) {κ : Measure DiskField} [IsProbabilityMeasure κ]
    (h : ∀ i, tsupport (winTest i) ⊆ points V →
      ∫ T, cis (T (winTest i)) ∂κ = charGaussian (against m (winTest i)) (greenCov (points V) (winTest i) (winTest i))) :
    κ.map (restrictField V) = gffLaw V m := by
  have hVa : LQGMetric.ZBAdmissible V := InteractingSLE.GFF.zbAdmissible_mono hV diskWin_admissible
  have hml := harm_loc hm
  have hVD : points V ⊆ D := by have : points V ⊆ points dWin := hV; rwa [points_diskWin] at this
  refine N27_1Fin.map_eq_gff hVa hml (N26_1Fin.gff_of_char hVa hml (N2_3R.measurable_restrictField hV) fun ψ => ?_)
  obtain ⟨i, χ, hi, hχ⟩ := exists_winTest_tendsto hV ψ
  have hsub : ∀ j, tsupport (winTest (i j)) ⊆ points V := fun j => by rw [hi]; exact N21_1Sealed.tsupport_incl hV _
  have hl : Tendsto (fun j => winTest (i j)) atTop (𝓝 (incl V dWin ψ)) := by
    simp only [hi]
    exact ((incl V dWin).continuous.tendsto ψ).comp hχ
  have e1 := N21_2.tendsto_disk_residual_covariance V.isOpen hVD hl
  have h4 : ∀ χ : Test V, against m (incl V dWin χ) = regular V m χ := fun χ => by
    rw [N21_1Sealed.coe_incl hV, N25_2.regular_apply hml]; rfl
  have e2 : Tendsto (fun j => against m (winTest (i j))) atTop (𝓝 (against m (incl V dWin ψ))) := by
    simp only [hi, h4]
    exact ((regular V m).continuous.tendsto ψ).comp hχ
  have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  have h5 := tendsto_nhds_unique (N24_2Fin.tendsto_char (μ := κ) hl)
    (((hc.tendsto _).comp (e2.prodMk_nhds e1)).congr fun j => (h _ (hsub j)).symm)
  rw [N21_1Sealed.coe_incl hV] at h5
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun T => ?_)) h5
  show cis (restrictField V T ψ) = _
  rw [N2_3R.restrictField_apply hV]
  congr 2
  exact N2_3R.asTest_eq hV ψ

end IGBlueprint.Lib.N79_1Fgr
