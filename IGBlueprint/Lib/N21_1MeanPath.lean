import IGBlueprint.Lib.N21_1PartsEnd
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.N21_1MeanPathTime

/-!
# Node 21.1, Fact 2: a simultaneous version of the conditional mean

`main`: for each ordered live word, the conditional mean of the disk field has a version which is a
distribution at every time, jointly Borel in the path and the time, continuous in the time on all
tests at once, and equal to the initial mean minus the stochastic integral at every record stop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1MeanPath

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_1Parts
open IGBlueprint.Lib.RMk (hullFilt le_hullFilt)

theorem main (q b C : ℝ) (hq : 0 < q) : MeanPathExists q b C := by
  intro a ha hk
  obtain ⟨P, hP, F, X, hsF, hc, hL⟩ := exists_radialCode_experiment (μ := b/Real.sqrt q) hq ha hk
  have hs : RadialSDE q (b/Real.sqrt q) a P (hullFilt F P) X codeNoise :=
    ⟨hsF.1, hsF.2.1, filteredBrownian_hull hsF.2.2.1,
      fun t => (hsF.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl, hsF.2.2.2.2⟩
  have hX : Measurable X := hs.2.1
  have hLife := IGBlueprint.Lib.OneUnique.measurable_life
  have hg := ae_of_ae_map hX.aemeasurable (hL.symm ▸ ae_radialValidityEvent hq ha)
  choose J hJm hJc hJa hJs using
    fun φ => exists_clippedRead hq ha hs hL hc continuous_codeNoise φ
  have hm : LocallyIntegrableOn (a.harmonic q C) (points dWin) := locallyIntegrable_diskHarmonic a q C
  let M (r : Radial) (t : ℝ≥0) : DiskField :=
    diskMeanFromTests J (r, t) + regular dWin (a.harmonic q C)
  have hMφ (r : Radial) (t : ℝ≥0) (φ : DiskTest) :
      M r t φ = diskMeanFromTests J (r, t) φ + against (a.harmonic q C) φ := by
    rw [show M r t φ = diskMeanFromTests J (r, t) φ + regular dWin (a.harmonic q C) φ from rfl,
      IGBlueprint.Lib.N25_2.regular_apply hm]
    rfl
  refine ⟨M, (IGBlueprint.Lib.N25_2.measurable_add_fld _).comp (measurable_diskMeanFromTests hJm),
    ?_, fun τ hτ φ => ?_⟩
  · rw [← hL]
    refine ae_radial_of_experiment hX hc ?_
    filter_upwards [ae_continuous_mean hq ha hs hL hc continuous_codeNoise hJm hJc hJa hJs]
      with ω hω φ
    simp only [hMφ]
    exact (hω φ).add continuous_const
  let σ := hτ.1.mk τ
  have hσ : Measurable σ := hτ.1.measurable_mk
  have hτσ : τ =ᵐ[radial q (b/Real.sqrt q) a] σ := hτ.1.ae_eq_mk
  have hT : IsStoppingTime (filt (hullFilt F P) P) (fun ω => (σ (X ω) : WithTop ℝ≥0)) := fun t =>
    InteractingSLE.Ito.le_usualAugmentation (hullFilt F P) P t _
      (isStoppingTime_radial_record hX hsF.2.2.2.1 (hL.symm ▸ hτ) hσ (hL.symm ▸ hτσ) t)
  have hTl := isStoppingTime_min_life hs hT
  let σ' (r : Radial) : ℝ≥0∞ := min (σ r : ℝ≥0∞) r.life
  have hσ' : Measurable σ' := (measurable_coe_nnreal_ennreal.comp hσ).min hLife
  -- the limit of the sums stopped at the record stop clipped at the lifetime
  have hlim : TendstoInMeasure (radial q (b/Real.sqrt q) a) (radSum q b a σ' φ) atTop
      (fun r => J φ (r, σ r)) := by
    rw [← hL]
    refine tendstoInMeasure_map_radial hX hc ((hJm φ).comp (measurable_id.prodMk hσ)) hσ' φ ?_
    refine (hJs φ (fun ω => σ (X ω)) hT).congr_left fun n => ?_
    filter_upwards [hs.2.2.2.2, hg] with ω hsol hgood
    have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol
      (fun ω => σ' (X ω)) (min_le_right _ _) φ n
    have he : InteractingSLE.WholeField.noiseOn codeNoise univ = codeNoise := by
      funext t ω; simp [InteractingSLE.WholeField.noiseOn]
    rw [he] at h
    exact h.symm
  -- the version reads the limit
  have hread : ∀ᵐ r ∂radial q (b/Real.sqrt q) a,
      J φ (r, σ r) = against (a.harmonic q C) φ - M r (σ r) φ := by
    rw [← hL]
    refine ae_radial_of_experiment hX hc ?_
    have hJT (φ : DiskTest) : Measurable fun ω => J φ (X ω, σ (X ω)) :=
      (hJm φ).comp (hX.prodMk (hσ.comp hX))
    filter_upwards [ae_diskMeanFromTests hq ha hs hL hc continuous_codeNoise hTl hJT
      (fun φ => hJs φ _ hT) (ae_diskGaussField_eval hX hTl.measurable' a.data.length hJT
        (map_diskGaussValues_eq hq ha hs hL hc continuous_codeNoise hTl hJT
          fun φ => hJs φ _ hT)) φ] with ω hω
    have hω' : diskMeanFromTests J (X ω, σ (X ω)) φ = -J φ (X ω, σ (X ω)) := hω
    rw [hMφ, hω']
    ring
  have hset : NullMeasurableSet {r : Radial | (τ r : ℝ≥0∞) < r.life} (radial q (b/Real.sqrt q) a) :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hτ.1) hLife.aemeasurable
  have hres : TendstoInMeasure
      ((radial q (b/Real.sqrt q) a).restrict {r | (τ r : ℝ≥0∞) < r.life})
      (radSum q b a σ' φ) atTop (fun r => J φ (r, σ r)) := fun ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim ε hε) (fun _ => bot_le)
      fun n => Measure.restrict_apply_le _ _
  refine hres.congr (fun n => ?_) ?_
  · filter_upwards [ae_restrict_of_ae hτσ, ae_restrict_mem₀ hset] with r hr hrl
    have he : σ' r = (τ r : ℝ≥0∞) := by
      change min (σ r : ℝ≥0∞) r.life = _
      rw [← hr]
      exact min_eq_left (le_of_lt hrl)
    unfold radSum predictableSum
    simp only [he]
  · filter_upwards [ae_restrict_of_ae hτσ, ae_restrict_of_ae hread] with r hr hrr
    rw [hrr, hr]

end IGBlueprint.Lib.N21_1MeanPath
