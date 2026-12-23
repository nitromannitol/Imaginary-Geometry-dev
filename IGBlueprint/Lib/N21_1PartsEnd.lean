import IGBlueprint.Lib.N21_1PartsKernel
import IGBlueprint.Lib.N21_1DiskMeanVersion

/-!
# Node 21.1: the terminal mean and the readings at a cut

* `exists_endMean`: the terminal conditional mean is a distribution read from the radial path.
* `ae_cut_good`: at a record stop before the lifetime the cut is an ordered live word.
* `exists_cutRead`: the terminal stochastic integral of the restarted path has a Borel reading.
* `DiskTerminal.char_endMean`: the conditional characters of the field, in terms of the terminal mean.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec)

theorem exists_endMean {q b C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (hk : ¬a.killed) : ∃ N, EndMean q b C a N := by
  obtain ⟨P, F, X, J, hs, hLaw, hc, hJ, hG, hEval, -, -⟩ :=
    exists_diskGaussJoint_live (b := b) (C := C) hq ha hk
  have : IsProbabilityMeasure P := hs.1
  have hLife := IGBlueprint.Lib.OneUnique.measurable_life
  have hτ : IsStoppingTime (IGBlueprint.Lib.N2_2Integrand.filt F P) (fun ω => (X ω).life) :=
    fun t => InteractingSLE.Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hg := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hread (φ : DiskTest) := exists_diskPredRead_limit hq hc hs.2.2.2.2 hg hLife
    (ae_of_all _ fun _ => le_rfl) (hJ φ).2.2
  choose j hj hjX using hread
  have hm : LocallyIntegrableOn (a.harmonic q C) (points dWin) := locallyIntegrable_diskHarmonic a q C
  let N (r : Radial) : DiskField := diskMeanFromTests j r + regular dWin (a.harmonic q C)
  have hN : Measurable N :=
    (IGBlueprint.Lib.N25_2.measurable_add_fld _).comp (measurable_diskMeanFromTests hj)
  have hNφ (φ : DiskTest) (r : Radial) :
      N r φ = diskMeanFromTests j r φ + against (a.harmonic q C) φ := by
    rw [show N r φ = diskMeanFromTests j r φ + regular dWin (a.harmonic q C) φ from rfl,
      IGBlueprint.Lib.N25_2.regular_apply hm]
    rfl
  refine ⟨N, hN, fun φ => ?_⟩
  have hlim : TendstoInMeasure (P.map X) (radSum q b a Radial.life φ) atTop (j φ) := by
    refine tendstoInMeasure_map_radial hs.2.1 hc (hj φ) hLife φ ?_
    refine (hJ φ).2.2.congr (fun n => ?_) (hjX φ).symm
    filter_upwards [hs.2.2.2.2, hg] with ω hsol hgood
    have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hgood hq hsol
      (fun ω => (X ω).life) le_rfl φ n
    have he : InteractingSLE.WholeField.noiseOn codeNoise univ = codeNoise := by
      funext t ω; simp [InteractingSLE.WholeField.noiseOn]
    rw [he] at h
    rw [← h]
    rfl
  rw [← hLaw]
  refine hlim.congr_right ?_
  have hset : MeasurableSet {r | j φ r = against (a.harmonic q C) φ - N r φ} :=
    measurableSet_eq_fun (hj φ) (((LQGMetric.measurable_distOn_apply φ).comp hN).const_sub _)
  refine (ae_map_iff hs.2.1.aemeasurable hset).2 ?_
  filter_upwards [ae_all_iff.2 fun n : ℕ => hjX (diskGen n), hjX φ,
    ae_diskMeanFromTests hq ha hs hLaw hc continuous_codeNoise hτ (fun φ => (hJ φ).1)
      (fun φ => (hJ φ).2.2) hEval φ] with ω h1 h2 h3
  have e : diskMeanFromTests j (X ω) = diskMeanFromTests J ω := by
    unfold diskMeanFromTests
    have : (fun n => -j (diskGen n) (X ω)) = fun n => -J (diskGen n) ω :=
      funext fun n => congrArg Neg.neg (h1 n)
    rw [this]
  have h3' : diskMeanFromTests J ω φ = -J φ ω := h3
  have h2' : j φ (X ω) = J φ ω := h2
  rw [hNφ, e, h3', h2']
  ring

/-- At a record stop before the lifetime the cut is an ordered live word. -/
theorem ae_cut_good {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (radial q μ a) Radial.past τ) :
    ∀ᵐ z ∂((radial q μ a).restrict {r | (τ r : ℝ≥0∞) < r.life}).map (fun r => r.record a (τ r)),
      z.2.2.ordered ∧ ¬z.2.2.killed := by
  have hs : NullMeasurableSet {r : Radial | (τ r : ℝ≥0∞) < r.life} (radial q μ a) :=
    nullMeasurableSet_lt (measurable_coe_nnreal_ennreal.comp_aemeasurable hτ.1)
      IGBlueprint.Lib.OneUnique.measurable_life.aemeasurable
  have hm : MeasurableSet {z : Rec | z.2.2.ordered ∧ ¬z.2.2.killed} :=
    (measurableSet_ordered.inter measurableSet_killed.compl).preimage measurable_snd.snd
  refine (ae_map_iff (radialMarkov_given_all hq ha τ hτ).1 hm).2 ?_
  filter_upwards [ae_restrict_of_ae (ae_live_cut (μ := μ) hq ha hk), ae_restrict_mem₀ hs] with r hr hrs
  exact hr _ hrs

theorem exists_cutRead {q b : ℝ} (hq : 0 < q) (h₁ : RadialKernelBorel q (b/Real.sqrt q))
    {a : CircleWord} (ha : a.ordered) (hk : ¬a.killed) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial q (b/Real.sqrt q) a) Radial.past τ) (φ : DiskTest) :
    ∃ J, CutRead q b a τ φ J := by
  obtain ⟨K, hK, hKe⟩ := h₁
  obtain ⟨J, hJ, hJr⟩ := exists_wordRead hq hK hKe φ
  exact ⟨fun p => J (p.1.2.2, p.2), hJ.comp (measurable_fst.snd.snd.prodMk measurable_snd),
    (ae_cut_good hq ha hk hτ).mono fun z hz => hJr _ hz.1 hz.2⟩

/-- Given the path, the field is Gaussian around the terminal mean. -/
theorem DiskTerminal.char_endMean {q b C : ℝ} {a : CircleWord} {P : Measure DiskPair}
    (hP : DiskTerminal q b C a P) {N : Radial → DiskField} (hN : EndMean q b C a N)
    (φ : DiskTest) {A : Set Radial} (hA : MeasurableSet A) :
    ∫ x in Prod.fst ⁻¹' A, cis (x.2 φ) ∂P =
      ∫ r in A, charGaussian (N r φ) (termCov r φ) ∂radial q (b/Real.sqrt q) a := by
  obtain ⟨J, hJ, e⟩ := hP.2 φ
  rw [e A hA]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [tendstoInMeasure_ae_unique hJ.2 (hN.2 φ)] with r hr
  rw [hr, sub_sub_cancel]

end IGBlueprint.Lib.N21_1Parts
