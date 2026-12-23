import IGBlueprint.Lib.N21_1DiskUniformRead
import IGBlueprint.Lib.N21_1MeanPathMedian

/-!
# Node 21.1, Fact 2: the mean as a continuous path of distributions

* `exists_clippedRead`: the stochastic integral of one test, jointly Borel in the path and the time,
  continuous in the time, constant after the lifetime, and known at the clipped time.
* `ae_exists_polar`: on each compact set, the means at countably many times satisfy one bound.
* `ae_continuous_mean`: the mean is a path of distributions, continuous on all tests at once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1MeanPath

open LQGMetric
open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The time clipped at the lifetime. -/
def clip (p : Radial × ℝ≥0) : ℝ≥0 := (min (p.2 : ℝ≥0∞) p.1.life).toNNReal

theorem coe_clip (p : Radial × ℝ≥0) : (clip p : ℝ≥0∞) = min (p.2 : ℝ≥0∞) p.1.life :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))

theorem measurable_clip : Measurable clip :=
  ENNReal.measurable_toNNReal.comp ((measurable_coe_nnreal_ennreal.comp measurable_snd).min
    (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_fst))

theorem continuous_clip (r : Radial) : Continuous fun t => clip (r, t) :=
  ENNReal.continuousOn_toNNReal.comp_continuous
    (ENNReal.continuous_coe.min (continuous_const (y := r.life)))
    fun _ => ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)

theorem clip_eq_of_life_le {r : Radial} {s t : ℝ≥0} (hs : r.life ≤ (s : ℝ≥0∞)) (hst : s ≤ t) :
    clip (r, t) = clip (r, s) := by
  unfold clip
  rw [min_eq_right hs, min_eq_right (hs.trans (ENNReal.coe_le_coe.2 hst))]

theorem isStoppingTime_life (hs : RadialSDE q (b/Real.sqrt q) a P F X B) :
    IsStoppingTime (filt F P) (fun ω => (X ω).life) :=
  fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)

theorem isStoppingTime_min_life (hs : RadialSDE q (b/Real.sqrt q) a P F X B) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (filt F P) (fun ω => (T ω : WithTop ℝ≥0))) :
    IsStoppingTime (filt F P) (fun ω => min (T ω : ℝ≥0∞) (X ω).life) :=
  hT.min (isStoppingTime_life hs)

theorem isStoppingTime_const_life (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (t : ℝ≥0) :
    IsStoppingTime (filt F P) (fun ω => min (t : ℝ≥0∞) (X ω).life) :=
  isStoppingTime_min_life hs (isStoppingTime_const (filt F P) t)

/-- The stochastic integral of one test up to the clipped time, read jointly from the path and the
time. It is known at the clipped time. -/
theorem exists_clippedRead (hq : 0 < q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X = radial q (b/Real.sqrt q) a)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hBc : ∀ ω, Continuous (B · ω)) (φ : DiskTest) :
    ∃ J : Radial × ℝ≥0 → ℝ, Measurable J ∧
      (∀ᵐ ω ∂P, Continuous fun t => J (X ω, t)) ∧
      (∀ t : ℝ≥0, Measurable[(isStoppingTime_const_life hs t).measurableSpace]
        fun ω => J (X ω, t)) ∧
      ∀ T : Ω → ℝ≥0, IsStoppingTime (filt F P) (fun ω => (T ω : WithTop ℝ≥0)) →
        TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω : ℝ≥0∞) (X ω).life))
          (diskIntegrand a.data.length X φ)) atTop (fun ω => J (X ω, T ω)) := by
  obtain ⟨J, hJm, hJc, hJa, hJs⟩ := exists_diskUniformRead hq ha hs hLaw hc hBc φ
  let J' (p : Radial × ℝ≥0) : ℝ := J (p.1, clip p)
  have hJ'm : Measurable J' := hJm.comp (measurable_fst.prodMk measurable_clip)
  have hlim (T : Ω → ℝ≥0) (hT : IsStoppingTime (filt F P) (fun ω => (T ω : WithTop ℝ≥0))) :
      TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω : ℝ≥0∞) (X ω).life))
          (diskIntegrand a.data.length X φ)) atTop (fun ω => J' (X ω, T ω)) := by
    have hT' : IsStoppingTime (filt F P) (fun ω => (clip (X ω, T ω) : WithTop ℝ≥0)) := by
      have e : (fun ω => (clip (X ω, T ω) : WithTop ℝ≥0)) =
          fun ω => min (T ω : ℝ≥0∞) (X ω).life := funext fun ω => coe_clip (X ω, T ω)
      rw [e]
      exact isStoppingTime_min_life hs hT
    have h := hJs _ hT'
    have e : (fun ω => min (clip (X ω, T ω) : ℝ≥0∞) (X ω).life) =
        fun ω => min (T ω : ℝ≥0∞) (X ω).life := funext fun ω => by
      rw [coe_clip]
      exact min_eq_left (min_le_right _ _)
    exact (congrArg (fun τ : Ω → ℝ≥0∞ => TendstoInMeasure P (predSum (stoppedProcess B τ)
      (diskIntegrand a.data.length X φ)) atTop fun ω => J' (X ω, T ω)) e).mp h
  have hJ'a (t : ℝ≥0) : Measurable[filt F P t] fun ω => J' (X ω, t) := by
    obtain ⟨j, hj, hje⟩ := hJa t
    have he : (fun ω => J' (X ω, t)) =ᵐ[P] j :=
      (tendstoInMeasure_ae_unique (hlim _ (isStoppingTime_const (filt F P) t))
        (hJs _ (isStoppingTime_const (filt F P) t))).trans hje
    intro S hS
    refine Restart.Aux54.measurableSet_usualAugmentation_of_ae_eq
      ((hJ'm.comp (hs.2.1.prodMk measurable_const)) hS) ((filt F P).le t _ (hj hS)) (hj hS) ?_
    filter_upwards [he] with ω hω
    change (J' (X ω, t) ∈ S) = (j ω ∈ S)
    rw [hω]
  refine ⟨J', hJ'm, hJc.mono fun ω hω => hω.comp (continuous_clip (X ω)), fun t S hS => ?_, hlim⟩
  rw [(isStoppingTime_const_life hs t).measurableSet]
  refine ⟨le_iSup (fun t => (filt F P t : MeasurableSpace Ω)) t _ (hJ'a t hS), fun s => ?_⟩
  rcases le_or_gt t s with hts | hst
  · exact ((filt F P).mono hts _ (hJ'a t hS)).inter (isStoppingTime_const_life hs t s)
  · have e : (fun ω => J' (X ω, t)) ⁻¹' S ∩ {ω | min (t : ℝ≥0∞) (X ω).life ≤ (s : ℝ≥0∞)} =
        (fun ω => J' (X ω, s)) ⁻¹' S ∩ {ω | (X ω).life ≤ (s : ℝ≥0∞)} := by
      ext ω
      have h1 : min (t : ℝ≥0∞) (X ω).life ≤ (s : ℝ≥0∞) ↔ (X ω).life ≤ (s : ℝ≥0∞) := by
        rw [min_le_iff, or_iff_right (not_le.2 (ENNReal.coe_lt_coe.2 hst))]
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, h1]
      refine and_congr_left fun hl => ?_
      simp only [J', clip_eq_of_life_le hl hst.le]
    exact e ▸ (hJ'a s hS).inter (isStoppingTime_life hs s)

variable {J : DiskTest → Radial × ℝ≥0 → ℝ}

/-- On each compact set, the means at countably many times satisfy one bound. -/
theorem ae_exists_polar (hq : 0 < q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X = radial q (b/Real.sqrt q) a)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hBc : ∀ ω, Continuous (B · ω)) (hJm : ∀ φ, Measurable (J φ))
    (hJa : ∀ φ (t : ℝ≥0), Measurable[(isStoppingTime_const_life hs t).measurableSpace]
      fun ω => J φ (X ω, t))
    (hJs : ∀ φ, ∀ T : Ω → ℝ≥0, IsStoppingTime (filt F P) (fun ω => (T ω : WithTop ℝ≥0)) →
      TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω : ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω, T ω)))
    (S : Set ℝ≥0) [Countable S] :
    ∀ᵐ ω ∂P, ∀ n, ∃ k, ∀ t : S, diskMeanFromTests J (X ω, t) ∈ polar n k := by
  have : IsProbabilityMeasure P := hs.1
  have hl := isStoppingTime_life hs
  obtain ⟨J', hJ', -, hEval'⟩ := exists_diskGaussField hq ha hs hLaw hc hBc hl
  have hJ'm (φ : DiskTest) := (hJ' φ).1
  let H := diskGaussField a.data.length X (fun ω => (X ω).life) J'
  have hH : Measurable H := measurable_diskGaussField hs.2.1 hl.measurable' _ hJ'm
  have hτ (t : S) := isStoppingTime_const_life hs (t : ℝ≥0)
  refine ae_all_iff.2 fun n => ?_
  let V (k : ℕ) (t : S) : Set Ω := {ω | diskMeanFromTests J (X ω, t) ∉ polar n k}
  have hV (k : ℕ) (t : S) : MeasurableSet[(hτ t).measurableSpace] (V k t) := by
    let m := (hτ t).measurableSpace
    have h : @Measurable Ω DiskField m _ (diskMeanFromTests fun φ ω => J φ (X ω, t)) :=
      @measurable_diskMeanFromTests Ω m _ fun φ => hJa φ t
    exact h (measurableSet_polar n k).compl
  have hle (t : S) : (hτ t).measurableSpace ≤ mΩ := (hτ t).measurableSpace_le
  have hbound (k : ℕ) : P (⋃ t, V k t) ≤ 2 * (P.prod gam) {p | H p ∉ polar n k} := by
    have h := measure_iUnion_of_median (P := P.prod gam)
      (fun t : S => (hτ t).measurableSpace.comap Prod.fst)
      (fun s t hst => MeasurableSpace.comap_mono ((hτ s).measurableSpace_mono (hτ t)
        fun ω => min_le_min_right _ (ENNReal.coe_le_coe.2 hst)))
      (fun t => (MeasurableSpace.comap_mono (hle t)).trans measurable_fst.comap_le)
      (fun t => Prod.fst ⁻¹' V k t) (fun t => ⟨_, hV k t, rfl⟩)
      {p | H p ∉ polar n k} (hH (measurableSet_polar n k).compl) (fun t A hA hAV => by
        obtain ⟨E, hE, rfl⟩ := hA
        have hEV : E ⊆ V k t := fun ω hω => hAV (show ((ω, 0) : Ω × (ℕ → ℝ)) ∈ Prod.fst ⁻¹' E from hω)
        rw [← prod_univ]
        exact le_two_mul_of_mean hq ha hs hLaw hc hBc (hτ t) hl (fun ω => min_le_right _ _)
          (J := fun φ ω => J φ (X ω, t))
          (fun φ => (hJm φ).comp (hs.2.1.prodMk measurable_const)) hJ'm
          (fun φ => hJs φ _ (isStoppingTime_const (filt F P) (t : ℝ≥0)))
          (fun φ => (hJ' φ).2.2) hEval' hE (measurableSet_polar n k)
          (fun g hg h hh => polar_midpoint hg hh) hEV)
    rw [← preimage_iUnion] at h
    rwa [measurePreserving_fst.measure_preimage
      (MeasurableSet.iUnion fun t => hle t _ (hV k t)).nullMeasurableSet] at h
  have h0 : P (⋂ k, ⋃ t, V k t) = 0 := by
    have ht := ENNReal.Tendsto.const_mul (tendsto_measure_polar (Q := P.prod gam) hH n)
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at ht
    exact le_antisymm (ge_of_tendsto' ht fun k => (measure_mono (iInter_subset _ k)).trans (hbound k))
      bot_le
  refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun ω hω => ?_
  simp only [mem_iInter, mem_iUnion, not_forall, not_exists] at hω
  exact hω.imp fun k hk t => not_not.1 (hk t)

/-- The mean is a path of distributions which is continuous on all tests at once. -/
theorem ae_continuous_mean (hq : 0 < q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X = radial q (b/Real.sqrt q) a)
    (hc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hBc : ∀ ω, Continuous (B · ω)) (hJm : ∀ φ, Measurable (J φ))
    (hJc : ∀ φ, ∀ᵐ ω ∂P, Continuous fun t => J φ (X ω, t))
    (hJa : ∀ φ (t : ℝ≥0), Measurable[(isStoppingTime_const_life hs t).measurableSpace]
      fun ω => J φ (X ω, t))
    (hJs : ∀ φ, ∀ T : Ω → ℝ≥0, IsStoppingTime (filt F P) (fun ω => (T ω : WithTop ℝ≥0)) →
      TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω : ℝ≥0∞) (X ω).life))
        (diskIntegrand a.data.length X φ)) atTop (fun ω => J φ (X ω, T ω))) :
    ∀ᵐ ω ∂P, ∀ φ, Continuous fun t => diskMeanFromTests J (X ω, t) φ := by
  have : IsProbabilityMeasure P := hs.1
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable S := hS.to_subtype
  have hgen (t : S) : ∀ᵐ ω ∂P, ∀ j, diskMeanFromTests J (X ω, t) (diskGen j) =
      -J (diskGen j) (X ω, t) := by
    have hτ := isStoppingTime_const_life hs (t : ℝ≥0)
    have hm (φ : DiskTest) : Measurable fun ω => J φ (X ω, t) :=
      (hJm φ).comp (hs.2.1.prodMk measurable_const)
    exact ae_diskMeanFromTests_gen a.data.length (J := fun φ ω => J φ (X ω, t)) hm
      (ae_diskGaussField_eval hs.2.1 hτ.measurable' a.data.length hm
        (map_diskGaussValues_eq hq ha hs hLaw hc hBc hτ hm
          fun φ => hJs φ _ (isStoppingTime_const (filt F P) (t : ℝ≥0))))
  filter_upwards [ae_exists_polar hq ha hs hLaw hc hBc hJm hJa hJs S, ae_all_iff.2 hgen,
    ae_all_iff.2 fun j : ℕ => hJc (diskGen j)] with ω h1 h2 h3
  obtain ⟨H, hH, hHc⟩ := exists_continuous_path (e := ((↑) : S → ℝ≥0)) hSd.denseRange_val
    (fun t => diskMeanFromTests J (X ω, t)) (fun t j => -J (diskGen j) (X ω, t))
    (fun j => (h3 j).neg) h2 h1
  have he (t : ℝ≥0) : diskMeanFromTests J (X ω, t) = H t := by
    have h : diskGenValues (H t) = fun j => -J (diskGen j) (X ω, t) := funext (hH t)
    unfold diskMeanFromTests
    rw [← h, diskGenLift_eval, pairJInv_pairJ]
  simpa only [he] using hHc

end IGBlueprint.Lib.N21_1MeanPath
