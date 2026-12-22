import IGBlueprint.Lib.N2_2Samp

/-! # Node 4.1, fact 5: the time integrand of an evolution without a field

The declarations here are those of `N2_2Integrand`, `N2_2Lin`, `N2_2Vinf`, `N2_2Kern` and `N2_2Samp`
with the signed coupling replaced by `Ev`, the evolution with its trace: their proofs never use the
field. Fact 5 is about two evolutions on one sample space, where no field is given. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

/-- An evolution of the word `w` on a filtered space with a generating trace: the part of a signed
coupling that does not mention the field. -/
def Ev (q : ℝ) (w : Word) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
    (B : ℝ≥0 → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  (InteractingSLE.IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F (drvW X) (drvL w X)
    (drvR w X) B (drvζ X) ∧ True) ∧
  ∀ᵐ ω ∂P, InteractingSLE.IsGeneratingTrace (X ω).W (X ω).life (X ω).η

theorem evol (hC : Ev q w P F X B) :
    IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F (drvW X) (drvL w X) (drvR w X) B (drvζ X) :=
  hC.2.1.1

/-- Path regularity: a generating trace, a continuous driver before the lifetime, started at `0`. -/
theorem ae_path (hC : Ev q w P F X B) : ∀ᵐ ω ∂P, PathGood X ω := by
  filter_upwards [hC.2.2, hC.2.1.1.2.2.2.2] with ω h1 h2
  exact ⟨h1, h2.2.2.2.1, h2.1⟩

theorem goodSet_spec (hC : Ev q w P F X B) :
    MeasurableSet (goodSet P X) ∧ P (goodSet P X)ᶜ = 0 ∧ ∀ ω ∈ goodSet P X, PathGood X ω := by
  refine ⟨(measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [goodSet, compl_compl, measure_toMeasurable]
    exact ae_iff.1 (ae_path hC)
  · by_contra hn
    exact hω (subset_toMeasurable _ _ hn)

theorem adaptedBefore_drv (hC : Ev q w P F X B) :
    AdaptedBefore (filt F P) (drvζ X) (drvW X) :=
  Ito.adaptedBefore_mono (Ito.le_usualAugmentation F P) hC.2.1.1.2.1

theorem measurableSet_goodSet (hC : Ev q w P F X B) :
    MeasurableSet[filt F P 0] (goodSet P X) := by
  obtain ⟨hm, h0, -⟩ := goodSet_spec hC
  have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hm.compl h0 0
  simpa using this.compl

theorem contOn_goodSet (hC : Ev q w P F X B) :
    ∀ ω ∈ goodSet P X, ContinuousOn (fun t => drvW X t ω) {t | (t : ℝ≥0∞) < drvζ X ω} :=
  fun ω hω => ((goodSet_spec hC).2.2 ω hω).2.1

/-- **The integrand is admissible for the predictable sums**, with the Green bound. -/
theorem isIntegrand_coupling (hC : Ev q w P F X B) (φ : HTest) :
    IsIntegrand (filt F P) (integrand P X φ) (greenCov (points hWin) φ φ) := by
  have hGc := contOn_goodSet hC
  have hW := adaptedBefore_drv hC
  have hG := measurableSet_goodSet hC
  have hφm : Measurable (φ : ℂ → ℝ) := φ.continuous.measurable
  have hK := greenCov_self_nonneg φ
  have hm : ∀ ω, Measurable (integrand P X φ ω) := fun ω =>
    (measurable_testPk_section hGc hW hG hφm ω).neg
  -- the Lebesgue bound, for every sample
  have hlb : ∀ ω, ∫⁻ u in Ioi 0, ENNReal.ofReal (integrand P X φ ω u ^ 2) ≤
      ENNReal.ofReal (greenCov (points hWin) φ φ) := by
    intro ω
    by_cases hω : ω ∈ goodSet P X
    swap
    · simp [integrand, testPk_of_notMem hω]
    obtain ⟨hgen, hcont, hW0⟩ := (goodSet_spec hC).2.2 ω hω
    refine lintegral_Ioi_le_of_lt (hm ω) (L := (X ω).life) (fun u _ hu => ?_) (fun t ht => ?_)
    · simp [integrand, testPk_of_le (ζ := drvζ X) hu]
    · have hgs := green_stage (X ω) hgen hcont hW0 ht φ φ
      have hle := green_stage_le (X ω) hgen hcont hW0 ht φ
      have heq : EqOn (fun u => integrand P X φ ω u ^ 2)
          (fun u => against (chordPoisson (X ω).toDrive u.toNNReal) φ ^ 2) (Ioc 0 (t : ℝ)) :=
        fun u hu => by
          simp only [integrand, against_chordPoisson_eq X (goodSet P X) hω hu.1.le, neg_neg]
      have hint : IntegrableOn (fun u => against (chordPoisson (X ω).toDrive u.toNNReal) φ ^ 2)
          (Ioc 0 (t : ℝ)) := by
        have := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2).1 hgs.1
        exact IntegrableOn.congr_fun this (fun u _ => (sq _).symm) measurableSet_Ioc
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun u hu => congrArg ENNReal.ofReal (heq hu)),
        ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun u => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((intervalIntegral.integral_of_le t.2).symm.trans_le hle)
  refine ⟨fun ω => ?_, fun ω => ?_, fun n i => ?_⟩
  · refine (memLp_two_iff_integrable_sq (hm ω).aestronglyMeasurable).2
      ⟨((hm ω).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => sq_nonneg _)]
    exact (hlb ω).trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => sq_nonneg _)
      ((hm ω).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK (hlb ω)
  · have e : (fun ω => N2_2Avg.avgB n (integrand P X φ ω) i) =
        fun ω => -N2_2Avg.avgB n (testPk (drvW X) (drvζ X) (goodSet P X) φ ω) i := by
      funext ω
      simp only [N2_2Avg.avgB, integrand, intervalIntegral.integral_neg, neg_div]
    rw [e]
    exact (stronglyMeasurable_avgB_testPk hGc hW hG hφm n i).neg

theorem contSet_spec (hC : Ev q w P F X B) :
    MeasurableSet (contSet P B) ∧ P (contSet P B)ᶜ = 0 ∧ ∀ ω ∈ contSet P B, Continuous (B · ω) := by
  refine ⟨(measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [contSet, compl_compl, measure_toMeasurable]
    exact ae_iff.1 hC.2.1.1.1.1.cont
  · by_contra hn
    exact hω (subset_toMeasurable _ _ hn)

/-- On the good event, at almost every time the tested factor is an integral. -/
theorem ae_integrable_testPk (hC : Ev q w P F X B) {ω : Ω}
    (hω : ω ∈ goodSet P X) (φ : HTest) :
    ∀ᵐ u ∂(volume.restrict (Ioi 0)),
      Integrable (fun z => φ z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω)) := by
  obtain ⟨hgen, hcont, hW0⟩ := (goodSet_spec hC).2.2 ω hω
  set G := goodSet P X
  set Pr : ℝ → Prop := fun u => Integrable (fun z => φ z * pkW (drvW X) (drvζ X) G u (z, ω))
  -- after the lifetime the factor vanishes
  have hlate : ∀ u : ℝ, 0 ≤ u → (X ω).life ≤ ((u.toNNReal : ℝ≥0) : ℝ≥0∞) → Pr u := by
    intro u hu hl
    have : ∀ z, φ z * pkW (drvW X) (drvζ X) G u (z, ω) = 0 := fun z => by
      have h1 := chordPoisson_eq_pkW X G hω hu z
      have h2 : chordPoisson (X ω).toDrive u.toNNReal z = 0 := by
        unfold chordPoisson
        rw [if_neg fun h' => absurd h'.1 (not_lt.2 hl)]
      rw [h2] at h1
      rw [show pkW (drvW X) (drvζ X) G u (z, ω) = 0 by linarith, mul_zero]
    simp only [Pr, this]
    exact integrable_zero _ _ _
  -- before a rational time below the lifetime, by the continued trace
  have hq : ∀ r : ℚ, 0 ≤ r → ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) < (X ω).life →
      ∀ᵐ u ∂(volume.restrict (Ioc 0 (r : ℝ))), Pr u := by
    intro r hr hrl
    obtain ⟨W', η', T', htT', hg, heq, -⟩ :=
      InteractingSLE.IsGeneratingTrace.exists_genTrace hgen hcont hW0 hrl
    have hr' : ((Real.toNNReal r : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ (by exact_mod_cast hr)
    rw [hr'] at htT'
    filter_upwards [ae_integrable_pk hg (by exact_mod_cast hr) (toTF φ),
      ae_restrict_mem measurableSet_Ioc] with u hu huI
    refine hu.congr (Eventually.of_forall fun z => ?_)
    have hlife : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life := by
      refine lt_of_le_of_lt ?_ hrl
      exact_mod_cast Real.toNNReal_le_toNNReal huI.2
    have h1 := chordPoisson_eq_pkW X G hω huI.1.le z
    by_cases hz : z ∈ QuantumZipper.H
    · have h2 := chordPoisson_eq heq huI.1.le (lt_of_le_of_lt huI.2 htT') hlife hz
      rw [h2] at h1
      have e : pkW (drvW X) (drvζ X) G u (z, ω) = pk W' u z := by linarith
      show pk W' u z * (toTF φ).1 z = φ z * pkW (drvW X) (drvζ X) G u (z, ω)
      rw [e]
      simp only [toTF]
      ring
    · have h0 : φ z = 0 := zero_of_notMem_H (toTF φ) hz
      simp [h0, toTF]
  -- assemble over rational times
  rw [ae_iff]
  set S := {u | ¬ Pr u} with hS
  have hsub : S ∩ Ioi 0 ⊆ ⋃ r : {r : ℚ // 0 ≤ r ∧ ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) < (X ω).life},
      S ∩ Ioc 0 (r.1 : ℝ) := by
    intro u ⟨huS, hu0⟩
    have hul : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life := by
      by_contra hl
      exact huS (hlate u (le_of_lt hu0) (not_lt.1 hl))
    obtain ⟨r, hr0, hur, hrl⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hul
    refine mem_iUnion.2 ⟨⟨r, hr0, hrl⟩, huS, hu0, ?_⟩
    have := (ENNReal.coe_lt_coe.1 hur)
    have h2 : u.toNNReal < Real.toNNReal r := this
    have h3 : u < r := by
      rw [Real.toNNReal_lt_toNNReal_iff' ] at h2
      exact h2.1
    exact h3.le
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine measure_mono_null hsub (measure_iUnion_null fun r => ?_)
  have := hq r.1 r.2.1 r.2.2
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at this
  exact this

/-- The time integrand is jointly measurable in time and sample. -/
theorem measurable_integrand_uncurry (hC : Ev q w P F X B) (φ : HTest) :
    Measurable fun p : ℝ × Ω => integrand P X φ p.2 p.1 := by
  have hGc := contOn_goodSet hC
  have hW := adaptedBefore_drv hC
  have hG := measurableSet_goodSet hC
  have hφm : Measurable (φ : ℂ → ℝ) := φ.continuous.measurable
  -- the clamped versions
  have hk : ∀ k : ℕ, Measurable fun p : ℝ × Ω =>
      -∫ z, φ z * pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0) p.1 (z, p.2) := by
    intro k
    have hF := measurable_pkW_clamp hGc hW hG (k : ℝ≥0)
    have hF' : Measurable fun q : ℝ × (ℂ × Ω) => pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0)
        q.1 q.2 :=
      hF.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (prod_mono_right _ ((filt F P).le _)))) le_rfl
    have hJ : Measurable fun q : (ℝ × Ω) × ℂ =>
        φ q.2 * pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0) q.1.1 (q.2, q.1.2) := by
      refine (hφm.comp measurable_snd).mul (Measurable.comp
        (g := fun q : ℝ × (ℂ × Ω) => pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0) q.1 q.2)
        (f := fun q : (ℝ × Ω) × ℂ => (q.1.1, (q.2, q.1.2))) hF' ?_)
      exact (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact (hJ.stronglyMeasurable.integral_prod_right').measurable.neg
  refine measurable_of_tendsto_metrizable hk (tendsto_pi_nhds.2 fun p => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈p.1⌉₊] with k hk
  have hpk : p.1 ≤ ((k : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_natCast]
    exact (Nat.le_ceil p.1).trans (by exact_mod_cast hk)
  simp only [integrand, testPk, pkClamp, min_eq_left hpk]

/-- The energy before a random time of a jointly measurable integrand is measurable. -/
theorem measurable_Qf {g : Ω → ℝ → ℝ} (hg : Measurable fun p : ℝ × Ω => g p.2 p.1)
    {σ : Ω → ℝ≥0∞} (hσ : Measurable σ) : Measurable (N2_2Ito.Qf g σ) := by
  have hS : MeasurableSet {p : ℝ × Ω | p.1 ∈ below σ p.2 ∩ Ioi 0} :=
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hσ.comp measurable_snd)).inter
      (measurableSet_lt measurable_const measurable_fst)
  have hJ : Measurable fun p : Ω × ℝ => {p : ℝ × Ω | p.1 ∈ below σ p.2 ∩ Ioi 0}.indicator
      (fun p => g p.2 p.1 ^ 2) (p.2, p.1) :=
    ((hg.pow_const 2).indicator hS).comp (measurable_snd.prodMk measurable_fst)
  have e : N2_2Ito.Qf g σ = fun ω => ∫ u, {p : ℝ × Ω | p.1 ∈ below σ p.2 ∩ Ioi 0}.indicator
        (fun p => g p.2 p.1 ^ 2) (ω, u).swap := by
    funext ω
    rw [N2_2Ito.Qf, ← integral_indicator ((measurableSet_below σ ω).inter measurableSet_Ioi)]
    rfl
  rw [e]
  exact (hJ.stronglyMeasurable.integral_prod_right').measurable

theorem Qf_le (hC : Ev q w P F X B) (σ : Ω → ℝ≥0∞) (φ : HTest) (ω : Ω) :
    N2_2Ito.Qf (integrand P X φ) σ ω ≤ greenCov (points hWin) φ φ := by
  have hg := isIntegrand_coupling hC φ
  refine le_trans ?_ (hg.bound ω)
  refine setIntegral_mono_set (hg.memLp ω).integrable_sq (Eventually.of_forall fun u => sq_nonneg _)
    (Eventually.of_forall inter_subset_right)

theorem brown_filt (hC : Ev q w P F X B) : IsFilteredBrownianReal (filt F P) B P :=
  Ito.isFilteredBrownianReal_usualAugmentation hC.2.1.1.1

theorem isSqMart_noiseC (hC : Ev q w P F X B) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) :
    IsSqMart (filt F P) P (stoppedProcess (noiseC P B) τ) (clockA τ) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨hBm, hB0, hBc⟩ := contSet_spec hC
  exact isSqMart_stoppedNoise (brown_filt hC)
    (fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t) hBm hB0 hBc hτ

/-- **The predictable sums converge at every stopping time of the coupling filtration.** -/
theorem exists_limit_filt (hC : Ev q w P F X B) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      Tendsto (fun n => eLpNorm (predSum (stoppedProcess (noiseC P B) τ)
        (integrand P X φ) n - I) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ)) atTop I := by
  have : IsProbabilityMeasure P := hC.1
  exact (isSqMart_noiseC hC hτ).exists_limit_predSum hτ.measurable' (isIntegrand_coupling hC φ)

/-- The chosen limit `I_τ(φ)`. -/
def ilimF (hC : Ev q w P F X B) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    (φ : HTest) : Ω → ℝ :=
  Classical.choose (exists_limit_filt hC hτ φ)

theorem ilimF_spec (hC : Ev q w P F X B) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) :
    MemLp (ilimF hC hτ φ) 2 P ∧
      Tendsto (fun n => eLpNorm (predSum (stoppedProcess (noiseC P B) τ)
        (integrand P X φ) n - ilimF hC hτ φ) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ)) atTop
        (ilimF hC hτ φ) :=
  Classical.choose_spec (exists_limit_filt hC hτ φ)

/-- **A protected stop with its good set**, from protection almost surely. -/
theorem exists_isProt (hC : Ev q w P F X B) {ψ : HTest} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (filt F P) fun ω => (σ ω : WithTop ℝ≥0)) {δ R N : ℝ} (hδ : 0 < δ)
    (hpr : ∀ᵐ ω ∂P, IsTestProtected (drvW X) (drvL w X) (drvR w X) B (drvζ X) ψ σ δ R N ω) :
    ∃ G, IsProt P F q w X B ψ σ G δ R N := by
  obtain ⟨G₀, -, hG₀c, hG₀0, hG₀g⟩ := exists_goodSet (isIntegratedSLEEvolution_usualAugmentation (evol hC)) hpr
  obtain ⟨hgm, hgc, -⟩ := goodSet_spec hC
  obtain ⟨hcm, hcc, -⟩ := contSet_spec hC
  set S := goodSet P X ∩ contSet P B with hS
  have hSc : P Sᶜ = 0 := by
    rw [hS, compl_inter]
    exact measure_union_null hgc hcc
  have hS0 : MeasurableSet[filt F P 0] S := by
    have h1 : MeasurableSet[filt F P 0] Sᶜ :=
      measurableSet_usualAugmentation_of_null (hgm.inter hcm).compl hSc 0
    simpa using h1.compl
  rw [nullAugmented_usualAugmentation] at hG₀0
  refine ⟨G₀ ∩ S, ⟨hσ, hG₀0.inter hS0, ?_, fun ω hω => hG₀g ω hω.1, fun ω hω => hω.2, hδ⟩⟩
  rw [compl_inter]
  exact measure_union_null hG₀c hSc

end IGBlueprint.Lib.N4_1Diff
