import IGBlueprint.Lib.N2_2Adapt
import IGBlueprint.Lib.N2_2Brown
import IGBlueprint.Lib.N2_2FieldB

/-!
# Node 2.2, item 3: the predictable sums of the signed coupling converge

For the signed coupling, a stop `τ` of the driving filtration and a test `φ`, the predictable sums
`predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) B τ` of the blueprint converge
in probability, and in `L²` along the block-average sums (`exists_limit_predictableSum`).

The integrand is `-∫ φ P_u` read through the adapted factor of `N2_2Adapt` on a good event of full
measure (`chordPoisson_eq_pkW`); it is square integrable in time with the Green bound
`∫₀^∞ (∫ φ P_u)² du ≤ G_ℍ(φ, φ)` (`isIntegrand_coupling`, from `N2_2Green5.green_stage_le` and
monotone convergence up to the lifetime).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE

/-! ### The chordal kernel through the adapted factor -/

section Pathwise

variable {Ω : Type*} (X : Ω → Stage)

/-- The driver and the lifetime of the stages. -/
def drvW (X : Ω → Stage) : ℝ≥0 → Ω → ℝ := fun t ω => (X ω).W t
def drvζ (X : Ω → Stage) : Ω → ℝ≥0∞ := fun ω => (X ω).life

theorem chordPoisson_eq_pkW (G : Set Ω) {ω : Ω} (hω : ω ∈ G) {u : ℝ} (hu : 0 ≤ u) (z : ℂ) :
    chordPoisson (X ω).toDrive u.toNNReal z = -pkW (drvW X) (drvζ X) G u (z, ω) := by
  have hcu : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu
  have hlife : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life ↔ ENNReal.ofReal u < drvζ X ω := Iff.rfl
  have hrd : (X ω).toDrive.realDriver = Ito.rpath (drvW X · ω) := rfl
  have hiff : z ∈ IGBlueprint.H \ (X ω).toDrive.hull u.toNNReal ↔
      z ∈ QuantumZipper.H ∧ ENNReal.ofReal u < swallowTime (Ito.rpath (drvW X · ω)) z := by
    show z ∈ QuantumZipper.H \ fwdHull (X ω).toDrive.realDriver (u.toNNReal : ℝ) ↔ _
    rw [hcu, hrd]
    constructor
    · intro h; exact ⟨h.1, not_le.1 fun h' => h.2 ⟨h.1, h'⟩⟩
    · intro h; exact mem_compl_hull h.1 h.2
  have hmap : (X ω).toDrive.centered u.toNNReal z = fwdMap (Ito.rpath (drvW X · ω)) u z := by
    show fwdMap (X ω).toDrive.realDriver (u.toNNReal : ℝ) z = _
    rw [hcu, hrd]
  unfold chordPoisson pkW
  simp only [max_eq_left hu]
  split_ifs with h1 h2 h2
  · have hs := (hiff.1 h1.2).2
    rw [pk_eq_of_lt hs, im_two_div, hmap]; ring
  · exact absurd ⟨hω, hlife.1 h1.1, (hiff.1 h1.2).1⟩ h2
  · have hz : z ∈ QuantumZipper.H := h2.2.2
    have hs : ¬ ENNReal.ofReal u < swallowTime (Ito.rpath (drvW X · ω)) z :=
      fun hs => h1 ⟨hlife.2 h2.2.1, hiff.2 ⟨hz, hs⟩⟩
    rw [pk_eq_zero_of_le (not_lt.1 hs), neg_zero]
  · rw [neg_zero]

theorem against_chordPoisson_eq (G : Set Ω) {ω : Ω} (hω : ω ∈ G) {u : ℝ} (hu : 0 ≤ u) (φ : HTest) :
    against (chordPoisson (X ω).toDrive u.toNNReal) φ = -testPk (drvW X) (drvζ X) G φ ω u := by
  rw [against, testPk, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [chordPoisson_eq_pkW X G hω hu z]; ring

end Pathwise

/-! ### Monotone convergence up to the lifetime -/

theorem lintegral_Ioi_le_of_lt {f : ℝ → ℝ} (hf : Measurable f) {L : ℝ≥0∞} {K : ℝ}
    (h0 : ∀ u, 0 < u → L ≤ ENNReal.ofReal u → f u = 0)
    (hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) < L → ∫⁻ u in Ioc 0 (t : ℝ), ENNReal.ofReal (f u ^ 2) ≤ ENNReal.ofReal K) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (f u ^ 2) ≤ ENNReal.ofReal K := by
  set F : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (f u ^ 2) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hf.pow_const 2)
  let ι := {q : ℚ // 0 ≤ q ∧ ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < L}
  let g : ι → ℝ → ℝ≥0∞ := fun q => (Ioc (0 : ℝ) ((Real.toNNReal q.1 : ℝ≥0) : ℝ)).indicator F
  have hg : ∀ q, Measurable (g q) := fun q => hFm.indicator measurableSet_Ioc
  have hmono : ∀ a b : ι, Real.toNNReal a.1 ≤ Real.toNNReal b.1 → g a ≤ g b := fun a b hab =>
    indicator_le_indicator_of_subset (Ioc_subset_Ioc_right (by exact_mod_cast hab)) (fun _ => bot_le)
  have hdir : Directed (· ≤ ·) g := by
    intro a b
    rcases le_total (Real.toNNReal a.1) (Real.toNNReal b.1) with h | h
    · exact ⟨b, hmono a b h, le_rfl⟩
    · exact ⟨a, le_rfl, hmono b a h⟩
  have heq : ∀ u ∈ Ioi (0 : ℝ), F u = ⨆ q, g q u := by
    intro u hu
    refine le_antisymm ?_ (iSup_le fun q => indicator_le_self _ _ u)
    by_cases hL : ENNReal.ofReal u < L
    · obtain ⟨q, hq0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hL
      have hu' : u ≤ ((Real.toNNReal q : ℝ≥0) : ℝ) := by
        have := (ENNReal.ofReal_lt_ofReal_iff'.1 (show ENNReal.ofReal u < ENNReal.ofReal q from h1)).1
        rw [Real.coe_toNNReal _ (by exact_mod_cast hq0)]
        exact this.le
      refine le_trans (le_of_eq ?_) (le_iSup (fun q' : ι => g q' u) (⟨q, hq0, h2⟩ : ι))
      exact (indicator_of_mem (show u ∈ Ioc (0 : ℝ) ((Real.toNNReal q : ℝ≥0) : ℝ) from ⟨hu, hu'⟩) F).symm
    · simp only [hF, h0 u hu (not_lt.1 hL), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, ENNReal.ofReal_zero, zero_le]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq,
    lintegral_iSup_directed_of_measurable hg hdir]
  refine iSup_le fun q => ?_
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self]
  exact hb _ q.2.2

/-! ### The signed coupling -/

section Coupling

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The path conditions used below. -/
def PathGood (X : Ω → Stage) (ω : Ω) : Prop :=
  InteractingSLE.IsGeneratingTrace (X ω).W (X ω).life (X ω).η ∧
    ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life} ∧ (X ω).W 0 = 0

/-- A measurable event of full measure on which the path conditions hold. -/
def goodSet (P : Measure Ω) (X : Ω → Stage) : Set Ω := (toMeasurable P {ω | ¬ PathGood X ω})ᶜ

theorem goodSet_spec (hC : SignedCoupling q w P F X B h) :
    MeasurableSet (goodSet P X) ∧ P (goodSet P X)ᶜ = 0 ∧ ∀ ω ∈ goodSet P X, PathGood X ω := by
  refine ⟨(measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [goodSet, compl_compl, measure_toMeasurable]
    exact ae_iff.1 (N2_2FieldB.ae_path hC)
  · by_contra hn
    exact hω (subset_toMeasurable _ _ hn)

/-- The filtration where the noise is Brownian and the driver is adapted. -/
abbrev filt (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Filtration ℝ≥0 mΩ := usualAugmentation F P

theorem adaptedBefore_drv (hC : SignedCoupling q w P F X B h) :
    AdaptedBefore (filt F P) (drvζ X) (drvW X) :=
  Ito.adaptedBefore_mono (Ito.le_usualAugmentation F P) hC.2.1.1.2.1

theorem measurableSet_goodSet (hC : SignedCoupling q w P F X B h) :
    MeasurableSet[filt F P 0] (goodSet P X) := by
  obtain ⟨hm, h0, -⟩ := goodSet_spec hC
  have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := F) hm.compl h0 0
  simpa using this.compl

theorem contOn_goodSet (hC : SignedCoupling q w P F X B h) :
    ∀ ω ∈ goodSet P X, ContinuousOn (fun t => drvW X t ω) {t | (t : ℝ≥0∞) < drvζ X ω} :=
  fun ω hω => ((goodSet_spec hC).2.2 ω hω).2.1

/-- The time integrand: the tested chordal kernel read through the adapted factor. -/
def integrand (P : Measure Ω) (X : Ω → Stage) (φ : HTest) (ω : Ω) (u : ℝ) : ℝ :=
  -testPk (drvW X) (drvζ X) (goodSet P X) φ ω u

theorem measurable_testPk_section {𝓖 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    {G : Set Ω} (hGc : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω})
    (hW : AdaptedBefore 𝓖 ζ W) (hG : MeasurableSet[𝓖 0] G) {φ : ℂ → ℝ} (hφ : Measurable φ)
    (ω : Ω) : Measurable (testPk W ζ G φ ω) := by
  have hf : ∀ s : ℝ, Measurable fun z : ℂ => pkW W ζ G s (z, ω) := fun s => by
    have h1 := measurable_pkW_le hGc hW hG (t := s.toNNReal) (Real.le_coe_toNNReal s)
    exact @Measurable.comp ℂ (ℂ × Ω) ℝ _ ((borel ℂ).prod (𝓖 s.toNNReal)) _ _ _ h1
      (@measurable_prodMk_right ℂ Ω _ (𝓖 s.toNNReal) ω)
  have hj : Measurable fun p : ℝ × ℂ => pkW W ζ G p.1 (p.2, ω) :=
    measurable_uncurry_of_rightCont (f := fun u z => pkW W ζ G u (z, ω)) hf
      (fun z s => rightCont_pkW hGc (z, ω) s)
  have hJ : Measurable fun p : ℝ × ℂ => φ p.2 * pkW W ζ G p.1 (p.2, ω) :=
    (hφ.comp measurable_snd).mul hj
  exact hJ.stronglyMeasurable.integral_prod_right'.measurable

theorem testPk_of_notMem {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G : Set Ω} {φ : ℂ → ℝ} {ω : Ω}
    (hω : ω ∉ G) (u : ℝ) : testPk W ζ G φ ω u = 0 := by
  simp [testPk, pkW, hω]

theorem testPk_of_le {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G : Set Ω} {φ : ℂ → ℝ} {ω : Ω} {u : ℝ}
    (hu : ζ ω ≤ ENNReal.ofReal u) : testPk W ζ G φ ω u = 0 := by
  have : ∀ z, pkW W ζ G u (z, ω) = 0 := fun z => by
    simp only [pkW]
    split_ifs with h
    · exact absurd h.2.1 (not_lt.2 hu)
    · rfl
  simp [testPk, this]

theorem greenCov_self_nonneg (φ : HTest) : 0 ≤ greenCov (points hWin) φ φ := by
  have hpsd := QuantumZipper.K3.zeroGFFTestCov_psd (U := QuantumZipper.H) QuantumZipper.isOpen_H subset_rfl (n := 1)
    (fun _ => toTF φ) (fun _ => 1)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at hpsd
  exact hpsd

/-- **The integrand is admissible for the predictable sums**, with the Green bound. -/
theorem isIntegrand_coupling (hC : SignedCoupling q w P F X B h) (φ : HTest) :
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

end Coupling

end IGBlueprint.Lib.N2_2Integrand

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The event where the Brownian paths are continuous (measurable, of full measure). -/
def contSet (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : Set Ω :=
  (toMeasurable P {ω | ¬ Continuous (B · ω)})ᶜ

theorem contSet_spec (hC : SignedCoupling q w P F X B h) :
    MeasurableSet (contSet P B) ∧ P (contSet P B)ᶜ = 0 ∧ ∀ ω ∈ contSet P B, Continuous (B · ω) := by
  refine ⟨(measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [contSet, compl_compl, measure_toMeasurable]
    exact ae_iff.1 hC.2.1.1.1.1.cont
  · by_contra hn
    exact hω (subset_toMeasurable _ _ hn)

/-- **The predictable sums of the signed coupling converge**, in probability, and their block-average
versions in `L²`. -/
theorem exists_limit_predictableSum (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (φ : HTest) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      Tendsto (fun n => eLpNorm (predSum (stoppedProcess (WholeField.noiseOn B (contSet P B)) τ)
        (integrand P X φ) n - I) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) B τ)
        atTop I := by
  have : IsProbabilityMeasure P := hC.1
  have hE := hC.2.1.1
  have hB := Ito.isFilteredBrownianReal_usualAugmentation hE.1
  obtain ⟨hBm, hB0, hBc⟩ := contSet_spec hC
  have hτ' : IsStoppingTime (usualAugmentation F P) τ :=
    Ito.isStoppingTime_usualAugmentation_of_drivingFiltration hE r hτ
  have hX := isSqMart_stoppedNoise hB
    (fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t) hBm hB0 hBc hτ'
  have hτm : Measurable τ := hτ'.measurable'
  obtain ⟨I, hI, hL2, hIm⟩ := hX.exists_limit_predSum hτm (isIntegrand_coupling hC φ)
  refine ⟨I, hI, hL2, hIm.congr_left fun n => ?_⟩
  obtain ⟨-, hG0, -⟩ := goodSet_spec hC
  have hgood : ∀ᵐ ω ∂P, ω ∈ goodSet P X ∩ contSet P B := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null hG0 hB0)
    simp only [mem_ofPred_eq, mem_inter_iff, not_and_or] at hω
    exact hω
  filter_upwards [hgood] with ω hω
  rw [predictableSum_eq_predSum _ B (contSet P B) τ n hω.2]
  simp only [predSum, elemSum, coef]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold N2_2Avg.avgB
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  have hle : N2_2Avg.grid n (i - 1) ≤ N2_2Avg.grid n i := by
    unfold N2_2Avg.grid
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le i 1)
      (inv_nonneg.2 (by positivity))
  rw [uIoc_of_le hle] at hu
  have hu0 : 0 ≤ u := (N2_2Avg.grid_nonneg n (i - 1)).trans hu.1.le
  simp only [integrand, against_chordPoisson_eq X (goodSet P X) hω.1 hu0]

end IGBlueprint.Lib.N2_2Integrand
