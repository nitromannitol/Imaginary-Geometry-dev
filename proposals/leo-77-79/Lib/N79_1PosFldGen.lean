import IGBlueprint.Lib.N31_1FinN2Cm
import Mathlib.Probability.Martingale.Convergence

/-!
# Comparison of Gaussian fields with a square bound: the general part

* `shift_lim`: the zero boundary field of `U`, read in `V`, against the same field plus a function `d`, which on a sequence of windows
  exhausting `V` agrees with smooth functions of compact support in `U` and energy at most `E`. The bound is for all measurable functions of
  the field, so it passes to products.
* `pair_sq`: two independent fields at once.
Nothing here depends on the cut; `U` need not be bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Gen

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper.CameronMartin N25_2 N31_1Fin

/-! ### One smooth shift -/

variable {W : Window}

theorem sq_of_half {x a b : ℝ≥0∞} (h : x ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) : x ^ 2 ≤ a * b := by
  refine (pow_le_pow_left' h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- The law of the shifted field is a tilt of the law of the field. -/
theorem map_shift (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {μ : Measure (Fld W)} [IsProbabilityMeasure μ] (hh : IsZeroBoundaryGFF W id μ) (f : MarkovZB.zsSub (W : Set ℂ)) :
    μ.map (· + regular W f.1) = tiltMeasure (fun (φ : Test W) (ω : Fld W) => ω φ) μ (MQ.cmSigma f) := by
  set X : Test W → Fld W → ℝ := fun φ ω => ω φ with hXdef
  have hX : IsZBGFFProcess W X μ := hh.process
  have hloc : LocallyIntegrableOn f.1 (points W) := f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hadd := measurable_add_fld (regular W f.1)
  have hpath : Measurable fun (ω : Fld W) (j : Test W) => X j ω := measurable_ev
  have hcm := MQ.map_tiltMeasure_cmSigma hadm hne hX f
  have hpath' : Measurable fun (ω : Fld W) (j : Test W) => X j ω + ∫ x, f.1 x * j x :=
    measurable_pi_iff.2 fun j => (hX.measurable j).add_const _
  ext A hA
  rcases hA with ⟨B, hB, rfl⟩
  change μ.map (· + regular W f.1) (ev ⁻¹' B) = tiltMeasure X μ (MQ.cmSigma f) (ev ⁻¹' B)
  rw [Measure.map_apply hadd (measurable_ev hB)]
  have h1 := congrArg (fun m : Measure (Test W → ℝ) => m B) hcm
  rw [Measure.map_apply hpath hB, Measure.map_apply hpath' hB] at h1
  refine Eq.trans ?_ h1.symm
  congr 1
  ext ω
  show ev (ω + regular W f.1) ∈ B ↔ (fun j => X j ω + ∫ x, f.1 x * j x) ∈ B
  have : ev (ω + regular W f.1) = fun j => X j ω + ∫ x, f.1 x * j x := by
    funext j
    show (ω + regular W f.1) j = ω j + ∫ x, f.1 x * j x
    rw [show (ω + regular W f.1) j = ω j + regular W f.1 j from rfl, regular_apply hloc]
  rw [this]

/-- **Cameron-Martin with Cauchy-Schwarz, for functions.** -/
theorem shift_fun (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {μ : Measure (Fld W)} [IsProbabilityMeasure μ] (hh : IsZeroBoundaryGFF W id μ) (f : MarkovZB.zsSub (W : Set ℂ))
    {g : Fld W → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ T, g (T + regular W f.1) ∂μ) ^ 2 ≤
      ENNReal.ofReal (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1)) * ∫⁻ T, g T ^ 2 ∂μ := by
  have hX : IsZBGFFProcess W (fun (φ : Test W) (ω : Fld W) => ω φ) μ := hh.process
  set X : Test W → Fld W → ℝ := fun φ ω => ω φ
  set σ := MQ.cmSigma f
  set D := tiltDensity X μ σ with hD
  have hDm : Measurable D := measurable_tiltDensity hX.gaussian hX.measurable σ
  have hDe : Measurable fun ω => ENNReal.ofReal (D ω) := hDm.ennreal_ofReal
  have hv : covNorm X μ σ = QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1 := MQ.covNorm_cmSigma hadm hX f
  obtain ⟨hD2i, hD2⟩ := integral_tiltDensity_sq hX.gaussian hX.measurable hX.centered σ
  have e1 : ∫⁻ T, g (T + regular W f.1) ∂μ = ∫⁻ ω, ENNReal.ofReal (D ω) * g ω ∂μ := by
    rw [← lintegral_map (f := g) hg (measurable_add_fld (regular W f.1)), map_shift hadm hne hh f, tiltMeasure]
    exact lintegral_withDensity_eq_lintegral_mul _ hDe hg
  have e3 : ∫⁻ ω, ENNReal.ofReal (D ω) ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1)) := by
    rw [← hv, ← hD2, ofReal_integral_eq_lintegral_ofReal hD2i (Eventually.of_forall fun ω => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    have h0 : 0 ≤ D ω := (Real.exp_pos _).le
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow h0]
  have hh2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two hDe.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply] at hh2
  rw [e3] at hh2
  rw [e1]
  simpa only [ENNReal.rpow_two] using sq_of_half hh2

theorem neg_energy (f : MarkovZB.zsSub (W : Set ℂ)) :
    QuantumZipper.dirichletEnergyOn (W : Set ℂ) (-f).1 = QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1 := by
  unfold QuantumZipper.dirichletEnergyOn
  have : ∀ z, ‖fderiv ℝ (-f).1 z‖ = ‖fderiv ℝ f.1 z‖ := fun z => by
    show ‖fderiv ℝ (-f.1) z‖ = _
    rw [fderiv_neg, norm_neg]
  simp only [this]

/-- The field against the shifted field. -/
theorem shift_fun' (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {μ : Measure (Fld W)} [IsProbabilityMeasure μ] (hh : IsZeroBoundaryGFF W id μ) (f : MarkovZB.zsSub (W : Set ℂ))
    {g : Fld W → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ T, g T ∂μ) ^ 2 ≤
      ENNReal.ofReal (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1)) * ∫⁻ T, g (T + regular W f.1) ^ 2 ∂μ := by
  have h := shift_fun hadm hne hh (-f) (hg.comp (measurable_add_fld (regular W f.1)))
  have hl : LocallyIntegrableOn f.1 (points W) := f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hl' : LocallyIntegrableOn (-f).1 (points W) := (-f).2.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have e2 : regular W (-f).1 + regular W f.1 = 0 := by
    refine fld_ext fun φ => ?_
    show regular W (-f).1 φ + regular W f.1 φ = 0
    rw [regular_apply hl, regular_apply hl']
    show (∫ z, -f.1 z * φ z) + _ = 0
    simp only [neg_mul, integral_neg, neg_add_cancel]
  simpa only [neg_energy, Function.comp_apply, add_assoc, e2, add_zero] using h

/-! ### A shift which is not smooth up to the edge -/

/-- The records of the field in `A n`, as a filtration. -/
def seen {V : Window} (A : ℕ → Window) (hA : ∀ n, A n ≤ V) (hm : Monotone A) : Filtration ℕ (inferInstance : MeasurableSpace (Fld V)) where
  seq n := MeasurableSpace.comap (restrictField (A n)) inferInstance
  mono' := by
    rintro n m h _ ⟨B, hB, rfl⟩
    refine ⟨restrictField (A n) ⁻¹' B, measurable_restrictField (hm h) hB, ?_⟩
    ext T
    simp only [mem_preimage, restr_restr (hA m) (hm h)]
  le' n := (measurable_restrictField (hA n)).comap_le

theorem seen_all {V : Window} {A : ℕ → Window} (hA : ∀ n, A n ≤ V) (hm : Monotone A)
    (hex : ∀ φ : Test V, ∃ n, tsupport (φ : ℂ → ℝ) ⊆ (A n : Set ℂ)) :
    (⨆ n, seen A hA hm n) = (inferInstance : MeasurableSpace (Fld V)) := by
  refine le_antisymm (iSup_le fun n => (seen A hA hm).le n) ?_
  have h : @Measurable _ _ (⨆ n, seen A hA hm n) _ (id : Fld V → Fld V) := by
    refine (@measurable_distOn_iff V _ (⨆ n, seen A hA hm n) id).2 fun φ => ?_
    obtain ⟨n, hn⟩ := hex φ
    let φ' : Test (A n) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hn⟩
    have e : InteractingSLE.GFF.testIncl (A n) V φ' = φ := by
      ext z; rw [InteractingSLE.GFF.coe_testIncl (hA n)]; rfl
    intro s hs
    refine le_iSup (fun n => (seen A hA hm : ℕ → MeasurableSpace (Fld V)) n) n _
      ⟨(fun T : Fld (A n) => T φ') ⁻¹' s, measurable_distOn_apply φ' hs, ?_⟩
    ext T
    show restrictField (A n) T φ' ∈ s ↔ T φ ∈ s
    rw [restr_apply (hA n), e]
  exact fun s hs => h hs

theorem eq_of_seen {X Y : Type*} {mY : MeasurableSpace Y} {R : X → Y} {g : X → ℝ} (hg : @Measurable _ _ (mY.comap R) _ g)
    {a b : X} (h : R a = R b) : g a = g b := by
  obtain ⟨B, -, hB⟩ := hg (measurableSet_singleton (g b))
  have : a ∈ R ⁻¹' B := by
    rw [mem_preimage, h, ← mem_preimage, hB]; rfl
  rw [hB] at this
  exact this

/-- **The shift by a limit.** -/
theorem shift_lim {U V : Window} (hadm : ZBAdmissible U) (hne : (points U).Nonempty) (hVU : V ≤ U) {d : ℂ → ℝ}
    (hd : LocallyIntegrableOn d (points V)) {A : ℕ → Window} (hA : ∀ n, A n ≤ V) (hm : Monotone A)
    (hex : ∀ φ : Test V, ∃ n, tsupport (φ : ℂ → ℝ) ⊆ (A n : Set ℂ)) {E : ℝ}
    (hf : ∀ n, ∃ f ∈ QuantumZipper.zeroSpace (U : Set ℂ), (∀ z ∈ A n, f z = d z) ∧ QuantumZipper.dirichletEnergyOn (U : Set ℂ) f ≤ E)
    {g : Fld V → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ T, g (restrictField V T) ∂gffLaw U fun _ => 0) ^ 2 ≤
      ENNReal.ofReal (Real.exp E) * ∫⁻ T, g (restrictField V T + regular V d) ^ 2 ∂gffLaw U fun _ => 0 := by
  have hZ := isZeroBoundaryGFF_gffLaw_zero hadm
  have hP : IsProbabilityMeasure (gffLaw U fun _ => 0) := isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
  set μ := gffLaw U fun _ => 0
  have hR : Measurable (restrictField V : Fld U → Fld V) := measurable_restrictField hVU
  have hRd : Measurable fun T : Fld U => restrictField V T + regular V d := (measurable_add_fld _).comp hR
  set K := ENNReal.ofReal (Real.exp E) with hK
  -- functions which see one window only
  have key : ∀ n, ∀ u : Fld V → ℝ, @Measurable _ _ (seen A hA hm n) _ u →
      (∫⁻ T, ENNReal.ofReal |u (restrictField V T)| ∂μ) ^ 2 ≤
        K * ∫⁻ T, ENNReal.ofReal |u (restrictField V T + regular V d)| ^ 2 ∂μ := by
    intro n u hu
    obtain ⟨f, hf0, hfd, hfE⟩ := hf n
    have hu' : Measurable u := hu.mono ((seen A hA hm).le n) le_rfl
    have hfl : LocallyIntegrableOn f (points U) := hf0.1.continuous.locallyIntegrable.locallyIntegrableOn _
    have h1 := shift_fun' hadm hne hZ ⟨f, hf0⟩ (g := fun T => ENNReal.ofReal |u (restrictField V T)|)
      ((hu'.comp hR).abs.ennreal_ofReal)
    have e : ∀ T : Fld U, u (restrictField V (T + regular U f)) = u (restrictField V T + regular V d) := fun T => by
      refine eq_of_seen hu ?_
      refine fld_ext fun φ => ?_
      rw [restr_restr hVU (hA n), restr_apply ((hA n).trans hVU), restr_apply (hA n)]
      show T _ + regular U f _ = restrictField V T _ + regular V d _
      rw [restr_apply hVU, regular_apply hfl, regular_apply hd, InteractingSLE.GFF.coe_testIncl ((hA n).trans hVU),
        InteractingSLE.GFF.coe_testIncl (hA n)]
      congr 1
      · congr 1
        ext z
        rw [InteractingSLE.GFF.coe_testIncl ((hA n).trans hVU), InteractingSLE.GFF.coe_testIncl hVU,
          InteractingSLE.GFF.coe_testIncl (hA n)]
      · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
        · simp only
          rw [hfd z (φ.tsupport_subset hz)]
        · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    simp only [e] at h1
    refine h1.trans ?_
    gcongr
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hfE)
  -- bounded functions
  have bdd : ∀ u : Fld V → ℝ, Measurable u → (∃ C, ∀ x, |u x| ≤ C) →
      (∫⁻ T, ENNReal.ofReal |u (restrictField V T)| ∂μ) ^ 2 ≤
        K * ∫⁻ T, ENNReal.ofReal |u (restrictField V T + regular V d)| ^ 2 ∂μ := by
    rintro u hu ⟨C, hC⟩
    have hp0 : IsProbabilityMeasure (μ.map (restrictField V)) := inferInstance
    have hp1 : IsProbabilityMeasure (μ.map fun T => restrictField V T + regular V d) := inferInstance
    set ν := μ.map (restrictField V) + μ.map fun T => restrictField V T + regular V d with hν
    have hi : Integrable u ν := Integrable.of_bound hu.aestronglyMeasurable C (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hC x)
    have hlim : ∀ᵐ x ∂ν, Tendsto (fun n => (ν[u | seen A hA hm n]) x) atTop (𝓝 (u x)) := by
      refine hi.tendsto_ae_condExp ?_
      rw [seen_all hA hm hex]
      exact hu.stronglyMeasurable
    have hbd : ∀ᵐ x ∂ν, ∀ n, |(ν[u | seen A hA hm n]) x| ≤ C := by
      refine ae_all_iff.2 fun n => ?_
      exact ae_bdd_abs_condExp_of_ae_bdd_abs (m := seen A hA hm n) (μ := ν) (R := C) (f := u) (Eventually.of_forall hC)
    set w : ℕ → Fld V → ℝ := fun n => ν[u | seen A hA hm n]
    have hwm : ∀ n, @Measurable _ _ (seen A hA hm n) _ (w n) := fun n => stronglyMeasurable_condExp.measurable
    have hwm' : ∀ n, Measurable (w n) := fun n => (hwm n).mono ((seen A hA hm).le n) le_rfl
    have hae := ae_add_measure_iff.1 (hlim.and hbd)
    have h0 := ae_of_ae_map hR.aemeasurable hae.1
    have h1 := ae_of_ae_map hRd.aemeasurable hae.2
    have t0 : Tendsto (fun n => ∫⁻ T, ENNReal.ofReal |w n (restrictField V T)| ∂μ) atTop
        (𝓝 (∫⁻ T, ENNReal.ofReal |u (restrictField V T)| ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal C) (fun n => ((hwm' n).comp hR).abs.ennreal_ofReal)
        (fun n => ?_) (by simp) ?_
      · filter_upwards [h0] with T hT using ENNReal.ofReal_le_ofReal (hT.2 n)
      · filter_upwards [h0] with T hT using (ENNReal.continuous_ofReal.tendsto _).comp hT.1.abs
    have t1 : Tendsto (fun n => ∫⁻ T, ENNReal.ofReal |w n (restrictField V T + regular V d)| ^ 2 ∂μ) atTop
        (𝓝 (∫⁻ T, ENNReal.ofReal |u (restrictField V T + regular V d)| ^ 2 ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal C ^ 2)
        (fun n => (((hwm' n).comp hRd).abs.ennreal_ofReal).pow_const 2) (fun n => ?_) (by simp) ?_
      · filter_upwards [h1] with T hT using pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hT.2 n)) 2
      · filter_upwards [h1] with T hT using
          ((ENNReal.continuous_pow 2).tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp hT.1.abs)
    exact le_of_tendsto_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp t0)
      (ENNReal.Tendsto.const_mul t1 (Or.inr ENNReal.ofReal_ne_top)) fun n => key n _ (hwm n)
  -- monotone limit
  have hcut : ∀ n : ℕ, (∫⁻ T, min (g (restrictField V T)) n ∂μ) ^ 2 ≤
      K * ∫⁻ T, g (restrictField V T + regular V d) ^ 2 ∂μ := by
    intro n
    have hfin : ∀ x, min (g x) (n : ℝ≥0∞) ≠ ⊤ := fun x => ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
    have e : ∀ x, ENNReal.ofReal |(min (g x) (n : ℝ≥0∞)).toReal| = min (g x) n := fun x => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin x)]
    have h := bdd (fun x => (min (g x) (n : ℝ≥0∞)).toReal) (hg.min measurable_const).ennreal_toReal ⟨n, fun x => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right _ _)).trans (by simp)⟩
    simp only [e] at h
    refine h.trans ?_
    gcongr
    exact min_le_left _ _
  have hsup : Tendsto (fun n : ℕ => ∫⁻ T, min (g (restrictField V T)) n ∂μ) atTop (𝓝 (∫⁻ T, g (restrictField V T) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ((hg.comp hR).min measurable_const).aemeasurable) ?_ ?_
    · exact Eventually.of_forall fun T n m h => min_le_min_left _ (by exact_mod_cast h)
    · refine Eventually.of_forall fun T => ?_
      have := (tendsto_const_nhds (x := g (restrictField V T))).min ENNReal.tendsto_nat_nhds_top
      simpa using this
  exact le_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp hsup) hcut

/-! ### Two independent fields -/

/-- The square bound for functions passes to a product. -/
theorem pair_sq {X Y S T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {a a' : X → S} {b b' : Y → T} (ha : Measurable a) (ha' : Measurable a')
    (hb : Measurable b) (hb' : Measurable b') {A B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h1 : ∀ g : S → ℝ≥0∞, Measurable g → (∫⁻ x, g (a x) ∂μ) ^ 2 ≤ A * ∫⁻ x, g (a' x) ^ 2 ∂μ)
    (h2 : ∀ g : T → ℝ≥0∞, Measurable g → (∫⁻ y, g (b y) ∂ν) ^ 2 ≤ B * ∫⁻ y, g (b' y) ^ 2 ∂ν)
    {E : Set (S × T)} (hE : MeasurableSet E) :
    (μ.prod ν) {z | (a z.1, b z.2) ∈ E} ^ 2 ≤ A * B * (μ.prod ν) {z | (a' z.1, b' z.2) ∈ E} := by
  have hm : Measurable (E.indicator (1 : S × T → ℝ≥0∞)) := measurable_one.indicator hE
  have e : ∀ (c : X → S) (c' : Y → T), Measurable c → Measurable c' →
      (μ.prod ν) {z | (c z.1, c' z.2) ∈ E} = ∫⁻ x, ∫⁻ y, E.indicator 1 (c x, c' y) ∂ν ∂μ := by
    intro c c' hc hc'
    have hS : MeasurableSet {z : X × Y | (c z.1, c' z.2) ∈ E} := ((hc.comp measurable_fst).prodMk (hc'.comp measurable_snd)) hE
    rw [Measure.prod_apply hS]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator_one (hS.preimage measurable_prodMk_left)]
    rfl
  rw [e a b ha hb, e a' b' ha' hb']
  have hG : Measurable fun s : S => ∫⁻ y, E.indicator (1 : S × T → ℝ≥0∞) (s, b y) ∂ν :=
    (hm.comp (measurable_fst.prodMk (hb.comp measurable_snd))).lintegral_prod_right'
  refine (h1 _ hG).trans ?_
  rw [mul_assoc]
  gcongr
  rw [← lintegral_const_mul' _ _ hB]
  refine lintegral_mono fun x => (h2 _ (hm.comp measurable_prodMk_left)).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun y => ?_
  show (E.indicator (1 : S × T → ℝ≥0∞) (a' x, b' y)) ^ 2 = E.indicator 1 (a' x, b' y)
  by_cases h : (a' x, b' y) ∈ E
  · rw [indicator_of_mem h, Pi.one_apply, one_pow]
  · rw [indicator_of_notMem h, zero_pow two_ne_zero]

end IGBlueprint.Lib.N79_1Pos.Gen
