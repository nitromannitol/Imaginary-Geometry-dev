import IGBlueprint.Lib.N31_1FinN2En
import IGBlueprint.Lib.N25_2Far
import IGBlueprint.Lib.N25_2Markov

/-!
# Node 31.1, piece N2: Cameron–Martin up to the real line

`shift_sq`: for the Dirichlet field on a window and a smooth shift with compact support, the chance of a set is
controlled by the chance of the shifted set and the energy. `cm_set`, `cm_fun`: the same for a shift by a harmonic
function `d` with finite `Qe d`, for the field read on the half disc of radius `2` up to the real line; the shift is
approximated by the cut-off functions of `exists_cut`, which agree with `d` above the height `1 / n`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real symmDiff

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper.CameronMartin N25_2

variable {W : Window}

theorem shift_fwd (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {μ : Measure (Fld W)} [IsProbabilityMeasure μ] (hh : IsZeroBoundaryGFF W id μ)
    (f : MarkovZB.zsSub (W : Set ℂ)) {A : Set (Fld W)} (hA : MeasurableSet A) :
    μ ((· + regular W f.1) ⁻¹' A) ^ 2 ≤
      ENNReal.ofReal (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1)) * μ A := by
  set X : Test W → Fld W → ℝ := fun φ ω => ω φ with hXdef
  have hX : IsZBGFFProcess W X μ := hh.process
  have hloc : LocallyIntegrableOn f.1 (points W) :=
    f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hadd := measurable_add_fld (regular W f.1)
  rcases hA with ⟨B, hB, rfl⟩
  have hpath : Measurable fun (ω : Fld W) (j : Test W) => X j ω := measurable_ev
  have hcm := MQ.map_tiltMeasure_cmSigma hadm hne hX f
  set σ := MQ.cmSigma f
  set D := tiltDensity X μ σ with hD
  have hDm : Measurable D := measurable_tiltDensity hX.gaussian hX.measurable σ
  have hpath' : Measurable fun (ω : Fld W) (j : Test W) => X j ω + ∫ x, f.1 x * j x :=
    measurable_pi_iff.2 fun j => (hX.measurable j).add_const _
  have e1 : μ ((· + regular W f.1) ⁻¹' (ev ⁻¹' B)) = tiltMeasure X μ σ (ev ⁻¹' B) := by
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
  have hS : MeasurableSet (ev (W := W) ⁻¹' B) := measurable_ev hB
  have hv : covNorm X μ σ = QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1 :=
    MQ.covNorm_cmSigma hadm hX f
  obtain ⟨hD2i, hD2⟩ := integral_tiltDensity_sq hX.gaussian hX.measurable hX.centered σ
  have hDe : Measurable fun ω => ENNReal.ofReal (D ω) := hDm.ennreal_ofReal
  have e2 : tiltMeasure X μ σ (ev ⁻¹' B) =
      ∫⁻ ω, ENNReal.ofReal (D ω) * (ev ⁻¹' B).indicator 1 ω ∂μ := by
    rw [tiltMeasure, withDensity_apply _ hS, ← lintegral_indicator hS]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ ev ⁻¹' B
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, mul_one]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  have hh2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    (Real.HolderConjugate.two_two) hDe.aemeasurable
    ((measurable_one.indicator hS).aemeasurable (μ := μ) :
      AEMeasurable ((ev (W := W) ⁻¹' B).indicator (1 : Fld W → ℝ≥0∞)) μ)
  have e3 : ∫⁻ ω, ENNReal.ofReal (D ω) ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1)) := by
    rw [← hv, ← hD2, ofReal_integral_eq_lintegral_ofReal hD2i (Eventually.of_forall fun ω => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    have h0 : 0 ≤ D ω := (Real.exp_pos _).le
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow h0]
  have e4 : ∫⁻ ω, ((ev (W := W) ⁻¹' B).indicator (1 : Fld W → ℝ≥0∞) ω) ^ (2 : ℝ) ∂μ = μ (ev ⁻¹' B) := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ ev ⁻¹' B
    · rw [indicator_of_mem h, Pi.one_apply, ENNReal.one_rpow]
    · rw [indicator_of_notMem h, ENNReal.zero_rpow_of_pos two_pos]
  change μ ((· + regular W f.1) ⁻¹' (ev ⁻¹' B)) ^ 2 ≤ _ * μ (ev ⁻¹' B)
  rw [e1, e2]
  simp only [Pi.mul_apply] at hh2
  rw [e3, e4] at hh2
  refine (pow_le_pow_left' hh2 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- The chance of a set is controlled by the chance of the shifted set. -/
theorem shift_sq (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {μ : Measure (Fld W)} [IsProbabilityMeasure μ] (hh : IsZeroBoundaryGFF W id μ)
    (f : MarkovZB.zsSub (W : Set ℂ)) {A : Set (Fld W)} (hA : MeasurableSet A) :
    μ A ^ 2 ≤ ENNReal.ofReal (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1)) *
      μ ((· + regular W f.1) ⁻¹' A) := by
  have h := shift_fwd hadm hne hh (-f) (measurable_add_fld (regular W f.1) hA)
  have e1 : QuantumZipper.dirichletEnergyOn (W : Set ℂ) (-f).1 =
      QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1 := by
    unfold QuantumZipper.dirichletEnergyOn
    have : ∀ z, ‖fderiv ℝ (-f).1 z‖ = ‖fderiv ℝ f.1 z‖ := fun z => by
      show ‖fderiv ℝ (-f.1) z‖ = _
      rw [fderiv_neg, norm_neg]
    simp only [this]
  have hl : LocallyIntegrableOn f.1 (points W) :=
    f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hl' : LocallyIntegrableOn (-f).1 (points W) :=
    (-f).2.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have e2 : regular W (-f).1 + regular W f.1 = 0 := by
    refine fld_ext fun φ => ?_
    show regular W (-f).1 φ + regular W f.1 φ = 0
    rw [regular_apply hl, regular_apply hl']
    show (∫ z, -f.1 z * φ z) + _ = 0
    simp only [neg_mul, integral_neg, neg_add_cancel]
  have e3 : (· + regular W (-f).1) ⁻¹' ((· + regular W f.1) ⁻¹' A) = A := by
    ext T
    show T + regular W (-f).1 + regular W f.1 ∈ A ↔ T ∈ A
    rw [add_assoc, e2, add_zero]
  rwa [e1, e3] at h

/-! ### Up to the real line -/

theorem hcap_coe (r : ℝ) : ((hCap r : Window) : Set ℂ) = halfDisk r := (isOpen_hd r).interior_eq

theorem mem_hcap {r : ℝ} {z : ℂ} : z ∈ (hCap r : Window) ↔ z ∈ halfDisk r := by
  rw [← SetLike.mem_coe, hcap_coe]

theorem hcap_le {r s : ℝ} (h : r ≤ s) : hCap r ≤ hCap s := by
  intro z hz
  have h1 : z ∈ halfDisk r := mem_hcap.1 hz
  exact mem_hcap.2 ⟨h1.1, ball_subset_ball h h1.2⟩

/-- The part of the half disc of radius `2` above the height `1 / (n + 1)`. -/
def above (n : ℕ) : Window :=
  ⟨halfDisk 2 ∩ {z | 1 / ((n : ℝ) + 1) < z.im},
    (isOpen_hd 2).inter (isOpen_lt continuous_const Complex.continuous_im)⟩

theorem above_le (n : ℕ) : above n ≤ hCap 2 := fun z hz => by
  exact mem_hcap.2 hz.1

theorem above_mono {n m : ℕ} (h : n ≤ m) : above n ≤ above m := fun z hz => by
  have h1 : (n : ℝ) ≤ m := by exact_mod_cast h
  have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨hz.1, h2.trans_lt hz.2⟩

theorem exists_above (φ : Test (hCap 2)) : ∃ n, tsupport (φ : ℂ → ℝ) ⊆ (above n : Set ℂ) := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  have hs : tsupport (φ : ℂ → ℝ) ⊆ halfDisk 2 := (hcap_coe 2) ▸ φ.tsupport_subset
  refine hK.elim_directed_cover (fun n => (above n : Set ℂ)) (fun n => (above n).isOpen) ?_
    (Monotone.directed_le fun n m h => above_mono h)
  intro z hz
  have h0 : 0 < z.im := (mem_hd.1 (hs hz)).1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  exact mem_iUnion.2 ⟨n, hs hz, hn⟩

theorem restr_restr {U V W : Window} (h1 : V ≤ U) (h2 : W ≤ V) (T : Fld U) :
    restrictField W (restrictField V T) = restrictField W T := by
  refine fld_ext fun φ => ?_
  rw [restrictField_eq h2, restrictField_eq h1, restrictField_eq (h2.trans h1)]
  simp only [InteractingSLE.GFF.restrictDist_apply]
  congr 1
  ext z
  rw [InteractingSLE.GFF.coe_testIncl h1, InteractingSLE.GFF.coe_testIncl h2,
    InteractingSLE.GFF.coe_testIncl (h2.trans h1)]

theorem restr_apply {U V : Window} (h : V ≤ U) (T : Fld U) (φ : Test V) :
    restrictField V T φ = T (InteractingSLE.GFF.testIncl V U φ) := by
  rw [restrictField_eq h, InteractingSLE.GFF.restrictDist_apply]

/-- The sets which read the field on `above n` for some `n`. -/
def Cyl : Set (Set (Fld (hCap 2))) :=
  {A | ∃ n, ∃ B : Set (Fld (above n)), MeasurableSet B ∧ A = restrictField (above n) ⁻¹' B}

theorem cyl_lift {A : Set (Fld (hCap 2))} {n m : ℕ} (h : n ≤ m) {B : Set (Fld (above n))}
    (hB : MeasurableSet B) (hA : A = restrictField (above n) ⁻¹' B) :
    ∃ B' : Set (Fld (above m)), MeasurableSet B' ∧ A = restrictField (above m) ⁻¹' B' := by
  refine ⟨restrictField (above n) ⁻¹' B, measurable_restrictField (above_mono h) hB, ?_⟩
  rw [hA]
  ext T
  simp only [mem_preimage, restr_restr (above_le m) (above_mono h)]

theorem cyl_ring : IsSetRing Cyl where
  empty_mem := ⟨0, ∅, MeasurableSet.empty, rfl⟩
  union_mem := by
    rintro _ _ ⟨n, B, hB, h1⟩ ⟨m, B', hB', h2⟩
    obtain ⟨C, hC, e1⟩ := cyl_lift (le_max_left n m) hB h1
    obtain ⟨C', hC', e2⟩ := cyl_lift (le_max_right n m) hB' h2
    exact ⟨max n m, C ∪ C', hC.union hC', by rw [e1, e2]; rfl⟩
  sdiff_mem := by
    rintro _ _ ⟨n, B, hB, h1⟩ ⟨m, B', hB', h2⟩
    obtain ⟨C, hC, e1⟩ := cyl_lift (le_max_left n m) hB h1
    obtain ⟨C', hC', e2⟩ := cyl_lift (le_max_right n m) hB' h2
    exact ⟨max n m, C \ C', hC.diff hC', by rw [e1, e2]; rfl⟩

theorem cyl_gen : (inferInstance : MeasurableSpace (Fld (hCap 2))) = MeasurableSpace.generateFrom Cyl := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have h : @Measurable _ _ (MeasurableSpace.generateFrom Cyl) _ (id : Fld (hCap 2) → Fld (hCap 2)) := by
      refine (@measurable_distOn_iff (hCap 2) _ (MeasurableSpace.generateFrom Cyl) id).2 fun φ => ?_
      obtain ⟨n, hn⟩ := exists_above φ
      let φ' : Test (above n) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hn⟩
      have e : InteractingSLE.GFF.testIncl (above n) (hCap 2) φ' = φ := by
        ext z; rw [InteractingSLE.GFF.coe_testIncl (above_le n)]; rfl
      intro s hs
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨n, (fun T : Fld (above n) => T φ') ⁻¹' s, measurable_distOn_apply φ' hs, ?_⟩
      ext T
      show T φ ∈ s ↔ restrictField (above n) T φ' ∈ s
      rw [restr_apply (above_le n), e]
    exact fun s hs => h hs
  · rintro _ ⟨n, B, hB, rfl⟩
    exact measurable_restrictField (above_le n) hB

/-- **Cameron–Martin up to the real line**, for sets. -/
theorem cm_set : ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : ℝ, 4 ≤ Λ → ∀ d : ℂ → ℝ, Harmonic (halfDisk 4) d →
    ∀ q : ℝ, 0 ≤ q → Qe d ≤ ENNReal.ofReal q → ∀ A : Set (Fld (hCap 2)), MeasurableSet A →
    (gffLaw (hCap Λ) fun _ => 0).real (restrictField (hCap 2) ⁻¹' A) ^ 2 ≤ Real.exp (C * q) *
      (gffLaw (hCap Λ) fun _ => 0).real
        ((fun T => restrictField (hCap 2) T + regular (hCap 2) d) ⁻¹' A) := by
  obtain ⟨C, hC0, hC⟩ := exists_cut
  refine ⟨C, hC0, fun Λ hΛ d hd q hq hQ A hA => ?_⟩
  have hadm : ZBAdmissible (hCap Λ) := zbAdmissible_of_isBounded (by
    rw [hcap_coe]; exact isBounded_ball.subset inter_subset_right)
  have hne : (points (hCap Λ)).Nonempty := ⟨Complex.I, mem_hcap.2 (mem_hd.2 ⟨by simp, by simp; linarith⟩)⟩
  have hle : hCap 2 ≤ hCap Λ := hcap_le (by linarith)
  have hZ := isZeroBoundaryGFF_gffLaw_zero hadm
  have hP : IsProbabilityMeasure (gffLaw (hCap Λ) fun _ => 0) :=
    isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
  set μ := gffLaw (hCap Λ) fun _ => 0
  have hR : Measurable (restrictField (hCap 2) : Fld (hCap Λ) → Fld (hCap 2)) :=
    measurable_restrictField hle
  have hRd : Measurable fun T : Fld (hCap Λ) => restrictField (hCap 2) T + regular (hCap 2) d :=
    (measurable_add_fld _).comp hR
  set K := Real.exp (C * q) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hdl : LocallyIntegrableOn d (points (hCap 2)) := by
    refine ContinuousOn.locallyIntegrableOn (fun x hx => ?_) (hCap 2).isOpen.measurableSet
    have h1 := mem_hcap.1 hx
    exact (hd x ⟨h1.1, ball_subset_ball (by norm_num) h1.2⟩).1.continuousAt.continuousWithinAt
  -- the sets of the ring
  have key : ∀ t ∈ Cyl, μ.real (restrictField (hCap 2) ⁻¹' t) ^ 2 ≤ K * μ.real
      ((fun T => restrictField (hCap 2) T + regular (hCap 2) d) ⁻¹' t) := by
    rintro _ ⟨n, B, hB, rfl⟩
    obtain ⟨f, hf, hfd, hfE⟩ := hC d hd q hq hQ (n + 1) (Nat.succ_pos n)
    have hfΛ : f ∈ QuantumZipper.zeroSpace ((hCap Λ : Window) : Set ℂ) := by
      refine ⟨hf.1, hf.2.1, hf.2.2.trans ?_⟩
      rw [hcap_coe]
      exact inter_subset_inter_right _ (ball_subset_ball hΛ)
    have hfl : LocallyIntegrableOn f (points (hCap Λ)) :=
      hf.1.continuous.locallyIntegrable.locallyIntegrableOn _
    have h1 := shift_sq hadm hne hZ ⟨f, hfΛ⟩ (hR (measurable_restrictField (above_le n) hB))
    have hE : QuantumZipper.dirichletEnergyOn ((hCap Λ : Window) : Set ℂ) f ≤ C * q := by
      rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hfΛ.2.2]; exact hfE
    have e1 : ((· + regular (hCap Λ) f) ⁻¹' (restrictField (hCap 2) ⁻¹' (restrictField (above n) ⁻¹' B)) :
        Set (Fld (hCap Λ))) =
        (fun T => restrictField (hCap 2) T + regular (hCap 2) d) ⁻¹' (restrictField (above n) ⁻¹' B) := by
      ext T
      show restrictField (above n) (restrictField (hCap 2) (T + regular (hCap Λ) f)) ∈ B ↔
        restrictField (above n) (restrictField (hCap 2) T + regular (hCap 2) d) ∈ B
      have : restrictField (above n) (restrictField (hCap 2) (T + regular (hCap Λ) f)) =
          restrictField (above n) (restrictField (hCap 2) T + regular (hCap 2) d) := by
        refine fld_ext fun φ => ?_
        rw [restr_restr hle (above_le n), restr_apply ((above_le n).trans hle), restr_apply (above_le n)]
        show T _ + regular (hCap Λ) f _ = restrictField (hCap 2) T _ + regular (hCap 2) d _
        rw [restr_apply hle, regular_apply hfl, regular_apply hdl,
          InteractingSLE.GFF.coe_testIncl ((above_le n).trans hle),
          InteractingSLE.GFF.coe_testIncl (above_le n)]
        congr 1
        · congr 1
          ext z
          rw [InteractingSLE.GFF.coe_testIncl ((above_le n).trans hle),
            InteractingSLE.GFF.coe_testIncl hle, InteractingSLE.GFF.coe_testIncl (above_le n)]
        · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
          · have hz' := φ.tsupport_subset hz
            simp only
            rw [hfd z hz'.1 (by push_cast; exact hz'.2.le)]
          · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      rw [this]
    change _ ≤ _ * μ ((· + regular (hCap Λ) f) ⁻¹' _) at h1
    rw [e1] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hE) measureReal_nonneg)
  -- approximation
  have hν0 : IsProbabilityMeasure (μ.map (restrictField (hCap 2))) :=
    inferInstance
  have hν1 : IsProbabilityMeasure (μ.map fun T => restrictField (hCap 2) T + regular (hCap 2) d) :=
    inferInstance
  set ν0 := μ.map (restrictField (hCap 2))
  set ν1 := μ.map fun T => restrictField (hCap 2) T + regular (hCap 2) d
  have r0 : ∀ s, MeasurableSet s → μ.real (restrictField (hCap 2) ⁻¹' s) = ν0.real s := fun s hs => by
    rw [measureReal_def, measureReal_def, Measure.map_apply hR hs]
  have r1 : ∀ s, MeasurableSet s →
      μ.real ((fun T => restrictField (hCap 2) T + regular (hCap 2) d) ⁻¹' s) = ν1.real s := fun s hs => by
    rw [measureReal_def, measureReal_def, Measure.map_apply hRd hs]
  have hCm : ∀ t ∈ Cyl, MeasurableSet t := by
    rintro _ ⟨n, B, hB, rfl⟩
    exact measurable_restrictField (above_le n) hB
  rw [r0 A hA, r1 A hA]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min 1 (ε / (K + 3)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : (K + 3) * δ ≤ ε := by
    have : δ ≤ ε / (K + 3) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨t, htC, ht⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν0 + ν1) cyl_ring
    ⟨{univ}, countable_singleton _, by
      rw [singleton_subset_iff]
      exact ⟨0, univ, MeasurableSet.univ, rfl⟩, by simp⟩ cyl_gen hA (ENNReal.ofReal_pos.2 hδ0)
  have hs0 : ν0.real (t ∆ A) ≤ δ := by
    refine ENNReal.toReal_le_of_le_ofReal hδ0.le ((Measure.le_add_right le_rfl _).trans ht.le)
  have hs1 : ν1.real (t ∆ A) ≤ δ := by
    refine ENNReal.toReal_le_of_le_ofReal hδ0.le ((Measure.le_add_left le_rfl _).trans ht.le)
  have g0 : ν0.real A ≤ ν0.real t + δ := by
    have h1 : A ⊆ t ∪ t ∆ A := fun x hx => by
      by_cases h : x ∈ t
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    linarith [measureReal_mono (μ := ν0) h1, measureReal_union_le (μ := ν0) t (t ∆ A)]
  have g1 : ν1.real t ≤ ν1.real A + δ := by
    have h1 : t ⊆ A ∪ t ∆ A := fun x hx => by
      by_cases h : x ∈ A
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hx, h⟩)
    linarith [measureReal_mono (μ := ν1) h1, measureReal_union_le (μ := ν1) A (t ∆ A)]
  have hk := key t htC
  rw [r0 t (hCm t htC), r1 t (hCm t htC)] at hk
  have b0 : ν0.real t ≤ 1 := measureReal_le_one
  have b1 : 0 ≤ ν0.real t := measureReal_nonneg
  have b2 : 0 ≤ ν0.real A := measureReal_nonneg
  calc ν0.real A ^ 2 ≤ (ν0.real t + δ) ^ 2 := by gcongr
    _ ≤ ν0.real t ^ 2 + 3 * δ := by nlinarith
    _ ≤ K * (ν1.real A + δ) + 3 * δ := by
        have := mul_le_mul_of_nonneg_left g1 hK0.le
        linarith
    _ ≤ K * ν1.real A + ε := by nlinarith

/-- **Cameron–Martin up to the real line**, for functions. -/
theorem cm_fun : ∀ t q : ℝ, 0 < t → 0 ≤ q → ∃ p' : ℝ, 0 < p' ∧ p' ≤ 1 ∧ ∀ Λ : ℝ, 4 ≤ Λ →
    ∀ d : ℂ → ℝ, Harmonic (halfDisk 4) d → Qe d ≤ ENNReal.ofReal q →
    ∀ G : Fld (hCap 2) → ℝ≥0∞, Measurable G → (∀ u, G u ≤ 1) →
      ENNReal.ofReal t ≤ ∫⁻ T, G (restrictField (hCap 2) T) ∂gffLaw (hCap Λ) (fun _ => 0) →
      ENNReal.ofReal p' ≤
        ∫⁻ T, G (restrictField (hCap 2) T + regular (hCap 2) d) ∂gffLaw (hCap Λ) fun _ => 0 := by
  obtain ⟨C, hC0, hC⟩ := cm_set
  intro t q ht hq
  set K := Real.exp (C * q) with hK
  have hK0 : 0 < K := Real.exp_pos _
  refine ⟨min 1 (t / 2 * ((t / 2) ^ 2 / K)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro Λ hΛ d hd hQ G hG hG1 hle
  have hadm : ZBAdmissible (hCap Λ) := zbAdmissible_of_isBounded (by
    rw [hcap_coe]; exact isBounded_ball.subset inter_subset_right)
  have hP : IsProbabilityMeasure (gffLaw (hCap Λ) fun _ => 0) :=
    isProbabilityMeasure_gffLaw hadm (m := fun _ => 0) locallyIntegrableOn_zero
  have h2 := hC Λ hΛ d hd q hq hQ (G ⁻¹' Ici (ENNReal.ofReal (t / 2))) (hG measurableSet_Ici)
  set μ := gffLaw (hCap Λ) fun _ => 0
  have hR : Measurable (restrictField (hCap 2) : Fld (hCap Λ) → Fld (hCap 2)) :=
    measurable_restrictField (hcap_le (by linarith))
  set S := G ⁻¹' Ici (ENNReal.ofReal (t / 2)) with hS
  have hSm : MeasurableSet S := hG measurableSet_Ici
  have h3 : ENNReal.ofReal t ≤ μ (restrictField (hCap 2) ⁻¹' S) + ENNReal.ofReal (t / 2) := by
    refine hle.trans ?_
    calc ∫⁻ T, G (restrictField (hCap 2) T) ∂μ
        ≤ ∫⁻ T, ((restrictField (hCap 2) ⁻¹' S).indicator 1 T + ENNReal.ofReal (t / 2)) ∂μ := by
          refine lintegral_mono fun T => ?_
          by_cases h : T ∈ restrictField (hCap 2) ⁻¹' S
          · rw [indicator_of_mem h]
            exact (hG1 _).trans le_self_add
          · rw [indicator_of_notMem h, zero_add]
            exact (not_le.1 h).le
      _ = μ (restrictField (hCap 2) ⁻¹' S) + ENNReal.ofReal (t / 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one (hR hSm), lintegral_const,
            measure_univ, mul_one]
  have h4 : t / 2 ≤ μ.real (restrictField (hCap 2) ⁻¹' S) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h3
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.le,
      ENNReal.toReal_ofReal (by positivity)] at this
    rw [measureReal_def]; linarith
  have h5 : (t / 2) ^ 2 / K ≤
      μ.real ((fun T => restrictField (hCap 2) T + regular (hCap 2) d) ⁻¹' S) := by
    rw [div_le_iff₀ hK0, mul_comm]
    exact (pow_le_pow_left₀ (by positivity) h4 2).trans h2
  calc ENNReal.ofReal (min 1 (t / 2 * ((t / 2) ^ 2 / K)))
      ≤ ENNReal.ofReal (t / 2) * ENNReal.ofReal ((t / 2) ^ 2 / K) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ ≤ ENNReal.ofReal (t / 2) *
        μ ((fun T => restrictField (hCap 2) T + regular (hCap 2) d) ⁻¹' S) := by
        gcongr
        exact ENNReal.ofReal_le_of_le_toReal h5
    _ ≤ ∫⁻ T, G (restrictField (hCap 2) T + regular (hCap 2) d) ∂μ :=
        mul_meas_ge_le_lintegral (hG.comp ((measurable_add_fld _).comp hR)) _

end IGBlueprint.Lib.N31_1Fin
