import IGBlueprint.Lib.PrintedP8eLaw
import IGBlueprint.Lib.N43_3FinRsmLin

/-!
# The mean given the stopped line, in the plane of the field

`stopped_mean` moves the mean of `stopped_master` back by the root of the line: it is a mean of the
field `h` given the line stopped at `min τ ζ`, harmonic off the closed stopped line. `idle_mean` is
the case of a word which is not ready: the line does not move and the mean is the boundary data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Announced IGBlueprint.Lib.N42_1ClosedCurveLaw
open IGBlueprint.Lib.N42_1ClosedHarmonic IGBlueprint.Lib.N42_1ClosedNoise
open IGBlueprint.Lib.N42_1StopVersion IGBlueprint.Lib.N42_1ClosedRead IGBlueprint.Lib.N2_2Integrand
open InteractingSLE InteractingSLE.LocalSets

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The field moved back by `x`, with the constant `c` removed. -/
def unroot (x c : ℝ) (g : HField) : HField :=
  pullAdd hWin (fun z => z - (x : ℂ)) (fun _ => -c) g

theorem shift_mem (x : ℝ) (z : ℂ) : z - (x : ℂ) ∈ H ↔ z ∈ H := by
  show 0 < (z - (x : ℂ)).im ↔ 0 < z.im
  simp

theorem measurable_unroot (x c : ℝ) : Measurable (unroot x c) :=
  (Lib.N4_1.measurable_pullAdd (by fun_prop) (fun _ _ _ _ h => sub_left_injective h)
    (fun z hz => (shift_mem x z).2 hz) (fun z _ => by simp) continuousOn_const :
    Measurable (pullAdd hWin (fun z => z - (x : ℂ)) (fun _ => -c) : HField → HField))

/-- A test of `H` moved by a real number. -/
theorem exists_shift (x : ℝ) (φ : HTest) : ∃ φ' : HTest, ∀ z, φ' z = φ (z + x) := by
  obtain ⟨Q, -, -, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (f := fun z => z + ((-x : ℝ) : ℂ)) (b := fun _ => (0 : ℝ)) (by fun_prop)
    (fun a _ b _ hab => add_right_cancel hab) (fun z hz => by
      have h0 : 0 < z.im := hz
      show 0 < (z + ((-x : ℝ) : ℂ)).im
      simpa using h0) continuousOn_const
  refine ⟨Q φ, ?_⟩
  -- the pushed test at `z` is the test at `z + x`
  intro z
  by_cases hz : z + (x : ℂ) ∈ H
  · have h := h4 φ (z + x) hz
    have e : z + (x : ℂ) + ((-x : ℝ) : ℂ) = z := by push_cast; ring
    have hd : deriv (fun z => z + ((-x : ℝ) : ℂ)) (z + x) = 1 := by
      rw [deriv_add_const]; exact deriv_id _
    rw [e, hd] at h
    simpa using h
  · have h1 : z ∉ H := fun h => hz (by
      show 0 < (z + (x : ℂ)).im
      simpa using (show 0 < z.im from h))
    rw [image_eq_zero_of_notMem_tsupport fun h => h1 ((Q φ).tsupport_subset h),
      image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)]

theorem integral_shift (x : ℝ) {φ φ' : HTest} (h : ∀ z, φ' z = φ (z + x)) :
    ∫ z, φ' z = ∫ z, φ z := by
  simp_rw [h]
  exact integral_add_right_eq_self (fun z => φ z) (x : ℂ)

theorem unroot_apply (x c : ℝ) (g : HField) {φ φ' : HTest} (h : ∀ z, φ' z = φ (z + x)) :
    unroot x c g φ = g φ' - c * ∫ z, φ' z := by
  obtain ⟨Q, -, h1, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin)
    (f := fun z => z - (x : ℂ)) (b := fun _ => -c) (by fun_prop)
    (fun _ _ _ _ h => sub_left_injective h) (fun z hz => (shift_mem x z).2 hz) continuousOn_const
  have e : Q φ = φ' := by
    refine DFunLike.ext _ _ fun w => ?_
    by_cases hw : w ∈ H
    · have h2 := h4 φ (w + x) (show 0 < (w + (x : ℂ)).im by simpa using (show 0 < w.im from hw))
      have hd : deriv (fun z => z - (x : ℂ)) (w + x) = 1 := by
        rw [deriv_sub_const]; exact deriv_id _
      rw [hd, show w + (x : ℂ) - x = w by ring] at h2
      rw [h]
      simpa using h2
    · rw [image_eq_zero_of_notMem_tsupport fun h => hw ((Q φ).tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h => hw (φ'.tsupport_subset h)]
  show pullAdd hWin _ _ g φ = _
  rw [h1, e, integral_const_mul, integral_shift x h]
  ring

theorem translate_unroot (x c : ℝ) (g : HField) : IsTranslateAddConst x c (unroot x c g) g := by
  intro φ φ' h
  rw [unroot_apply x c g h]
  ring

theorem cis_sub (a b : ℝ) : cis (a - b) = cis a * cis (-b) := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

theorem charGaussian_sub (a b v : ℝ) : charGaussian (a - b) v = charGaussian a v * cis (-b) := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

variable {k x θ : ℝ} {b : Steps} {h h' : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

/-- A harmonic representative moves with the root. -/
theorem unroot_rep {x c : ℝ} {M' : HField} {D rest : Set ℂ} {v : ℂ → ℝ} (hro : IsOpen rest)
    (hr : rest = (fun z => z - (x : ℂ)) ⁻¹' D) (hv : Harmonic D v) (hvr : Represents M' D v) :
    Harmonic rest (fun z => v (z - x) - c) ∧
      Represents (unroot x c M') rest (fun z => v (z - x) - c) := by
  have hmem : ∀ z, z ∈ rest → z - (x : ℂ) ∈ D :=
    fun z hz => by rw [hr] at hz; exact hz
  refine ⟨fun z hz => ?_, fun φ hφ => ?_⟩
  · have h1 := hv (z - x) (hmem z hz)
    rw [sub_eq_add_neg] at h1
    have h2 := Lib.N30_2Around.harmonicAt_comp_add_const (a := -(x : ℂ)) h1
    have e : (fun z => v (z - x) - c) = (fun w => v (w + -(x : ℂ))) - fun _ => c := by
      funext w
      simp [sub_eq_add_neg]
    rw [e]
    exact h2.sub (InnerProductSpace.harmonicAt_const c)
  · obtain ⟨φ', hφ'⟩ := exists_shift x φ
    have hs : tsupport (φ' : ℂ → ℝ) ⊆ D := by
      have e : (φ' : ℂ → ℝ) = (φ : ℂ → ℝ) ∘ Homeomorph.addRight (x : ℂ) := funext hφ'
      intro z hz
      rw [e, tsupport_comp_eq_preimage] at hz
      have h1 := hmem _ (hφ hz)
      simpa using h1
    show unroot x c M' φ = _
    rw [unroot_apply x c _ hφ', hvr φ' hs]
    have h1 : ∫ z, v z * φ' z = ∫ z, v (z - x) * φ z := by
      have h2 := integral_add_right_eq_self (μ := volume) (fun z => v (z - x) * φ z) (x : ℂ)
      simp only [add_sub_cancel_right] at h2
      rw [← h2]
      simp_rw [hφ']
    have hD : IsOpen D := by
      have h2 := hro.preimage
        (show Continuous fun z : ℂ => z + x from continuous_id.add continuous_const)
      rw [hr] at h2
      simpa [preimage_preimage] using h2
    have hi : Integrable fun z => v (z - x) * φ z := by
      have hcont : ContinuousOn (fun z => v (z - x)) rest := fun z hz =>
        (ContinuousAt.comp (f := fun y : ℂ => y - x) (x := z)
          (hv _ (hmem z hz)).1.continuousAt
          (continuousAt_id.sub continuousAt_const)).continuousWithinAt
      have h3 : Continuous fun z => v (z - x) * φ z := by
        refine ContinuousOn.continuous_of_tsupport_subset (s := rest)
          (hcont.mul φ.contDiff.continuous.continuousOn) hro ?_
        exact (tsupport_mul_subset_right).trans hφ
      exact h3.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have hi2 : Integrable fun z => c * φ z :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul c
    rw [h1, integral_shift x hφ']
    have h4 : (fun z => (v (z - x) - c) * φ z) = fun z => v (z - x) * φ z - c * φ z :=
      funext fun z => by ring
    rw [h4, integral_sub hi hi2, integral_const_mul]

/-- **The mean given the stopped line, in the plane of the field.** -/
theorem stopped_mean [IsProbabilityMeasure P]
    (hT : ∀ ω, IsTranslateAddConst x (θ * QuantumZipper.chiC k) (h ω) (h' ω))
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen (b.word k x θ) ∧ (X ω).generated)
    (htr : ∀ᵐ ω ∂P, (X ω).life = ζ ω ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → (X ω).η t = η ω t - x)
    {τ : Ω → ℝ≥0∞} {M' : Ω → HField} (hMm : Measurable M')
    (hK : ∀ C : Set HField, MeasurableSet C → Known P (lineSigma P η τ ζ) (M' ⁻¹' C))
    (hχ : ∀ φ : HTest, P[fun ω => cis (h' ω φ) | lineSigma P η τ ζ] =ᵐ[P] fun ω =>
      charGaussian (M' ω φ) (greenCov (stoppedDomain (X ω) (min (τ ω) (X ω).life)) φ φ))
    (hh : ∀ᵐ ω ∂P, IsHarmonicDistOn (M' ω) (stoppedDomain (X ω) (min (τ ω) (X ω).life))) :
    let last : Ω → ℝ≥0∞ := fun ω => min (τ ω) (ζ ω)
    let stop : Ω → ℝ≥0 → ℂ := fun ω s => η ω (min (s : ℝ≥0∞) (last ω)).toNNReal
    let rest : Ω → Set ℂ := fun ω => H \ closure (range (stop ω))
    let M : Ω → HField := fun ω => unroot x (θ * QuantumZipper.chiC k) (M' ω)
    (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P (fun ω => (stop ω, last ω))) h M rest := by
  intro last stop rest M
  set c : ℝ := θ * QuantumZipper.chiC k with hc
  have hK' : ∀ C : Set HField, MeasurableSet C →
      Known P (readSigma P (fun ω => (stop ω, last ω))) (M' ⁻¹' C) := hK
  have hχ' : ∀ φ : HTest, P[fun ω => cis (h' ω φ) | readSigma P (fun ω => (stop ω, last ω))]
      =ᵐ[P] fun ω => charGaussian (M' ω φ)
        (greenCov (stoppedDomain (X ω) (min (τ ω) (X ω).life)) φ φ) := hχ
  -- the complement of the closed stopped line
  have hrest : ∀ᵐ ω ∂P, rest ω = (fun z => z - (x : ℂ)) ⁻¹'
      stoppedDomain (X ω) (min (τ ω) (X ω).life) := by
    filter_upwards [hfg, htr] with ω hg ht
    refine rest_eq hg.2 (min_le_right _ _) fun s => ?_
    have h1 : min (s : ℝ≥0∞) (last ω) = min (s : ℝ≥0∞) (min (τ ω) (X ω).life) := by
      simp only [last, ht.1]
    have h2 : ((min (s : ℝ≥0∞) (last ω)).toNNReal : ℝ≥0∞) ≤ ζ ω :=
      ENNReal.coe_toNNReal_le_self.trans ((min_le_right _ _).trans (min_le_right _ _))
    show η ω (min (s : ℝ≥0∞) (last ω)).toNNReal = _
    rw [← h1, ht.2 _ h2]
    ring
  refine ⟨?_, ⟨((measurable_unroot x c).comp hMm).aemeasurable, fun C hC' =>
    hK' _ (measurable_unroot x c hC'), fun φ => ?_⟩⟩
  · filter_upwards [hh, hrest] with ω ⟨v, hv, hvr⟩ hr
    exact ⟨_, unroot_rep (c := c) (QuantumZipper.isOpen_H.sdiff isClosed_closure) hr hv hvr⟩
  · obtain ⟨φ', hφ'⟩ := exists_shift x φ
    have e1 : (fun ω => cis (h ω φ)) =
        cis (-(c * ∫ z, φ' z)) • fun ω => cis (h' ω φ') := by
      funext ω
      have h1 : h ω φ = h' ω φ' - c * ∫ z, φ' z := by
        rw [hT ω φ φ' hφ']; ring
      rw [h1, cis_sub, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [e1]
    refine (condExp_smul (cis (-(c * ∫ z, φ' z))) (fun ω => cis (h' ω φ')) _).trans ?_
    filter_upwards [hχ' φ', hrest] with ω hω hr
    have h2 : greenCov (rest ω) φ φ =
        greenCov (stoppedDomain (X ω) (min (τ ω) (X ω).life)) φ' φ' := by
      have e : (φ : ℂ → ℝ) = fun z => φ' (z - x) := funext fun z => by
        rw [hφ', sub_add_cancel]
      rw [hr, e]
      exact Lib.N21_3.zeroGFFTestCov_translate _ _ φ'.contDiff.continuous
    rw [Pi.smul_apply, hω, smul_eq_mul, mul_comm, h2]
    show _ = charGaussian (unroot x c (M' ω) φ) _
    rw [unroot_apply x c _ hφ', charGaussian_sub]

/-- **The line that does not move.** If the stopped line is almost surely the constant path at a
real point, the mean is the boundary data. -/
theorem idle_mean [IsProbabilityMeasure P] {h : Ω → HField} (hb : b.valid) (hm : Measurable h)
    (hlaw : HasLawOn P h b.law) (x : ℝ) (V : Ω → (ℝ≥0 → ℂ) × ℝ≥0∞)
    (hV : ∀ᵐ ω ∂P, V ω = (fun _ => (x : ℂ), 0)) :
    let rest : Ω → Set ℂ := fun ω => H \ closure (range (V ω).1)
    let M : Ω → HField := fun _ => regular hWin b.mean
    (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧ GreenGiven P (readSigma P V) h M rest := by
  intro rest M
  have hrest : ∀ᵐ ω ∂P, rest ω = H := by
    filter_upwards [hV] with ω hω
    have h1 : (V ω).1 = fun _ => (x : ℂ) := by rw [hω]
    have h2 : (x : ℂ) ∉ H := fun h => by
      have h3 : 0 < (x : ℂ).im := h
      simp at h3
    simp only [rest, h1, range_const, closure_singleton]
    exact sdiff_singleton_eq_self h2
  have hloc := Lib.N43_3Fin.mean_loc hb
  have hreg : ∀ φ : HTest, regular hWin b.mean φ = ∫ z, b.mean z * φ z :=
    fun φ => Lib.N25_2.regular_apply hloc φ
  refine ⟨?_, aemeasurable_const, fun C _ => ?_, fun φ => ?_⟩
  · filter_upwards [hrest] with ω hr
    rw [hr]
    exact ⟨b.mean, (Lib.N25_6Fin.mean_spec hb).1, fun φ _ => hreg φ⟩
  · by_cases hc : regular hWin b.mean ∈ C
    · exact ⟨univ, (@MeasurableSet.univ Ω (readSigma P V)), Eventually.of_forall fun _ => by simpa [M] using hc⟩
    · exact ⟨∅, (@MeasurableSet.empty Ω (readSigma P V)), Eventually.of_forall fun _ => by simpa [M] using hc⟩
  · have hG : readSigma P V ≤ mΩ := MeasurableSpace.generateFrom_le fun _ hA => hA.1
    have h2 : ∀ A, MeasurableSet[readSigma P V] A →
        ∃ A', MeasurableSet[(⊥ : MeasurableSpace Ω)] A' ∧ A =ᵐ[P] A' := by
      intro A hA
      obtain ⟨-, A', ⟨D, -, rfl⟩, he⟩ := readSigma_spec hA
      by_cases hc : ((fun _ => (x : ℂ), 0) : (ℝ≥0 → ℂ) × ℝ≥0∞) ∈ D
      · refine ⟨univ, (@MeasurableSet.univ Ω ⊥), eventuallyEqSet_iff.2 ?_⟩
        filter_upwards [he, hV] with ω h3 h4
        rw [h3, mem_preimage, h4]
        exact iff_of_true hc trivial
      · refine ⟨∅, (@MeasurableSet.empty Ω ⊥), eventuallyEqSet_iff.2 ?_⟩
        filter_upwards [he, hV] with ω h3 h4
        rw [h3, mem_preimage, h4]
        exact iff_of_false hc (notMem_empty _)
    have hcis : Measurable cis := by unfold cis; fun_prop
    have hφm : Measurable fun g : HField => cis (g φ) :=
      hcis.comp (LQGMetric.measurable_distOn_apply φ)
    have hint : Integrable (fun ω => cis (h ω φ)) P := by
      refine Integrable.of_bound (C := 1) (hφm.comp hm).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      simp [cis, Complex.norm_exp_ofReal_mul_I]
    refine (condExp_swap bot_le hG h2 hint).trans ?_
    rw [condExp_bot]
    have := Lib.N43_3Fin.prob_steps hb
    have hc := (Lib.N43_3Fin.Rsm.center hb).2.2 φ
    rw [condExp_bot] at hc
    obtain ⟨g₀, hg₀⟩ := hc.exists
    have hg : ∫ g, cis ((id g - regular hWin b.mean : HField) φ) ∂b.law =
        charGaussian 0 (greenCov H φ φ) := hg₀
    have h5 : ∫ ω, cis (h ω φ) ∂P = ∫ g, cis (g φ) ∂b.law := by
      rw [← hlaw.2, integral_map hlaw.1 hφm.aestronglyMeasurable]
    filter_upwards [hrest] with ω hr
    have h6 : ∫ g, cis (g φ) ∂b.law =
        cis (regular hWin b.mean φ) *
          ∫ g, cis ((id g - regular hWin b.mean : HField) φ) ∂b.law := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      show cis (g φ) = cis (regular hWin b.mean φ) * cis (g φ - regular hWin b.mean φ)
      rw [cis_sub, mul_left_comm, ← cis_sub, sub_self]
      simp [cis]
    rw [h5, h6, hg, hr]
    show cis (regular hWin b.mean φ) * charGaussian 0 (greenCov H φ φ) =
      charGaussian (regular hWin b.mean φ) (greenCov H φ φ)
    unfold charGaussian cis
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring

end IGBlueprint.PrintedIV.Segment
