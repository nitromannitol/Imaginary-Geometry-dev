import IGBlueprint.Boundary
import IGBlueprint.S02Field
import IGBlueprint.S02Path
import InteractingSLE.GFF.LocalSets.SubdomainLaw
import IGBlueprint.Lib.N4_5N
import IGBlueprint.Lib.N4_5ZR
import IGBlueprint.Lib.N4_5ZN
import IGBlueprint.Lib.N4_5EndChord
import IGBlueprint.Lib.N4_5K
import IGBlueprint.Lib.N4_5L
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N6_2Runs
import IGBlueprint.Lib.N7_4SideAvoid
import IGBlueprint.Lib.N21_3Avg
import IGBlueprint.Lib.PrintedP8aStage
import IGBlueprint.Lib.PrintedP8aPathOff
import IGBlueprint.Lib.PrintedP8aGauss
import IGBlueprint.Lib.PrintedP8aReadDim

/-!
# The mean given one boundary flow line is a function of the line

For a test function `ψ` the zero-boundary part `h₀` paired with `ψ` is Gaussian both given the line and given the germ
σ-algebra of the line, with the same variance, which is a function of the line.  So the two means agree.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.LocalSets
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

/-- A test function moved by a real number. -/
def shiftTest (x : ℝ) (ψ : HTest) : HTest :=
  ⟨fun z => ψ (z + (x : ℂ)), ψ.contDiff.comp (contDiff_id.add contDiff_const),
    ψ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (x : ℂ)), fun z hz => by
    have h1 : z + (x : ℂ) ∈ tsupport ψ := by
      rw [show (fun z => ψ (z + (x : ℂ))) = ψ ∘ Homeomorph.addRight (x : ℂ) from rfl,
        tsupport_comp_eq_preimage] at hz
      exact hz
    have h2 : 0 < (z + (x : ℂ)).im := ψ.tsupport_subset h1
    show 0 < z.im
    simpa using h2⟩

theorem shiftTest_apply (x : ℝ) (ψ : HTest) (z : ℂ) : shiftTest x ψ z = ψ (z + (x : ℂ)) := rfl

/-- The characteristic function of the zero-boundary field paired with a test function. -/
theorem integral_cis_zeroGFF {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h₀ : Ω → HField} (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P) (ψ : HTest) (t : ℝ) :
    ∫ ω, cis (t * h₀ ω ψ) ∂P
      = charGaussian (t * 0) (t ^ 2 * QuantumZipper.zeroGFFTestCov QuantumZipper.H ψ ψ) := by
  have hm : Measurable fun ω => h₀ ω ψ := hh₀.process.measurable ψ
  have hg : IsGaussian (P.map fun ω => h₀ ω ψ) :=
    (hh₀.process.gaussian.hasGaussianLaw_eval ψ).isGaussian_map
  have h1 : (P.map fun ω => h₀ ω ψ)[id] = 0 := by
    rw [integral_map hm.aemeasurable aestronglyMeasurable_id]
    exact hh₀.process.centered ψ
  have h2 : Var[id; P.map fun ω => h₀ ω ψ] = QuantumZipper.zeroGFFTestCov QuantumZipper.H ψ ψ := by
    rw [variance_id_map hm.aemeasurable, ← covariance_self hm.aemeasurable]
    exact hh₀.process.covariance_eq ψ ψ
  have h3 : 0 ≤ QuantumZipper.zeroGFFTestCov QuantumZipper.H ψ ψ := h2 ▸ variance_nonneg _ _
  have h4 : ∫ ω, cis (t * h₀ ω ψ) ∂P = charFun (P.map fun ω => h₀ ω ψ) t := by
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show Complex.exp (((t * h₀ ω ψ : ℝ) : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * (h₀ ω ψ : ℂ) * Complex.I)
    rw [Complex.ofReal_mul]
  rw [h4, IsGaussian.eq_gaussianReal _ hg, charFun_gaussianReal, h1, h2, Real.coe_toNNReal _ h3, charGaussian]
  congr 1
  push_cast
  ring

/-- Given a line which starts below the threshold, the characteristic function is the one of the field. -/
theorem condChar_line {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) {𝓕 : Filtration ℝ≥0 mΩ} {Y : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {h' : Ω → HField} (hC : SignedCoupling k w P 𝓕 Y B h') (hYm : Measurable Y)
    (hfg : ∀ᵐ ω ∂P, (Y ω).toDrive.frozen w ∧ (Y ω).generated)
    (AX : Ω → Set ℂ) (hAX : @Measurable Ω (Set ℂ) mΩ InteractingSLE.hittingSigma AX)
    (hAXX : ∀ᵐ ω ∂P, AX ω = ((Y ω).path.map (translate (x : ℂ))).finiteTrace ∩ QuantumZipper.H)
    (h₀ : Ω → HField) (ψ ψ' : HTest) (hψ' : ∀ z, ψ' z = ψ (z + (x : ℂ))) (K : ℝ)
    (hK : ∀ ω, h₀ ω ψ = h' ω ψ' - K) (hm0 : Measurable fun ω => h₀ ω ψ)
    (hint : Integrable (fun ω => h₀ ω ψ) P) :
    ∃ m : Ω → ℝ, Measurable[MeasurableSpace.comap AX InteractingSLE.hittingSigma] m ∧ ∀ t : ℝ,
      P[fun ω => cis (t * h₀ ω ψ)|MeasurableSpace.comap AX InteractingSLE.hittingSigma] =ᵐ[P] fun ω =>
        charGaussian (t * m ω) (t ^ 2 * QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ AX ω) ψ ψ) := by
  set G : MeasurableSpace Ω := MeasurableSpace.comap AX InteractingSLE.hittingSigma with hGdef
  letI : MeasurableSpace Ω := mΩ
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hlaw : P.map Y = stageLaw k w := N4_5ZN.map_stageLaw hk.1 hw.1 hC hYm hfg
  have hsimp := IGBlueprint.n2_8 k w hk' hw
  rw [← hlaw] at hsimp
  have hgood : ∀ᵐ ω ∂P, (Y ω).path.Simple ∧ 0 < (Y ω).life ∧ Continuous (Y ω).W ∧ (Y ω).W 0 = 0 ∧
      (Y ω).generated := by
    filter_upwards [ae_of_ae_map hYm.aemeasurable hsimp, hC.2.1.1.2.2.2.2, hfg] with ω hs hp hf
    have hpos : 0 < (Y ω).life := IGBlueprint.Lib.N6_2Runs.life_pos hp hw.2
    exact ⟨N7_4.stage_path_simple_of_sle hw hf.1 hf.2 hpos hs hp, hpos, hf.1.1, hp.1, hf.2⟩
  obtain ⟨-, r, hann, hstop⟩ := IGBlueprint.n2_2 k w hk.1 hw.1 P 𝓕 Y B h' hC
  obtain ⟨R, hR, hRae⟩ := hann hw
  let S := N4_5L.runMax R
  have hS := N4_5L.runMax_stop hR
  have hmono := N4_5L.runMax_le_succ R
  have hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (Y ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact N4_5L.runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (Y ω).life) := by
    filter_upwards [hRae] with ω hω
    have he : (fun n => S n ω) = fun n => R n ω := funext (N4_5L.runMax_eq hω.1)
    rw [he]
    exact hω.2.2
  have hA : ∀ n, ∃ Mn : Ω → HField, GreenGiven P (hS n).measurableSpace h' Mn
      fun ω => IGBlueprint.Lib.N4_5L.offAt (Y ω) (S n ω) := fun n => by
    obtain ⟨-, -, -, Mn, hG, -⟩ := hstop (S n) (hS n) (hSl n)
    exact ⟨Mn, hG⟩
  choose Mn hG using hA
  obtain ⟨Z, hZA, hZe⟩ := N4_5N.exists_path_measurable hC hYm hfg r S hS hmono hSl hSt
  set Gi : MeasurableSpace Ω := ⨆ n, (hS n).measurableSpace with hGi
  letI : MeasurableSpace Ω := mΩ
  have hGile : Gi ≤ mΩ := iSup_le fun n => (hS n).measurableSpace_le
  have hZm : Measurable Z := hZA.mono hGile le_rfl
  have hexp : ∀ᵐ ω ∂P, (Y ω).path.map (translate (x : ℂ)) ∈ exploredBy (pt (x : ℂ)) := by
    filter_upwards [hgood] with ω h1
    exact map_path_mem_exploredBy h1.2.2.2.2 h1.2.2.1 h1.2.2.2.1 h1.2.1 h1.1 x
  obtain ⟨Φ, hΦ, hXΦ⟩ := exists_curve_of_explored (fun ω => (Y ω).path.map (translate (x : ℂ)))
    (pt (x : ℂ)) hexp AX hAXX
  have htr : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E),
      Integrable f P → P[f|Gi] =ᵐ[P] P[f|G] := by
    intro E _ _ _ f hf
    refine (N4_5EndChord.condExp_end_eq_chord hk' hw hC hYm hfg r hS hZA hZe hf).trans ?_
    let _ : MeasurableSpace (Set ℂ) := InteractingSLE.hittingSigma
    have hφ : Measurable fun c : Curve => (c.map (translate (x : ℂ))).finiteTrace ∩ QuantumZipper.H :=
      measurable_finiteTrace_H.comp (N61_1.measurable_cmap (N5_2.continuous_translate (x : ℂ)))
    have hψm : Measurable fun A : Set ℂ => (Φ A).map (translate (-(x : ℂ))) :=
      (N61_1.measurable_cmap (N5_2.continuous_translate (-(x : ℂ)))).comp hΦ
    refine condExp_comap_ae_eq hAX hZm hφ hψm ?_ ?_ hf
    · filter_upwards [hAXX, hZe] with ω h1 h2
      rw [h1, h2]
    · filter_upwards [hXΦ, hZe, hgood] with ω h1 h2 h3
      rw [h2, ← h1]
      exact (map_translate_back h3.1 x).symm
  have hintψ : Integrable (fun ω => h' ω ψ') P := by
    have he : (fun ω => h' ω ψ') = fun ω => h₀ ω ψ + K := funext fun ω => by rw [hK]; ring
    rw [he]
    exact hint.add (integrable_const K)
  refine ⟨fun ω => P[fun ω => h' ω ψ'|G] ω - K,
    (stronglyMeasurable_condExp.measurable).sub_const K, fun t => ?_⟩
  have hci : Integrable (fun ω => cis (t * h₀ ω ψ)) P :=
    Integrable.of_bound (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (hm0.const_mul t)).mul_const Complex.I)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have c := N4_5ZR.condChar_end hC hfg r hS hmono hSl hSt hG (t • ψ')
  have hsm : ∀ ω, h' ω (t • ψ') = t * h' ω ψ' := fun ω => by rw [map_smul]; rfl
  have e1 : (fun ω => h' ω (t • ψ')) = t • fun ω => h' ω ψ' := funext hsm
  rw [e1] at c
  have e2 := condExp_smul (μ := P) t (fun ω => h' ω ψ') Gi
  have e5 : (fun ω => cis (t * h₀ ω ψ)) = cis (-(t * K)) • fun ω => cis (h' ω (t • ψ')) := by
    funext ω
    show cis (t * h₀ ω ψ) = cis (-(t * K)) * cis (h' ω (t • ψ'))
    rw [hK, hsm]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e6 := condExp_smul (μ := P) (cis (-(t * K))) (fun ω => cis (h' ω (t • ψ'))) Gi
  have hcov : ∀ᵐ ω ∂P, QuantumZipper.zeroGFFTestCov (IGBlueprint.Lib.N4_5K.offTr (Y ω).path) ψ' ψ'
      = QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ AX ω) ψ ψ := by
    filter_upwards [hAXX] with ω h1
    have hset : QuantumZipper.H \ AX ω
        = (fun z => z - (x : ℂ)) ⁻¹' (QuantumZipper.H \ (Y ω).path.finiteTrace) := by
      rw [h1, finiteTrace_map_translate]
      ext z
      have hz : (z - (x : ℂ)).im = z.im := by simp
      show (0 < z.im ∧ ¬ (z - (x : ℂ) ∈ (Y ω).path.finiteTrace ∧ 0 < z.im))
        ↔ (0 < (z - (x : ℂ)).im ∧ z - (x : ℂ) ∉ (Y ω).path.finiteTrace)
      rw [hz]
      tauto
    have hfun : (fun z => ψ' (z - (x : ℂ))) = ⇑ψ := funext fun z => by rw [hψ', sub_add_cancel]
    have h2 := N21_3.zeroGFFTestCov_translate (QuantumZipper.H \ (Y ω).path.finiteTrace) (x : ℂ)
      (a := ⇑ψ') ψ'.continuous
    rw [← hset, hfun] at h2
    exact h2.symm
  have e3 := htr (fun ω => h' ω ψ') hintψ
  have e4 := htr (fun ω => cis (t * h₀ ω ψ)) hci
  rw [e5] at e4
  filter_upwards [e4, e6, c, e2, e3, hcov] with ω a4 a6 ac a2 a3 av
  have hsmul : QuantumZipper.zeroGFFTestCov (IGBlueprint.Lib.N4_5K.offTr (Y ω).path) ⇑(t • ψ') ⇑(t • ψ')
      = t ^ 2 * QuantumZipper.zeroGFFTestCov (IGBlueprint.Lib.N4_5K.offTr (Y ω).path) ψ' ψ' :=
    zeroGFFTestCov_smul_all _ ψ' t
  rw [e5, ← a4, a6, Pi.smul_apply, ac, a2, Pi.smul_apply, hsmul, av, a3]
  unfold cis charGaussian
  rw [smul_eq_mul, smul_eq_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A line which starts at the threshold explores nothing. -/
theorem ae_empty_of_not_ready {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x : ℝ} {w : Word} (hwo : w.ordered) (hw : ¬ w.ready) {𝓕 : Filtration ℝ≥0 mΩ} {Y : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {h' : Ω → HField} (hC : SignedCoupling k w P 𝓕 Y B h')
    (hfg : ∀ᵐ ω ∂P, (Y ω).toDrive.frozen w ∧ (Y ω).generated)
    (AX : Ω → Set ℂ)
    (hAXX : ∀ᵐ ω ∂P, AX ω = ((Y ω).path.map (translate (x : ℂ))).finiteTrace ∩ QuantumZipper.H) :
    ∀ᵐ ω ∂P, AX ω = ∅ := by
  have hth : InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR :=
    by_contra fun h => hw ⟨hwo, h⟩
  filter_upwards [hC.2.1.1.2.2.2.2, hfg, hAXX] with ω hp hf hX
  have hlife : (Y ω).life = 0 := by
    by_contra hne
    obtain ⟨hw0, hvL0, hvR0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnt, -⟩ := hp
    have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < (Y ω).life := by simpa using pos_iff_ne_zero.2 hne
    exact hnt 0 h0 (by simp only [hw0, hvL0, hvR0]; exact hth)
  have hg := hf.2
  have hη : ∀ t, (Y ω).η t = 0 := fun t => by
    rw [hg.2.2.1 t (hlife ▸ zero_le), hlife]
    exact hg.1.1
  have htr : (Y ω).path.trace ⊆ {pt 0} := by
    rw [N9_2Path.trace_path hg]
    rintro _ ⟨u, -, rfl⟩
    show (Y ω).fromTime u = pt 0
    unfold Stage.fromTime Stage.endPoint
    rw [hlife]
    simp [hη]
  rw [hX, finiteTrace_map_translate]
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have h1 : pt (z - (x : ℂ)) = pt 0 := htr hz.1
  have h2 : z - (x : ℂ) = 0 := OnePoint.coe_injective h1
  have h3 : 0 < z.im := hz.2
  rw [sub_eq_zero.1 h2, Complex.ofReal_im] at h3
  exact lt_irrefl _ h3

/-- One boundary flow line: the mean of the zero-boundary part given the line is a measurable function of the line.
(The test function need not miss the line.) -/
theorem line_off_readable {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX : Ω → Set ℂ) (hAX : Measurable[mΩ, hittingSigma] AX)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean AX h₀ P g) (ψ : HTest) :
    ∃ Ψ : Curve → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (AX ω) → g ω ψ = Ψ (X ω) := by
  obtain ⟨-, η, ζ, hfl, hXe⟩ := hX
  obtain ⟨𝓕, Y, B, h', htr, hYm, hC, hfg, hpath⟩ := exists_stage_of_flow_line hk.1 hfl
  have hwo := N5_2.word_ordered b k x θ
  have hAXY : ∀ᵐ ω ∂P, AX ω = ((Y ω).path.map (translate (x : ℂ))).finiteTrace ∩ QuantumZipper.H := by
    filter_upwards [hAXX, hXe, hpath] with ω a c d
    rw [a, c, d]
  set ψ' := shiftTest x ψ with hψ'
  set K : ℝ := θ * QuantumZipper.chiC k * (∫ z, ψ' z) + ∫ z, F z * ψ z with hKdef
  have hK : ∀ ω, h₀ ω ψ = h' ω ψ' - K := fun ω => by
    have h1 := htr ω ψ ψ' fun z => shiftTest_apply x ψ z
    have h2 := hsplit ω ψ
    rw [hKdef]
    linarith
  have hm0 : Measurable fun ω => h₀ ω ψ := hh₀.process.measurable ψ
  have hint : Integrable (fun ω => h₀ ω ψ) P := (hh₀.process.gaussian.hasGaussianLaw_eval ψ).integrable
  set G₁ : MeasurableSpace Ω := MeasurableSpace.comap AX InteractingSLE.hittingSigma with hG1
  letI : MeasurableSpace Ω := mΩ
  set G₂ : MeasurableSpace Ω := germSigma AX h₀ with hG2
  letI : MeasurableSpace Ω := mΩ
  have h12 : G₁ ≤ G₂ := comap_le_germSigma AX h₀
  have h2 : G₂ ≤ mΩ := germSigma_le hAX hh₀.measurable
  set S : Ω → ℝ := fun ω => QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ relClosureH (AX ω)) ψ ψ with hSdef
  obtain ⟨C, -, hCb⟩ := exists_zeroGFFTestCov_bound ψ
  have hSC : ∀ ω, S ω ≤ C := fun ω => hCb _ sdiff_subset
  have hSm : Measurable[G₁] S :=
    (measurable_zeroGFFTestCov_compl ψ ψ).comp (@comap_measurable Ω (Set ℂ) InteractingSLE.hittingSigma AX)
  have hrel : ∀ᵐ ω ∂P, QuantumZipper.H \ relClosureH (AX ω) = QuantumZipper.H \ AX ω := by
    filter_upwards [hAXX] with ω a
    have hcl : IsClosed (X ω).finiteTrace := (isClosed_curve_trace (X ω)).preimage OnePoint.continuous_coe
    have he : relClosureH (AX ω) = AX ω := by
      rw [a]
      apply Set.Subset.antisymm
      · rintro z ⟨hz, hzc⟩
        rw [inter_assoc, inter_self] at hzc
        exact ⟨hcl.closure_subset_iff.2 inter_subset_left hzc, hz⟩
      · intro z hz
        exact ⟨hz.2, subset_closure ⟨hz, hz.2⟩⟩
    rw [he]
  obtain ⟨m, hmm, c1⟩ : ∃ m : Ω → ℝ, Measurable[G₁] m ∧ ∀ t : ℝ,
      P[fun ω => cis (t * h₀ ω ψ)|G₁] =ᵐ[P] fun ω => charGaussian (t * m ω) (t ^ 2 * S ω) := by
    by_cases hw : (b.word k x θ).ready
    · obtain ⟨m, hm, c⟩ := condChar_line hk hw hC hYm hfg AX hAX hAXY h₀ ψ ψ' (shiftTest_apply x ψ) K hK
        hm0 hint
      refine ⟨m, hm, fun t => ?_⟩
      filter_upwards [c t, hrel] with ω a e
      rw [a, hSdef]
      simp only [e]
    · refine ⟨fun _ => 0, measurable_const, fun t => ?_⟩
      have hem := ae_empty_of_not_ready hwo hw hC hfg AX hAXY
      let _ : MeasurableSpace (Set ℂ) := InteractingSLE.hittingSigma
      have hci : Integrable (fun ω => cis (t * h₀ ω ψ)) P :=
        Integrable.of_bound (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
          (hm0.const_mul t)).mul_const Complex.I)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
      have h3 := condExp_comap_ae_eq (P := P) (A := AX) (Z := fun _ : Ω => (0 : ℝ))
        (φ := fun _ => (∅ : Set ℂ)) (ψ := fun _ => (0 : ℝ)) (mα := InteractingSLE.hittingSigma)
        (mβ := Real.measurableSpace) hAX measurable_const measurable_const measurable_const hem
        (Eventually.of_forall fun _ => rfl) hci
      rw [MeasurableSpace.comap_const, condExp_bot, ← hG1] at h3
      filter_upwards [h3, hem] with ω a e
      have hS0 : S ω = QuantumZipper.zeroGFFTestCov QuantumZipper.H ψ ψ := by
        have : relClosureH (∅ : Set ℂ) = ∅ := by simp [relClosureH]
        rw [hSdef]
        simp only [e, this, sdiff_empty]
      rw [← a, integral_cis_zeroGFF hh₀ ψ t, hS0]
  have hgm : Measurable[G₂] fun ω => g ω ψ :=
    ((measurable_pi_apply ψ).comp (comap_measurable fun (u : HField) (φ : HTest) => u φ)).comp hg.1
  have c2 : ∀ t : ℝ, P[fun ω => cis (t * h₀ ω ψ)|G₂] =ᵐ[P] fun ω =>
      charGaussian (t * g ω ψ) (t ^ 2 * S ω) := by
    intro t
    set q : Ω → ℂ := fun ω => cis (t * g ω ψ) with hq
    set f : Ω → ℂ := fun ω => Complex.exp (Complex.I * (((h₀ ω - g ω) (t • ψ) : ℝ) : ℂ)) with hf
    have hval : ∀ ω, (h₀ ω - g ω) (t • ψ) = t * (h₀ ω ψ - g ω ψ) := fun ω => by
      rw [map_smul]; rfl
    have hfm : Measurable f := by
      have e : f = fun ω => Complex.exp (Complex.I * ((t * (h₀ ω ψ - g ω ψ) : ℝ) : ℂ)) :=
        funext fun ω => by rw [hf]; simp only [hval]
      rw [e]
      exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
        ((hm0.sub (hgm.mono h2 le_rfl)).const_mul t)))
    have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [hf]
        simp only [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, le_refl])
    have hqm : Measurable[G₂] q :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (hgm.const_mul t)).mul_const Complex.I)
    have hqf : (fun ω => cis (t * h₀ ω ψ)) = fun ω => q ω * f ω := by
      funext ω
      rw [hq, hf]
      simp only [hval, cis]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hqfi : Integrable (fun ω => q ω * f ω) P :=
      hfi.bdd_mul (hqm.mono h2 le_rfl).aestronglyMeasurable
        (Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (μ := P) (m := G₂)
      hqm.stronglyMeasurable (by simpa using hqfi) hfi
    have h4 : P[fun ω => q ω * f ω|G₂] =ᵐ[P] fun ω => q ω * P[f|G₂] ω := by simpa using hpull
    have h5 := hg.2.2 (t • ψ)
    rw [hqf]
    filter_upwards [h4, h5, hrel] with ω a a5 e
    have hcv : QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ AX ω) ⇑(t • ψ) ⇑(t • ψ) = t ^ 2 * S ω := by
      rw [hSdef]
      simp only [e]
      exact zeroGFFTestCov_smul_all _ ψ t
    have a6 : P[f|G₂] ω = ((Real.exp (-(1 / 2) * (t ^ 2 * S ω)) : ℝ) : ℂ) := by
      rw [← hcv]
      exact a5
    rw [a, a6, hq]
    unfold cis charGaussian
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key := ae_eq_of_condChar h12 h2 hm0 hgm hmm hSm hSC c1 c2
  let _ : MeasurableSpace (Set ℂ) := InteractingSLE.hittingSigma
  obtain ⟨Ψ₀, hΨ₀, hm⟩ := Measurable.exists_eq_measurable_comp (f := AX) hmm
  refine ⟨fun c => Ψ₀ (c.finiteTrace ∩ QuantumZipper.H), hΨ₀.comp measurable_finiteTrace_H, ?_⟩
  filter_upwards [key, hAXX] with ω a e _
  show g ω ψ = Ψ₀ ((X ω).finiteTrace ∩ QuantumZipper.H)
  rw [a, hm, Function.comp_apply, e]

end IGBlueprint.PrintedIV
