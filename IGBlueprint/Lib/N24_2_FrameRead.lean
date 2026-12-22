import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N21_1PairCodeFiltration
import IGBlueprint.Lib.N21_1PairCodePast
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N24_2_RestLaw
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N77_5Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N24_2_FieldLaw
import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N21_2SupportRead
import IGBlueprint.Lib.N25_6ProjectionMeasure
import IGBlueprint.Lib.N24_2_Survives
import IGBlueprint.Lib.N24_2_Frame
import IGBlueprint.Lib.N21_2ReciprocalRead

/-! The split of the phase along an orthonormal frame in the surviving domain at a fixed time,
for the conditional field given the branch history. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

/-- The kernel read of `field_read` for every bounded measurable functional of the field. -/
private theorem kernel_read {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)] {f : DiskField → ℂ} (hf : Measurable f)
    (hb : ∀ h, ‖f h‖ ≤ 1) :
    ∀ᵐ x ∂J.map pack,
      condExp (readSigma J (fun y : DiskPair => y.1.record a s)) J
        (fun y => f y.2) (unpack x) =
      ∫ h, f h ∂(fieldAt (J.map pack) s (hist s x)) := by
  obtain ⟨hpack, hunpack, hhist, hunp, hae⟩ := run_data hq ha hJ
  obtain ⟨hrm, hrec, F, hF, hFr⟩ := hist_record a s
  haveI : IsProbabilityMeasure J := hJ.1
  have hsnd : Measurable (Prod.snd : Run → DiskField) := measurable_snd
  have h1 : Given (J.map pack) (hist s) id (condDistrib id (hist s) (J.map pack)) :=
    N21_2.given_condDistrib (hhist s).aemeasurable aemeasurable_id
  have h2 := N29_2.given_comp_output h1 hsnd
  set κ := (condDistrib id (hist s) (J.map pack)).map (Prod.snd : Run → DiskField) with hκ
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hsnd
  have hκa : ∀ c, κ c = fieldAt (J.map pack) s c := fun c => by
    rw [hκ, Kernel.map_apply _ hsnd]; rfl
  have h3 : Given (J.map pack) (hist s) (Prod.snd : Run → DiskField) (fun c => κ c) := by
    have he : (fun x => (condDistrib id (hist s) (J.map pack) x).map Prod.snd)
        = (fun c => κ c) := funext fun c => by rw [hκ, Kernel.map_apply _ hsnd]
    rw [he] at h2
    exact h2
  have hR : Measurable (fun y : DiskPair => y.1.record a s) :=
    (N35_2.measurable_fixed_record a s).comp measurable_fst
  have hr : ∀ᵐ x ∂J.map pack, F ((unpack x).1.record a s) = hist s x := by
    filter_upwards [hae] with x hx using hFr x hx.2
  have h4 := RMk.given_congr h3
    (F' := F ∘ ((fun y : DiskPair => y.1.record a s) ∘ unpack))
    (hr.mono fun x hx => hx.symm) (Filter.EventuallyEq.rfl)
  have hinv : ∀ᵐ x ∂J.map pack,
      recAt a s (F (((fun y : DiskPair => y.1.record a s) ∘ unpack) x))
        = ((fun y : DiskPair => y.1.record a s) ∘ unpack) x := by
    filter_upwards [hr] with x hx
    show recAt a s (F ((unpack x).1.record a s)) = (unpack x).1.record a s
    rw [hx, hrec x]
  have h5 := given_code (H := (fun y : DiskPair => y.1.record a s) ∘ unpack)
    (D := F) (F := recAt a s) (K := fun c => κ c) (hR.comp hunpack) hF hrm hinv h4
  have h6 : Given (J.map pack) (((fun y : DiskPair => y.1.record a s)) ∘ unpack)
      ((Prod.snd : DiskPair → DiskField) ∘ unpack) (κ.comap F hF) := h5
  have h7 := N21_2.given_pushforward (P := J.map pack) (I := unpack) hunpack.aemeasurable
    (H := fun y : DiskPair => y.1.record a s) (F := (Prod.snd : DiskPair → DiskField))
    (K := κ.comap F hF) hR.aemeasurable measurable_snd.aemeasurable h6
  rw [hunp] at h7
  have h8 := N21_2.condExp_readSigma_given (P := J) hR h7 hf hb
  rw [← hunp] at h8
  have h9 := ae_of_ae_map hunpack.aemeasurable h8
  rw [hunp] at h9
  filter_upwards [h9, hr] with x hx hx'
  refine hx.trans ?_
  show ∫ h, f h ∂(κ (F ((unpack x).1.record a s))) = _
  rw [hx', hκa]

theorem frame_read_at {q b C : ℝ} {a : CircleWord} (hq : 0 < q) (ha : a.legal)
    {J : Measure DiskPair} (hJ : DiskSurvival q b C a J) (s : ℝ≥0)
    [IsProbabilityMeasure (J.map pack)]
    {n : ℕ} (v : Fin n → DiskTest) (hv : OrthonormalTests v) (u : Fin n → ℝ) (φ : DiskTest) :
    ∀ᵐ c ∂(J.map pack).map (hist s),
      (∀ i, tsupport (⇑(v i)) ⊆ (decodeRadial c).dom s) →
        splitPhase (fieldAt (J.map pack) s c) v u φ := by
  obtain ⟨hpack, hunpack, hhist, hunp, hae⟩ := run_data hq ha hJ
  haveI : IsProbabilityMeasure J := hJ.1
  set K : Set ℂ := ⋃ i, tsupport (v i : ℂ → ℝ) with hKdef
  have hK : IsCompact K := isCompact_iUnion fun i => (v i).hasCompactSupport
  obtain ⟨E, hE, hEx⟩ := survive_code K hK s
  obtain ⟨-, -, F, hF, hFr⟩ := hist_record a s
  obtain ⟨-, hrem, hco, hre⟩ := frame_read v u φ a q C
  have hdom : ∀ c : RadialCode,
      (decodeRadial (stopRadialCode s c)).dom s = (decodeRadial c).dom s := by
    intro c
    refine N27_1.DiskCongr.radialDomain_congr fun r hr => ?_
    have h := congrFun (congrArg Prod.fst (past_of_stopRadialCode c s)) r
    have h' : (decodeRadial c).W (min s r) = (decodeRadial (stopRadialCode s c)).W r := h
    rw [min_eq_right (show r ≤ s from hr)] at h'
    exact h'.symm
  have pull : ∀ {p : DiskPair → Prop}, (∀ᵐ y ∂J, p y) → ∀ᵐ x ∂J.map pack, p (unpack x) := by
    intro p h
    exact ae_of_ae_map hunpack.aemeasurable (by rw [hunp]; exact h)
  set recd : DiskPair → RMk.Rec := fun y => y.1.record a s with hrecd
  have hR : Measurable recd :=
    (N35_2.measurable_fixed_record a s).comp measurable_fst
  set B : Set DiskPair := (fun y => F (recd y)) ⁻¹' E with hBdef
  have hBm : MeasurableSet B := (hF.comp hR) hE
  have hBG : MeasurableSet[readSigma J recd] B :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨hBm, recd ⁻¹' (F ⁻¹' E), ⟨F ⁻¹' E, hF hE, rfl⟩, .of_forall fun _ => Iff.rfl⟩
  have hBP : ∀ᵐ x ∂J.map pack, (unpack x ∈ B ↔ hist s x ∈ E) := by
    filter_upwards [hae] with x hx
    show F (recd (unpack x)) ∈ E ↔ _
    rw [show F (recd (unpack x)) = hist s x from hFr x hx.2]
  have hBsurv : ∀ᵐ x ∂J.map pack, (unpack x ∈ B ↔ K ⊆ (decodeRadial x.1).dom s) := by
    filter_upwards [hBP, hae] with x h1 h2
    exact h1.trans (hEx x h2.1.1 h2.1.2.1)
  set Y : DiskPair → ℂ := fun y => cis (osc v u y.2) with hYdef
  set R : DiskPair → ℂ := fun y => cis (remEval v φ y.2) with hRdef
  set γ := charGaussian 0 (∑ i, (u i)^2) with hγ
  have hcis : Measurable cis := by
    unfold cis
    exact Complex.measurable_exp.comp (Complex.measurable_ofReal.mul_const _)
  have hYm : Measurable Y := hcis.comp ((measurable_osc v u).comp measurable_snd)
  have hRm : Measurable R := hcis.comp ((measurable_remEval v φ).comp measurable_snd)
  set G := readSigma J recd with hG
  set Jσ := G ⊔ observed (remainder v (a.harmonic q C) ∘ (Prod.snd : DiskPair → DiskField))
    with hJσ
  have hGle : G ≤ (Prod.instMeasurableSpace : MeasurableSpace DiskPair) :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hJσle : Jσ ≤ (Prod.instMeasurableSpace : MeasurableSpace DiskPair) :=
    sup_le hGle (hrem.comp measurable_snd).comap_le
  have hGJ : G ≤ Jσ := le_sup_left
  -- `G` and `Jσ` are local instances from here on; restore the product space
  letI : MeasurableSpace DiskPair := Prod.instMeasurableSpace
  have hRσ : Measurable[Jσ] R := by
    have h1 : Measurable[Jσ] (remainder v (a.harmonic q C) ∘ (Prod.snd : DiskPair → DiskField)) :=
      (comap_measurable _).mono (le_sup_right (a := G)) le_rfl
    have h2 := hcis.comp ((LQGMetric.measurable_distOn_apply φ).comp h1)
    refine (congrArg (fun f : DiskPair → ℂ => Measurable[Jσ] f) ?_).mp h2
    funext y
    show cis (remainder v (a.harmonic q C) y.2 φ) = cis (remEval v φ y.2)
    rw [hre]
  have hbd : ∀ {f : DiskPair → ℂ}, Measurable f → (∀ y, ‖f y‖ ≤ 1) → Integrable f J :=
    fun hf h => Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ h)
  have hYR : ∀ y, ‖Y y * R y‖ ≤ 1 := fun y => by
    rw [norm_mul, hYdef, hRdef]
    simp only [norm_cis_one, mul_one, le_refl]
  have hYi : Integrable Y J := hbd hYm fun y => (norm_cis_one _).le
  have hRi : Integrable R J := hbd hRm fun y => (norm_cis_one _).le
  have hYRi : Integrable (fun y => Y y * R y) J := hbd (hYm.mul hRm) hYR
  have hproj : ∀ᵐ y ∂J, (∀ i, tsupport (v i : ℂ → ℝ) ⊆ y.1.dom s) →
      condExp Jσ J (fun ω : DiskPair =>
        cis (∑ i, u i * coefficients v (a.harmonic q C) ω.2 i)) y = γ :=
    (hJ.2.2.2 (fun _ => s) (N21_2.radialRecordStop_const _ s)).1 n v hv u
  have hY : (fun ω : DiskPair =>
      cis (∑ i, u i * coefficients v (a.harmonic q C) ω.2 i)) = Y :=
    funext fun ω => by rw [hco]
  rw [hY] at hproj
  set g := condExp Jσ J Y with hgdef
  have hgm : Measurable g := (stronglyMeasurable_condExp.mono hJσle).measurable
  have hg : ∀ᵐ y ∂J, y ∈ B → g y = γ := by
    have h1 : ∀ᵐ x ∂J.map pack, unpack x ∈ B → g (unpack x) = γ := by
      filter_upwards [pull hproj, hBsurv] with x h2 h3 hx
      exact h2 (iUnion_subset_iff.1 (h3.1 hx))
    have h4 := (ae_map_iff (p := fun y => y ∈ B → g y = γ) hunpack.aemeasurable
      (MeasurableSet.imp hBm (measurableSet_eq_fun hgm measurable_const))).2 h1
    rwa [hunp] at h4
  have hBJ : MeasurableSet[Jσ] B := hGJ _ hBG
  have hfs : StronglyMeasurable[Jσ] (B.indicator R) :=
    (hRσ.stronglyMeasurable).indicator hBJ
  have hprod : (fun y => (ContinuousLinearMap.mul ℝ ℂ) (B.indicator R y) (Y y))
      = B.indicator (fun y => Y y * R y) := by
    funext y
    by_cases hy : y ∈ B
    · simp [hy, mul_comm]
    · simp [hy]
  have hpull := condExp_bilin_of_stronglyMeasurable_left (μ := J) (m := Jσ)
    (ContinuousLinearMap.mul ℝ ℂ) (f := B.indicator R) (g := Y) hfs
    (by rw [hprod]; exact hYRi.indicator (hGle _ hBG)) hYi
  rw [hprod] at hpull
  have hstep : J[B.indicator (fun y => Y y * R y)|Jσ] =ᵐ[J] γ • B.indicator R := by
    filter_upwards [hpull, hg] with y h1 h2
    rw [h1]
    by_cases hy : y ∈ B
    · simp only [ContinuousLinearMap.mul_apply', Pi.smul_apply, smul_eq_mul,
        indicator_of_mem hy]
      rw [← hgdef, h2 hy, mul_comm]
    · simp [hy]
  have hD : ∀ᵐ y ∂J, y ∈ B →
      (J[fun y => Y y * R y|G]) y = γ * (J[R|G]) y := by
    have h1 := condExp_indicator (μ := J) (m := G) hYRi hBG
    have h2 := condExp_condExp_of_le (μ := J) (f := B.indicator (fun y => Y y * R y))
      hGJ hJσle
    have h3 := condExp_congr_ae (m := G) hstep
    have h4 := condExp_smul (μ := J) γ (B.indicator R) G
    have h5 := condExp_indicator (μ := J) (m := G) hRi hBG
    filter_upwards [h1, h2, h3, h4, h5] with y e1 e2 e3 e4 e5 hy
    have := e1.symm.trans (e2.symm.trans (e3.trans e4))
    rw [indicator_of_mem hy, Pi.smul_apply, e5, indicator_of_mem hy, smul_eq_mul] at this
    exact this
  have h1 := kernel_read hq ha hJ s
    (f := fun h => cis (osc v u h) * cis (remEval v φ h))
    ((hcis.comp (measurable_osc v u)).mul (hcis.comp (measurable_remEval v φ)))
    (fun h => by rw [norm_mul, norm_cis_one, norm_cis_one, mul_one])
  have h2 := kernel_read hq ha hJ s (f := fun h => cis (remEval v φ h))
    (hcis.comp (measurable_remEval v φ)) (fun h => (norm_cis_one _).le)
  refine N21_2.ae_map_pred_standard (hhist s) ?_
  filter_upwards [h1, h2, pull hD, hBP, hae] with x e1 e2 e3 e4 e5 hsupp
  have hsupp' : K ⊆ (decodeRadial x.1).dom s := by
    refine iUnion_subset fun i => (hsupp i).trans (subset_of_eq ?_)
    exact hdom x.1
  have hxB : unpack x ∈ B := e4.2 ((hEx x e5.1.1 e5.1.2.1).2 hsupp')
  have h := e3 hxB
  show _ = γ * _
  rw [← e1, ← e2]
  exact h

end IGBlueprint.Lib.N24_2
