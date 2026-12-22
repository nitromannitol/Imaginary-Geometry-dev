import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1Factor
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1_CommonMean
import IGBlueprint.Lib.N27_1_ReadFinalCore
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N30_2ReadIndependence

set_option autoImplicit false
set_option maxHeartbeats 800000

/-! The stage decomposition per sample for a ray in a proper domain: at the
minimum of a rational time and the exit of one exhaustion level, the field minus
a grounded mean is a Gaussian field off the trace, given the stopped record. -/

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib MeasureTheory Set Filter

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A conditional probability given a completed observation can be checked on
the events of the observation itself. Complex version. -/
theorem condExp_readSigma_of_comapC [IsFiniteMeasure P] {H : Type} [MeasurableSpace H]
    {F : Ω → H} (hF : Measurable F) {Y k : Ω → ℂ} (hY : Integrable Y P) (hk : Integrable k P)
    (hkm : Measurable[MeasurableSpace.comap F inferInstance] k)
    (h : ∀ S : Set H, MeasurableSet S → ∫ ω in F ⁻¹' S, k ω ∂P = ∫ ω in F ⁻¹' S, Y ω ∂P) :
    condExp (readSigma P F) P Y =ᵐ[P] k := by
  have hle : readSigma P F ≤ mΩ := MeasurableSpace.generateFrom_le fun _ h => h.1
  have hco : MeasurableSpace.comap F inferInstance ≤ readSigma P F := by
    rintro s ⟨S, hS, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hF hS, F ⁻¹' S, ⟨S, hS, rfl⟩, Eventually.of_forall fun _ => Iff.rfl⟩
  have hknown : ∀ s, MeasurableSet[readSigma P F] s →
      ∃ t, MeasurableSet[MeasurableSpace.comap F inferInstance] t ∧ s =ᵐ[P] t := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := N30_2ReadIndependence.known_of_readSigma (P := P) F hs
    exact ⟨t, ht, hst.mono fun ω hω => propext hω⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hY (fun _ _ _ => hk.integrableOn)
    (fun s hs _ => ?_) (hkm.mono hco le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨t, ⟨S, hS, rfl⟩, hst⟩ := hknown s hs
  rw [setIntegral_congr_set hst, setIntegral_congr_set hst]
  exact h S hS

/-- Conditional Gaussian data for the law of a sample map, read on the sample. -/
theorem greenGiven_pull_law [IsFiniteMeasure P] {Z B : Type} [MeasurableSpace Z]
    [MeasurableSpace B] {U : Window} {ψ : Ω → Z} (hψ : Measurable ψ) {R : Z → B}
    (hR : Measurable R) {h M : Z → Fld U} (hh : Measurable h) {A : Z → Set ℂ}
    (hG : GreenGiven (P.map ψ) (readSigma (P.map ψ) R) h M A) :
    GreenGiven P (readSigma P (fun x => R (ψ x))) (fun x => h (ψ x)) (fun x => M (ψ x))
      (fun x => A (ψ x)) := by
  obtain ⟨hMm, hMk, hchar⟩ := hG
  have hle : readSigma (P.map ψ) R ≤ ‹MeasurableSpace Z› :=
    N21_3.readSigma_le (P.map ψ) R
  refine ⟨hMm.comp_measurable hψ, fun D hD => ?_, fun φ => ?_⟩
  · obtain ⟨C, hC, hCe⟩ := hMk D hD
    obtain ⟨E, hE, hEe⟩ := N30_2ReadIndependence.known_of_readSigma (P := P.map ψ) R hC
    obtain ⟨S, hS, rfl⟩ := hE
    refine ⟨(fun x => R (ψ x)) ⁻¹' S, ?_, ?_⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨(hR.comp hψ) hS, _, ⟨S, hS, rfl⟩, Eventually.of_forall fun _ => Iff.rfl⟩
    · exact ae_of_ae_map (p := fun z => z ∈ M ⁻¹' D ↔ z ∈ R ⁻¹' S) hψ.aemeasurable
        (by filter_upwards [hCe, hEe] with z h1 h2 using h1.trans h2)
  · let f : Z → ℂ := fun z => cis (h z φ)
    have hf : Measurable f :=
      N21_2.continuous_cis.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp hh)
    have hfb (z : Z) : ‖f z‖ ≤ 1 := le_of_eq (Complex.norm_exp_ofReal_mul_I _)
    have hfJ : Integrable f (P.map ψ) :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hfb)
    have hfP : Integrable (fun x => f (ψ x)) P :=
      Integrable.of_bound (hf.comp hψ).aestronglyMeasurable 1 (ae_of_all _ fun x => hfb (ψ x))
    set g := condExp (readSigma (P.map ψ) R) (P.map ψ) f with hgdef
    have hgs : StronglyMeasurable[readSigma (P.map ψ) R] g := stronglyMeasurable_condExp
    have hga : Measurable g := (hgs.mono hle).measurable
    obtain ⟨b, hb, hgb⟩ := N22_1.factor_known (P := P.map ψ) (F := R) (M := g)
      hR.aemeasurable hga.aemeasurable
      (fun D hD => ⟨g ⁻¹' D, hgs.measurable hD, ae_of_all _ fun _ => Iff.rfl⟩)
    have hbR : Integrable (b ∘ R) (P.map ψ) := integrable_condExp.congr hgb
    have hk : Integrable (fun x => b (R (ψ x))) P := hbR.comp_measurable hψ
    have hce : condExp (readSigma P (fun x => R (ψ x))) P (fun x => f (ψ x)) =ᵐ[P]
        fun x => b (R (ψ x)) := by
      refine condExp_readSigma_of_comapC (F := fun x => R (ψ x)) (hR.comp hψ) hfP hk
        (hb.comp (comap_measurable _)) fun S hS => ?_
      change ∫ x in ψ ⁻¹' (R ⁻¹' S), b (R (ψ x)) ∂P = ∫ x in ψ ⁻¹' (R ⁻¹' S), f (ψ x) ∂P
      have h1 := setIntegral_map (μ := P) (g := ψ) (f := b ∘ R) (s := R ⁻¹' S) (hR hS)
        hbR.aestronglyMeasurable hψ.aemeasurable
      have h2 := setIntegral_map (μ := P) (g := ψ) (f := f) (s := R ⁻¹' S) (hR hS)
        hf.aestronglyMeasurable hψ.aemeasurable
      have hS' : MeasurableSet[readSigma (P.map ψ) R] (R ⁻¹' S) :=
        MeasurableSpace.measurableSet_generateFrom
          ⟨hR hS, _, ⟨S, hS, rfl⟩, Eventually.of_forall fun _ => Iff.rfl⟩
      have h3 : ∫ z in R ⁻¹' S, g z ∂P.map ψ = ∫ z in R ⁻¹' S, f z ∂P.map ψ :=
        setIntegral_condExp hle hfJ hS'
      exact h1.symm.trans ((setIntegral_congr_ae (hR hS)
        (hgb.mono fun z hz _ => hz.symm)).trans (h3.trans h2))
    refine hce.trans ?_
    exact ae_of_ae_map (p := fun z => b (R z) =
        charGaussian (M z φ) (greenCov (A z) φ φ)) hψ.aemeasurable
      (by filter_upwards [hgb, hchar φ] with z h1 h2 using h1.symm.trans h2)

/-- **Stage decomposition, proper domain.** -/
theorem proper_stage {p : Seed} (hp : p.good) [IsProbabilityMeasure P] {V : Window}
    {m : ℂ → ℝ} (hU : properData V m) {H : Ω → Fld V} {γ : Ω → Ray}
    (hlaw : HasLawOn P (fun x => (γ x, H x)) (maximal p V m)) (i : ℕ) (q : ℝ) :
    ∃ Y : Ω → Fld V, AEMeasurable Y P ∧
      GreenGiven P (readSigma P (fun x =>
          (min q ((γ x i).exitTime (exhauster V i)),
            (γ x i).absolute (min q ((γ x i).exitTime (exhauster V i))))))
        Y (fun _ => 0)
        (fun x => points V \ (γ x i).trace (min q ((γ x i).exitTime (exhauster V i)))) ∧
      ∀ᵐ x ∂P, (γ x i).stoppedAt (exhauster V i) ∧
        (γ x i).grounded p m (min q ((γ x i).exitTime (exhauster V i))) (H x - Y x) := by
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  set W := exhauster V i with hWdef
  have hW : exitWindow W V := ((N27_1.exhausts_exhauster h22 hp hU).1 i).1
  have hJ := N27_1.exitJoint_spec h22 hp hU hW
  have hmax := (N27_1.maximal_spec h22 hp hU).2.2 i
  set J := exitJoint p m W V with hJdef
  haveI : IsProbabilityMeasure J := hJ.1.1
  -- the pair read at this level has the exit law
  have hpa : AEMeasurable (fun x => (γ x i, H x)) P := by
    have hm : Measurable fun z : MaxPair V => (z.1 i, z.2) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact hm.comp_aemeasurable hlaw.1
  set ψ := hpa.mk _ with hψdef
  have hψ : Measurable ψ := hpa.measurable_mk
  have hψe : ∀ᵐ x ∂P, (γ x i, H x) = ψ x := hpa.ae_eq_mk
  have hPψ : P.map ψ = J := by
    have hm : Measurable fun z : MaxPair V => (z.1 i, z.2) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    rw [← Measure.map_congr hpa.ae_eq_mk, ← hmax.2, ← hlaw.2,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hlaw.1]
    rfl
  -- the stop
  let τ : PlaneRay → ℝ := fun e => min q (e.exitTime W)
  have hex := N27_1.Q025.Items.exitStop_exit hJ
  have hτ : exitStop W J τ :=
    ⟨N27_1.Q025.Items.recordStop_min_const hex.1 q, ae_of_all _ fun _ => min_le_right _ _⟩
  obtain ⟨M, hgr, hG⟩ := hJ.2.2 τ hτ
  let R : ExitPair V → ℝ × PlaneRay := fun z => (τ z.1, z.1.absolute (τ z.1))
  have hτJ : AEMeasurable (fun z : ExitPair V => τ z.1) J :=
    hτ.1.1.comp_measurable measurable_fst
  have hcont : ∀ᵐ z ∂J, z.1 ∈ N20_0.planeCont := N22_1.exit_continuous hJ
  have hRJ : AEMeasurable R J :=
    hτJ.prodMk (N22_1.aemeasurable_absolute measurable_fst hcont hτJ)
  set R' := hRJ.mk R with hR'def
  have hR' : Measurable R' := hRJ.measurable_mk
  have hsigJ : readSigma J R = readSigma J R' := N21_1Pair.disk_readSigma_congr hRJ.ae_eq_mk
  have hG' : GreenGiven (P.map ψ) (readSigma (P.map ψ) R') Prod.snd M
      (fun z => points V \ z.1.trace (τ z.1)) := by
    rw [hPψ, ← hsigJ]
    exact hG
  have hpull := greenGiven_pull_law (P := P) hψ hR' measurable_snd hG'
  have hsig : readSigma P (fun x => R' (ψ x)) = readSigma P (fun x =>
      (τ (γ x i), (γ x i).absolute (τ (γ x i)))) := by
    refine N21_1Pair.disk_readSigma_congr ?_
    have h1 : ∀ᵐ x ∂P, R' (ψ x) = R (ψ x) :=
      ae_of_ae_map (p := fun z => R' z = R z) hψ.aemeasurable
        (by rw [hPψ]; exact hRJ.ae_eq_mk.symm)
    filter_upwards [h1, hψe] with x h1 h2
    rw [h1, ← h2]
  have hres := N27_1.Q025.Items.greenGiven_residual _ (mΩ := mΩ)
    (N21_3.readSigma_le P _) (measurable_snd.comp hψ).aemeasurable hpull
  have hMm : AEMeasurable (fun x => M (ψ x)) P := hpull.1
  have hsub : Measurable fun z : Fld V × Fld V => z.1 - z.2 :=
    LQGMetric.measurable_distOn_iff.2 fun φ =>
      ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst).sub
        ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
  have hA : (fun x => points V \ (ψ x).1.trace (τ (ψ x).1)) =ᵐ[P]
      fun x => points V \ (γ x i).trace (τ (γ x i)) :=
    hψe.mono fun x hx => by
      change points V \ (ψ x).1.trace (τ (ψ x).1) = _
      rw [← hx]
  refine ⟨fun x => (ψ x).2 - M (ψ x), ?_, ?_, ?_⟩
  · exact hsub.comp_aemeasurable ((measurable_snd.comp hψ).aemeasurable.prodMk hMm)
  · have h := hsig ▸ hres
    refine ⟨h.1, h.2.1, fun φ => (h.2.2 φ).trans ?_⟩
    filter_upwards [hA] with x hx
    change charGaussian _ (greenCov (points V \ (ψ x).1.trace (τ (ψ x).1)) φ φ) =
      charGaussian _ (greenCov (points V \ (γ x i).trace (τ (γ x i))) φ φ)
    rw [hx]
  · have h1 : ∀ᵐ x ∂P, (ψ x).1.stoppedAt W ∧
        (ψ x).1.grounded p m (τ (ψ x).1) (M (ψ x)) :=
      ae_of_ae_map (p := fun z : ExitPair V => z.1.stoppedAt W ∧
          z.1.grounded p m (τ z.1) (M z)) hψ.aemeasurable
        (by rw [hPψ]; filter_upwards [hJ.2.1, hgr] with z a b using ⟨a.1, b⟩)
    filter_upwards [h1, hψe] with x h1 h2
    have he1 : (ψ x).1 = γ x i := congrArg Prod.fst h2.symm
    have he2 : (ψ x).2 = H x := congrArg Prod.snd h2.symm
    rw [← he1, ← he2, sub_sub_cancel]
    exact h1

end IGBlueprint.Lib.N27_5
