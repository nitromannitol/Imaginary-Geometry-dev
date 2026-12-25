import IGBlueprint.S76WeldingRoot
import IGBlueprint.Lib.N76_5Steps
import IGBlueprint.Lib.N76_5Prefix
import IGBlueprint.Lib.N76_5Six
import IGBlueprint.Lib.N76_5Kernel
import IGBlueprint.Lib.N76_4ConeField
import IGBlueprint.Lib.N76_5SeamLimit
import IGBlueprint.Lib.N76_5Library
import IGBlueprint.Lib.N76_5LoopsRoot
import IGBlueprint.Lib.N76_5Tail
import IGBlueprint.Lib.N76_5InitRoot
import IGBlueprint.Lib.N76_5Near
import IGBlueprint.Lib.N76_5FarFinal

/-! The root of Lemma 76.5.  The assembly `n76_5_of` is proved from `n76_4`, the four statements of
`N76_5Facts` and the steps of `N76_5Steps`; `n76_3` and `n76_4` are the nodes 76.3 and 76.4. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

theorem stmt76_4 : Stmt76_4 := fun γ W T ℓ hγ hW hT hℓ P q hP hq R hR A hA =>
  (((n76_4 γ W T ℓ hγ hW hT hℓ P q hP hq).2.1 R hR).2 A hA).1

/-- **The assembly.** -/
theorem n76_5_of (h4 : Stmt76_4) (ha : PrefixContinuity) (hb : ExhaustingLoops) (hb' : InitialSideAgreement)
    (hc : TailAgreement) (hd : KernelMeasurable) (he : MarkProbability) (hf : MarkedPrefixLimit)
    (hg : SeamLimit) (hh : NearFieldBound) (hi : FarFieldBound)
    (γ W : ℝ) (P : Measure (C(ℝ, ℝ) × PlaneField)) (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (K : (ℝ × ℝ) → Measure Curve) (S : Setup γ W P D q K) (φ : ℝ → ℝ) (hφ : Bump φ) :
    ProbKernelOn square K ∧ AEMeasurable K (mixing q) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
      c*(Real.exp (-γ*r/2))^(1+2*W/γ^2) ≤ (marked γ W P (event γ r D)).toReal ∧
      (marked γ W P (event γ r D)).toReal ≤ C*(Real.exp (-γ*r/2))^(1+2*W/γ^2)) ∧
    WeakFor Curve.fd atTop
      (fun r => (conditioned γ W P D r).map (fun x => markNormalized γ (D x.1) x.1.1 x.2))
      (Measure.bind (mixing q) K) ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
      ENNReal.ofReal (1-ε) ≤ conditioned γ W P D r {x | beadBounds γ r C φ (D x.1) x} := by
  obtain ⟨L, hL, hLK⟩ := hd h4 γ W P D q K S ha hb hb'
  have hprob : ∀ p ∈ square, IsProbabilityMeasure (K p) := by
    rintro ⟨T, ℓ⟩ ⟨hT, hℓ⟩
    obtain ⟨R, A, hR, hKe, hA⟩ := S.hK T ℓ hT hℓ
    haveI := hR.1
    rw [hKe]
    infer_instance
  have hsq : ∀ᵐ p ∂ mixing q, p ∈ square :=
    (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)).ae_le
      (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))
  have hP := he γ W P D q K S
  have hpre := hf γ W P D q K S ha
  refine ⟨⟨⟨L, hL, hLK⟩, hprob⟩, ⟨L, hL, hsq.mono fun p hp => (hLK hp).symm⟩, hP,
    hg γ W P D q K S hb hb' hpre ⟨L, hL, hLK⟩ h4, fun ε hε => ?_⟩
  have hε2 : ε/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨C1, hC1, h1⟩ := hh γ W P D q K S hb hb' hpre φ hφ _ hε2
  obtain ⟨C2, _, h2⟩ := hi γ W P D q K S hc φ hφ _ hε2
  obtain ⟨c, _, hc0, _, hbd⟩ := hP
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  filter_upwards [h1, h2, hbd] with r h1 h2 hbd
  have hpos : 0 < (marked γ W P (event γ r D)).toReal :=
    lt_of_lt_of_le (mul_pos hc0 (Real.rpow_pos_of_pos (Real.exp_pos _) _)) hbd.1
  have h0 := (ENNReal.toReal_pos_iff.1 hpos)
  have huniv : conditioned γ W P D r univ = 1 := by
    unfold conditioned normalize
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel h0.1.ne' h0.2.ne]
  have hbad : conditioned γ W P D r {x | beadBounds γ r (max C1 C2) φ (D x.1) x}ᶜ ≤ ENNReal.ofReal ε := by
    have hsub : {x : MarkedConeSample | beadBounds γ r (max C1 C2) φ (D x.1) x}ᶜ ⊆
        {x | ¬ nearBound γ C1 φ (D x.1) x} ∪ {x | ¬ farBound γ r C2 φ (D x.1) x} := by
      intro x hx
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      obtain ⟨hn, a, ha', hfar⟩ := h
      exact hx ⟨fun y hy => (hn y hy).trans (le_max_left _ _), a, ha', fun y hy =>
        ⟨(hfar y hy).1.trans (le_max_right _ _),
          (hfar y hy).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
    rw [← ENNReal.ofReal_add hε2.1.le hε2.1.le, add_halves]
  rw [ENNReal.ofReal_sub 1 hε.1.le, ENNReal.ofReal_one, tsub_le_iff_right, ← huniv]
  exact (measure_univ_le_add_compl _).trans (add_le_add le_rfl hbad)

/-- The readings of 76.3, for every pair of parameters. A thin cone law exists, so 76.3
applies. -/
theorem diskReadings_all : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) → DiskReadings γ W := by
  intro γ W hγ hW
  obtain ⟨P0, hP0⟩ := IGBlueprint.Lib.N76_4Cone.cone_exists γ W hγ hW
  exact (n76_3 γ W hγ hW P0 hP0).1

/-- The readings of the bead disks and of the wedge, from 76.3. -/
theorem beadReadings : BeadReadings := by
  intro γ W hγ hW
  obtain ⟨P0, hP0⟩ := IGBlueprint.Lib.N76_4Cone.cone_exists γ W hγ hW
  have h := n76_3 γ W hγ hW P0 hP0
  exact ⟨h.1, fun M hM => (h.2.1 M hM).1⟩

theorem prefixContinuity : PrefixContinuity :=
  prefixContinuity_of_sigmaFinite fun γ W hγ hW N hN =>
    ((diskReadings_all γ W hγ hW).2.2.2 N hN).1

theorem exhaustingLoops : ExhaustingLoops :=
  exhaustingLoops_of_readings beadReadings

theorem initialSideAgreement : InitialSideAgreement :=
  IGBlueprint.Lib.N76_5Tail.Init.initialSideAgreement_of beadReadings

theorem tailAgreement : TailAgreement :=
  IGBlueprint.Lib.N76_5Tail.tailAgreement_frozen diskReadings_all

theorem markProbability : MarkProbability :=
  markProbability_of_disk diskReadings_all library_poisson

theorem markedPrefixLimit : MarkedPrefixLimit :=
  markedPrefixLimit_of diskReadings_all library_poisson

theorem farFieldBound : FarFieldBound :=
  farFieldBound_of_disk diskReadings_all

end IGBlueprint.N765

namespace IGBlueprint

/-- The statement of `n76_5`, the bump being smooth and not analytic. -/
theorem n76_5_root (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (P : Measure (C(ℝ, ℝ) × PlaneField)) (hP : thinCone γ W P)
    (D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence)
    (q : ℝ → ℝ × ℝ → ℝ) (K : (ℝ × ℝ) → Measure Curve)
    (hD : AEMeasurable D ((zipperOrientedLaw γ W).prod P))
    (hWeld : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, weldedSeam γ (D x) x.1)
    (hField : ∀ᵐ x ∂(zipperOrientedLaw γ W).prod P, ∀ n, ((D x n).2).resolve γ x.1 x.2.2)
    (hLaw : quantumWedge γ W (((zipperOrientedLaw γ W).prod P).map D))
    (hq : hasBeadDensities γ (((zipperOrientedLaw γ W).prod P).map D) q)
    (hK : ∀ T ℓ, T ∈ Icc 1 2 → ℓ ∈ Icc 1 2 →
      ∃ R A, bridgeBeads γ T ℓ (((zipperOrientedLaw γ W).prod P).map D) q R ∧
        K (T,ℓ) = R.map A ∧ ∀ᵐ X ∂ R, diagonalWeld γ ℓ X T (A X))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ (∀ x, 0 ≤ φ x) ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ Ioo 0 1 ∧ ∫ x, φ x = 1) :
    let J := ((zipperOrientedLaw γ W).prod P).prod (normalize (volume.restrict (Icc 1 2)))
    let E := fun r => {x : MarkedConeSample | smallBead γ r (D x.1) x.2}
    let R := fun r => normalize (J.restrict (E r))
    let δ := fun r => Real.exp (-γ*r/2)
    let p := 2*W/γ^2
    let B := normalize (weight (volume.restrict (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2))
      (fun u => q u.1 (u.2,u.2)))
    let Q := Measure.bind B K
    ProbKernelOn (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) K ∧ AEMeasurable K B ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in atTop,
      c*(δ r)^(1+p) ≤ (J (E r)).toReal ∧ (J (E r)).toReal ≤ C*(δ r)^(1+p)) ∧
    WeakFor Curve.fd atTop
      (fun r => (R r).map (fun x => markNormalized γ (D x.1) x.1.1 x.2)) Q ∧
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ᶠ r in atTop,
      ENNReal.ofReal (1-ε) ≤ R r {x | beadBounds γ r C φ (D x.1) x} := by
  intro J E R δ p B Q
  exact N765.n76_5_of N765.stmt76_4 N765.prefixContinuity N765.exhaustingLoops
    N765.initialSideAgreement N765.tailAgreement IGBlueprint.Lib.N76_5Kernel.kernelMeasurable
    N765.markProbability N765.markedPrefixLimit IGBlueprint.Lib.N76_5Seam.seamLimit
    N765.nearFieldBound N765.farFieldBound
    γ W P D q K ⟨hγ, hW, hP, hD, hWeld, hField, hLaw, hq, hK⟩ φ hφ

end IGBlueprint
