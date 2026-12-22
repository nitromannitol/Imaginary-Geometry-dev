import IGBlueprint.Lib.N34_4SplitChar
import IGBlueprint.Lib.N34_4LensWindow
import IGBlueprint.Lib.N30_2KnownMean

/-! Node 34.4, `bandNoise`, `disk_joint` for one pair of tests. On the event that the first
test lies in a clopen part of the observed domain and the second test vanishes near it,
the characteristic function of the first test factors off with the conditional mean of the
field and the variance in the part. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open QuantumZipper (testMeasPos testMeasNeg)

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- The windows which contain a compact set form a measurable set. -/
theorem measurableSet_window_contains {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {d : Window | K ⊆ points d} := by
  have e : {d : Window | K ⊆ points d}
      = ⋃ F ∈ {F : Set (Set ℂ) | F.Finite ∧ F ⊆ countableBasis ℂ ∧ K ⊆ ⋃₀ F},
          {d : Window | (⋃₀ F \ points d).Nonempty}ᶜ := by
    ext d
    simp only [mem_iUnion, mem_setOf_eq, mem_compl_iff, not_nonempty_iff_eq_empty,
      sdiff_eq_empty, exists_prop]
    constructor
    · intro h
      obtain ⟨b, hb, hfin, hcov⟩ := hK.elim_finite_subcover_image
        (b := {b ∈ countableBasis ℂ | b ⊆ points d}) (c := fun b => b)
        (fun b hb => isOpen_of_mem_countableBasis hb.1)
        (fun u hu => by
          obtain ⟨b, hb, hub, hbd⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
            (h hu) d.isOpen
          exact mem_biUnion ⟨hb, hbd⟩ hub)
      refine ⟨b, ⟨hfin, fun u hu => (hb hu).1, ?_⟩, sUnion_subset fun u hu => (hb hu).2⟩
      rwa [sUnion_eq_biUnion]
    · rintro ⟨F, ⟨-, -, hKF⟩, hFd⟩
      exact hKF.trans hFd
  rw [e]
  have hc : {F : Set (Set ℂ) | F.Finite ∧ F ⊆ countableBasis ℂ ∧ K ⊆ ⋃₀ F}.Countable := by
    have h0 : {t : Set (Set ℂ) | t.Finite ∧ t ⊆ countableBasis ℂ}.Countable :=
      countable_setOf_finite_subset (countable_countableBasis ℂ)
    have hsub : {F : Set (Set ℂ) | F.Finite ∧ F ⊆ countableBasis ℂ ∧ K ⊆ ⋃₀ F}
        ⊆ {t : Set (Set ℂ) | t.Finite ∧ t ⊆ countableBasis ℂ} := fun F hF => ⟨hF.1, hF.2.1⟩
    exact h0.mono hsub
  refine MeasurableSet.biUnion hc fun F hF => ?_
  have h : MeasurableSet {d : Window | (⋃₀ F \ points d).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom
      ⟨⋃₀ F, isOpen_sUnion fun b hb => isOpen_of_mem_countableBasis (hF.2.1 hb), rfl⟩
  exact h.compl

/-- The factorization of one test on an event of the conditioning, when the variance of the
sum splits there. -/
theorem setIntegral_split_char_on {Ω : Type} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {J : Measure Ω} [IsFiniteMeasure J]
    {Y Z a b v w : Ω → ℝ} (hY : AEMeasurable Y J) (hZ : AEMeasurable Z J)
    (ha : AEStronglyMeasurable[m] a J) (hv : AEStronglyMeasurable[m] v J)
    {E : Set Ω} (hE : MeasurableSet[m] E) (hv0 : ∀ᵐ ω ∂J, ω ∈ E → 0 ≤ v ω)
    (hsum : ∀ᵐ ω ∂J, ω ∈ E → (J[fun ω => cis (Y ω + Z ω)|m]) ω
      = charGaussian (a ω + b ω) (v ω + w ω))
    (hone : J[fun ω => cis (Z ω)|m] =ᵐ[J] fun ω => charGaussian (b ω) (w ω))
    {A : Set Ω} (hA : MeasurableSet[m] A) (hAE : A ⊆ E) :
    ∫ ω in A, cis (Y ω) * cis (Z ω) ∂J
      = ∫ ω in A, charGaussian (a ω) (v ω) * cis (Z ω) ∂J := by
  have hcis : Measurable cis := by
    unfold cis
    exact Complex.measurable_exp.comp (Complex.measurable_ofReal.mul_const _)
  have hfI : Integrable (fun ω => cis (Y ω + Z ω)) J :=
    Integrable.of_bound (hcis.comp_aemeasurable (hY.add hZ)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  have hgI : Integrable (fun ω => cis (Z ω)) J :=
    Integrable.of_bound (hcis.comp_aemeasurable hZ).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  have hsum' : J[fun ω => cis (E.indicator Y ω + Z ω)|m]
      =ᵐ[J] fun ω => charGaussian (E.indicator a ω + b ω) (E.indicator v ω + w ω) := by
    have e : (fun ω => cis (E.indicator Y ω + Z ω))
        = E.indicator (fun ω => cis (Y ω + Z ω))
          + Eᶜ.indicator (fun ω => cis (Z ω)) := by
      funext ω
      by_cases hω : ω ∈ E
      · simp [hω]
      · simp [hω]
    rw [e]
    filter_upwards [condExp_add (hfI.indicator (hm _ hE)) (hgI.indicator (hm _ hE.compl)) m,
      condExp_indicator hfI hE, condExp_indicator hgI hE.compl, hsum, hone]
      with ω h0 h1 h2 h3 h4
    rw [h0, Pi.add_apply, h1, h2]
    by_cases hω : ω ∈ E
    · simp [hω, h3 hω]
    · simp [hω, h4]
  have hind (f : Ω → ℝ) (hf : AEStronglyMeasurable[m] f J) :
      AEStronglyMeasurable[m] (E.indicator f) J := by
    obtain ⟨g, hg, he⟩ := hf
    refine ⟨E.indicator g, hg.indicator hE, ?_⟩
    filter_upwards [he] with ω h
    by_cases hω : ω ∈ E
    · simp [hω, h]
    · simp [hω]
  have h := setIntegral_split_char m hm (J := J) (Y := E.indicator Y) (Z := Z)
    (a := E.indicator a) (b := b) (v := E.indicator v) (w := w)
    (hY.indicator (hm _ hE)) hZ (hind a ha) (hind v hv)
    (by
      filter_upwards [hv0] with ω h
      by_cases hω : ω ∈ E
      · simpa [hω] using h hω
      · simp [hω]) hsum' hone hA
  calc ∫ ω in A, cis (Y ω) * cis (Z ω) ∂J
      = ∫ ω in A, cis (E.indicator Y ω) * cis (Z ω) ∂J :=
        setIntegral_congr_fun (hm _ hA) fun ω hω => by simp [hAE hω]
    _ = ∫ ω in A, charGaussian (E.indicator a ω) (E.indicator v ω) * cis (Z ω) ∂J := h
    _ = ∫ ω in A, charGaussian (a ω) (v ω) * cis (Z ω) ∂J :=
        setIntegral_congr_fun (hm _ hA) fun ω hω => by simp [hAE hω]

/-- The norm of the conditional characteristic function gives back the variance. -/
theorem norm_charGaussian (m v : ℝ) : ‖charGaussian m v‖ = Real.exp (-v / 2) := by
  rw [charGaussian, Complex.norm_exp]
  congr 1
  simp
  ring

/-- The zero test has no variance. -/
theorem greenCov_zero (D : Set ℂ) : greenCov D (0 : PlaneTest) (0 : PlaneTest) = 0 := by
  have hp : testMeasPos (0 : PlaneTest) = 0 := by
    unfold testMeasPos
    have e : (fun z : ℂ => ENNReal.ofReal ((0 : PlaneTest) z)) = 0 := by
      funext z
      exact ENNReal.ofReal_zero
    rw [e, withDensity_zero]
  have hn : testMeasNeg (0 : PlaneTest) = 0 := by
    unfold testMeasNeg
    have e : (fun z : ℂ => ENNReal.ofReal (-(0 : PlaneTest) z)) = 0 := by
      funext z
      show ENNReal.ofReal (-0) = 0
      simp
    rw [e, withDensity_zero]
  unfold greenCov QuantumZipper.zeroGFFTestCov QuantumZipper.dualCov
  rw [hp, hn, add_zero,
    InteractingSLE.Theorem14.GW3Joint.dualNormSq_zero_measure]
  simp

/-- One pair of tests. Where the observed domain `B` has the clopen part `C`, the first
test lies in `C` and the second vanishes near `C`, the characteristic function of the first
test factors off. -/
theorem disk_factor_pair {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hG : G ≤ mΩ) {h M : Ω → PlaneField}
    {B C : Ω → Set ℂ} (hh : AEMeasurable h P) (hM : GreenGiven (mΩ := mΩ) P G h M B)
    (φ χ : PlaneTest) {E : Set Ω} (hE : MeasurableSet[G] E)
    (hC : ∀ x ∈ E, IsOpen (C x)) (hBC : ∀ x ∈ E, IsOpen (B x \ C x))
    (hCB : ∀ x ∈ E, C x ⊆ B x) (hne : ∀ x ∈ E, (C x).Nonempty)
    (hφ : ∀ x ∈ E, tsupport φ ⊆ C x) (hχ : ∀ x ∈ E, Disjoint (tsupport χ) (closure (C x)))
    {A : Set Ω} (hA : MeasurableSet[G] A) (hAE : A ⊆ E) :
    ∫ x in A, cis (h x φ) * cis (h x χ) ∂P
      = ∫ x in A, charGaussian (M x φ) (greenCov (C x) φ φ) * cis (h x χ) ∂P := by
  obtain ⟨-, hMk, hchar⟩ := hM
  have hev (ψ : PlaneTest) : AEMeasurable (fun x => h x ψ) P :=
    (LQGMetric.measurable_distOn_apply ψ).comp_aemeasurable hh
  have hmean (ψ : PlaneTest) : AEStronglyMeasurable[G] (fun x => M x ψ) P := by
    obtain ⟨g, hg, he⟩ := IGBlueprint.Lib.N30_2KnownMean.exists_measurable_of_known_cuts
      (P := P) (G := G) (M := fun x => M x ψ)
      (fun q => hMk _ (measurableSet_lt (LQGMetric.measurable_distOn_apply ψ)
        measurable_const))
    exact ⟨g, hg.stronglyMeasurable, he⟩
  have hvar (ψ : PlaneTest) : AEStronglyMeasurable[G] (fun x => greenCov (B x) ψ ψ) P := by
    have hc : StronglyMeasurable[G] fun x =>
        -2 * Real.log ‖(P[fun x => cis (h x ψ)|G]) x‖ := by
      have h1 : Measurable[G] fun x => ‖(P[fun x => cis (h x ψ)|G]) x‖ :=
        (stronglyMeasurable_condExp.norm).measurable
      exact ((Real.measurable_log.comp h1).const_mul (-2)).stronglyMeasurable
    refine hc.aestronglyMeasurable.congr ?_
    filter_upwards [hchar ψ] with x hx
    rw [hx, norm_charGaussian, Real.log_exp]
    ring
  have hnonneg (ψ : PlaneTest) : ∀ᵐ x ∂P, 0 ≤ greenCov (B x) ψ ψ := by
    filter_upwards [hchar ψ, ae_bdd_norm_condExp_of_ae_bdd_norm (μ := P) (m := G) (R := 1)
      (f := fun x => cis (h x ψ)) (ae_of_all _ fun x => (norm_cis _).le)] with x hx hb
    rw [hx, norm_charGaussian, Real.exp_le_one_iff] at hb
    linarith
  have hsplit : ∀ x ∈ E, ∀ (ψ : PlaneTest), (∀ u, ψ u = φ u + χ u) →
      greenCov (B x) ψ ψ = greenCov (B x) φ φ + greenCov (B x) χ χ ∧
        greenCov (B x) φ φ = greenCov (C x) φ φ := by
    intro x hx ψ hψ
    have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) ⊆ C x := by
      have e : ((0 : PlaneTest) : ℂ → ℝ) = 0 := rfl
      rw [e, tsupport_zero]
      exact empty_subset _
    have h0' : Disjoint (tsupport ((0 : PlaneTest) : ℂ → ℝ)) (closure (C x)) := by
      have e : ((0 : PlaneTest) : ℂ → ℝ) = 0 := rfl
      rw [e, tsupport_zero]
      exact empty_disjoint _
    have s := greenCov_add_of_split (hC x hx) (hBC x hx) (hCB x hx) (hne x hx)
      φ χ ψ (hφ x hx) (hχ x hx) hψ
    have s1 := greenCov_add_of_split (hC x hx) (hBC x hx) (hCB x hx) (hne x hx)
      φ 0 φ (hφ x hx) h0' (fun u => (add_zero _).symm)
    have s2 := greenCov_add_of_split (hC x hx) (hBC x hx) (hCB x hx) (hne x hx)
      0 χ χ h0 (hχ x hx) (fun u => (zero_add _).symm)
    rw [greenCov_zero, add_zero] at s1
    rw [greenCov_zero, zero_add] at s2
    refine ⟨?_, s1⟩
    rw [s, s1, s2]
  have hψ : ∀ u, (φ + χ) u = φ u + χ u := fun u => rfl
  have hfac := setIntegral_split_char_on G hG (J := P) (Y := fun x => h x φ)
    (Z := fun x => h x χ) (a := fun x => M x φ) (b := fun x => M x χ)
    (v := fun x => greenCov (B x) φ φ) (w := fun x => greenCov (B x) χ χ)
    (hev φ) (hev χ) (hmean φ) (hvar φ) hE
    (by
      filter_upwards [hnonneg φ] with x hx _
      exact hx)
    (by
      filter_upwards [hchar (φ + χ)] with x hx hxE
      have e1 : (fun x => cis (h x φ + h x χ)) = fun x => cis (h x (φ + χ)) := by
        funext y
        rw [map_add]
      rw [e1, hx, map_add, (hsplit x hxE (φ + χ) hψ).1])
    (hchar χ) hA hAE
  rw [hfac]
  refine setIntegral_congr_fun (hG _ hA) fun x hx => ?_
  rw [(hsplit x (hAE hx) (φ + χ) hψ).2]

end IGBlueprint.Lib.N34_4
