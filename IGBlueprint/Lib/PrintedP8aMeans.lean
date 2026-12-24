import IGBlueprint.Boundary
import IGBlueprint.SurveyKernels
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N21_2FinKnown
import IGBlueprint.Lib.PrintedP8aCoord
import IGBlueprint.Lib.PrintedP8aVersion
import InteractingSLE.Spec.Sec6.Prop61BMarked
import InteractingSLE.Spec.Sec4.Aux25Term
import InteractingSLE.Spec.Theorem15Inputs

/-!
# The means of the field given two boundary flow lines

For flow lines `X`, `Y` from the real line, the closed traces in the half plane are local sets of the
zero-boundary part of the field, separately and together.  The means are built from these local sets,
and the conditional law given the curves themselves follows from the law given the germs of the field
and the histories of the lines, by conditioning once more.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.PrintedP8a

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Sec7
  InteractingSLE.Sec6
open InteractingSLE.Sec7.Lemma71G

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Conditioning on a smaller σ-algebra which is contained up to null sets -/

theorem condExp_tower_ae {G m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hG : G ≤ mΩ)
    (hGm : G ≤ aeSigma m P) {f : Ω → ℂ} (hf : Integrable f P) :
    P[P[f|m]|G] =ᵐ[P] P[f|G] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hG hf
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hG integrable_condExp hs]
  obtain ⟨s', hs', he⟩ := hGm s hs
  rw [setIntegral_congr_set he, setIntegral_condExp hm hf hs', setIntegral_congr_set he.symm]

omit [IsProbabilityMeasure P] in
theorem measurable_aeSigma_of_version {m : MeasurableSpace Ω} {S : Type*} [MeasurableSpace S]
    {f g : Ω → S} (hf : Measurable[m] f) (he : g =ᵐ[P] f) : Measurable[aeSigma m P] g := by
  intro B hB
  refine ⟨f ⁻¹' B, hf hB, ?_⟩
  filter_upwards [he] with ω hω
  show (g ω ∈ B) = (f ω ∈ B)
  rw [hω]

omit [IsProbabilityMeasure P] in
theorem readSigma_le_aeSigma {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {S : Type} [MeasurableSpace S] {F F' : Ω → S}
    (hF' : Measurable[m] F') (he : F =ᵐ[P] F') : readSigma P F ≤ aeSigma m P := by
  intro s hs
  rw [N21_2FinK.mem_readSigma] at hs
  obtain ⟨-, C, hC, h⟩ := hs
  refine ⟨F' ⁻¹' C, hF' hC, ?_⟩
  filter_upwards [h, he] with ω h1 h2
  show (ω ∈ s) = (F' ω ∈ C)
  rw [← h2]
  exact propext h1

omit [IsProbabilityMeasure P] in
theorem measurable_readSigma_version {S : Type} [MeasurableSpace S] {F F' : Ω → S}
    (hF' : Measurable F') (he : F =ᵐ[P] F') : Measurable[readSigma P F] F' := by
  intro C hC
  refine N21_2FinK.mem_readSigma.2 ⟨hF' hC, C, hC, ?_⟩
  filter_upwards [he] with ω hω
  show F' ω ∈ C ↔ F ω ∈ C
  rw [hω]

/-! ### Two whole lines as one explored set -/

/-- The properties of the continuous version of one line. -/
structure Line (h₀ : Ω → DistOn upperHalfPlaneOpens) (P : Measure Ω) (R : Ω → ℝ≥0 → ℂ) : Prop where
  cont : ∀ ω, Continuous (R ω)
  start : ∃ x : ℝ, ∀ ω, R ω 0 = x
  upper : ∀ ω t, 0 ≤ (R ω t).im
  meas : ∀ t, Measurable fun ω => R ω t
  det : ∀ t : ℝ≥0, ∃ f : DistOn upperHalfPlaneOpens → ℂ, Measurable f ∧
    (fun ω => R ω t) =ᵐ[P] fun ω => f (h₀ ω)
  loc : IsEntranceHistoryLocal R h₀ P
  closed : ∀ ω, IsClosed (range (R ω))

/-- The closed traces of two lines in the half plane. -/
def pairSet (R₁ R₂ : Ω → ℝ≥0 → ℂ) (ω : Ω) : Set ℂ :=
  (range (R₁ ω) ∪ range (R₂ ω)) ∩ QuantumZipper.H

/-- The histories of two whole lines. -/
@[instance_reducible] def pairHist (R₁ R₂ : Ω → ℝ≥0 → ℂ) : MeasurableSpace Ω :=
  stoppedHistSigma (![R₁, R₂]) (fun _ _ => ⊤)

omit mΩ in
theorem explored_pair (R₁ R₂ : Ω → ℝ≥0 → ℂ) :
    explored (![R₁, R₂]) (fun _ _ => ⊤) = pairSet R₁ R₂ := by
  funext ω
  have e : (⋃ i : Fin 2, (![R₁, R₂]) i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ⊤})
      = range (R₁ ω) ∪ range (R₂ ω) := by
    ext z
    simp [Fin.exists_fin_two]
  show _ ∩ _ = _
  rw [e]
  rfl

omit mΩ in
theorem pairSet_union (R₁ R₂ : Ω → ℝ≥0 → ℂ) :
    (fun ω => pairSet R₁ R₁ ω ∪ pairSet R₂ R₂ ω) = pairSet R₁ R₂ := by
  funext ω
  simp only [pairSet, union_self]
  rw [union_inter_distrib_right]

omit mΩ in
theorem isOpen_compl_pairSet {R₁ R₂ : Ω → ℝ≥0 → ℂ} {ω : Ω} (h₁ : IsClosed (range (R₁ ω)))
    (h₂ : IsClosed (range (R₂ ω))) : IsOpen (QuantumZipper.H \ pairSet R₁ R₂ ω) := by
  have e : QuantumZipper.H \ pairSet R₁ R₂ ω
      = QuantumZipper.H ∩ (range (R₁ ω) ∪ range (R₂ ω))ᶜ := by
    ext z
    simp only [pairSet, Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  rw [e]
  exact QuantumZipper.isOpen_H.inter (h₁.union h₂).isOpen_compl

section Pair

variable {h₀ : Ω → DistOn upperHalfPlaneOpens} {R₁ R₂ : Ω → ℝ≥0 → ℂ}

omit [IsProbabilityMeasure P] in
theorem measurable_pairSet (L₁ : Line h₀ P R₁) (L₂ : Line h₀ P R₂) :
    Measurable[mΩ, hittingSigma] (pairSet R₁ R₂) := by
  rw [← explored_pair]
  refine measurable_explored ?_ ?_ fun _ => measurable_const
  · exact Fin.forall_fin_two.2 ⟨L₁.cont, L₂.cont⟩
  · exact Fin.forall_fin_two.2 ⟨L₁.meas, L₂.meas⟩

omit [IsProbabilityMeasure P] in
theorem pairHist_le (L₁ : Line h₀ P R₁) (L₂ : Line h₀ P R₂) : pairHist R₁ R₂ ≤ mΩ :=
  stoppedHistSigma_le (Fin.forall_fin_two.2 ⟨L₁.meas, L₂.meas⟩) fun _ => measurable_const

theorem isHistoryAvoidanceLocal_pairSet (hh₀ : Measurable h₀) (L₁ : Line h₀ P R₁)
    (L₂ : Line h₀ P R₂) :
    IsHistoryAvoidanceLocal (pairHist R₁ R₂) (pairSet R₁ R₂) h₀ P := by
  obtain ⟨x₁, hx₁⟩ := L₁.start
  obtain ⟨x₂, hx₂⟩ := L₂.start
  rw [← explored_pair]
  refine isHistoryAvoidanceLocal_explored (x := ![(x₁ : ℂ), x₂]) (S := fun _ _ _ => ⊤) hh₀
    (Fin.forall_fin_two.2 ⟨L₁.cont, L₂.cont⟩) (Fin.forall_fin_two.2 ⟨hx₁, hx₂⟩)
    (Fin.forall_fin_two.2 ⟨L₁.meas, L₂.meas⟩) (Fin.forall_fin_two.2 ⟨L₁.det, L₂.det⟩)
    (Fin.forall_fin_two.2 ⟨L₁.loc, L₂.loc⟩) (fun _ => measurable_const)
    (fun _ => isGalmarino_const ⊤) fun _ _ => rfl

theorem isLocalSet_pairSet (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (L₁ : Line h₀ P R₁) (L₂ : Line h₀ P R₂) : IsLocalSet (pairSet R₁ R₂) h₀ P := by
  obtain ⟨x₁, hx₁⟩ := L₁.start
  obtain ⟨x₂, hx₂⟩ := L₂.start
  rw [← explored_pair]
  refine isLocalSet_explored (x := ![(x₁ : ℂ), x₂]) (S := fun _ _ _ => ⊤) hh₀
    (Fin.forall_fin_two.2 ⟨L₁.cont, L₂.cont⟩) (Fin.forall_fin_two.2 ⟨hx₁, hx₂⟩)
    (Fin.forall_fin_two.2 ⟨L₁.meas, L₂.meas⟩) (Fin.forall_fin_two.2 ⟨L₁.det, L₂.det⟩)
    (Fin.forall_fin_two.2 ⟨L₁.loc, L₂.loc⟩) (fun _ => measurable_const)
    (fun _ => isGalmarino_const ⊤) (fun _ _ => rfl) (fun _ => measurable_const) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [explored_pair]
  exact isOpen_compl_pairSet (L₁.closed ω) (L₂.closed ω)

omit [IsProbabilityMeasure P] in
theorem unbounded_pairSet (L₁ : Line h₀ P R₁) (L₂ : Line h₀ P R₂) (ω : Ω) :
    ∀ z ∈ lowerUnion (pairSet R₁ R₂ ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (pairSet R₁ R₂ ω)) z) := by
  obtain ⟨x₁, hx₁⟩ := L₁.start
  obtain ⟨x₂, hx₂⟩ := L₂.start
  rw [← explored_pair]
  refine not_isBounded_lowerUnion_explored (Fin.forall_fin_two.2 ⟨L₁.cont ω, L₂.cont ω⟩) ?_
    (Fin.forall_fin_two.2 ⟨L₁.upper ω, L₂.upper ω⟩)
  exact Fin.forall_fin_two.2 ⟨by simp [hx₁ ω], by simp [hx₂ ω]⟩

omit [IsProbabilityMeasure P] in
/-- The traces are, up to a null set, a measurable function of the field. -/
theorem comap_pairSet_le_aeSigma (L₁ : Line h₀ P R₁) (L₂ : Line h₀ P R₂) :
    MeasurableSpace.comap (pairSet R₁ R₂) hittingSigma
      ≤ aeSigma (MeasurableSpace.comap h₀ inferInstance) P := by
  choose f₁ hf₁ he₁ using L₁.det
  choose f₂ hf₂ he₂ using L₂.det
  let F : DistOn upperHalfPlaneOpens → Fin 2 → ℚ≥0 → ℂ := fun u =>
    ![fun q : ℚ≥0 => f₁ q u, fun q : ℚ≥0 => f₂ q u]
  let A : (Fin 2 → ℚ≥0 → ℂ) → Set ℂ := explored (fun i c => rd (c i)) fun _ _ => ⊤
  have hA : Measurable[_, hittingSigma] A :=
    measurable_explored (fun _ _ => continuous_rd _)
      (fun i t => (measurable_rd t).comp (measurable_pi_apply i)) fun _ => measurable_const
  have hF : Measurable F := by
    refine Measurable.of_eval (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact Measurable.of_eval fun q => hf₁ q
    · exact Measurable.of_eval fun q => hf₂ q
  have he : ∀ᵐ ω ∂P, pairSet R₁ R₂ ω = A (F (h₀ ω)) := by
    filter_upwards [ae_all_iff.2 fun q : ℚ≥0 => he₁ q,
      ae_all_iff.2 fun q : ℚ≥0 => he₂ q] with ω h1 h2
    have e1 : rd (F (h₀ ω) 0) = R₁ ω := by
      have : F (h₀ ω) 0 = pathCoord (R₁ ω) := funext fun q => (h1 q).symm
      rw [this, rd_pathCoord (L₁.cont ω)]
    have e2 : rd (F (h₀ ω) 1) = R₂ ω := by
      have : F (h₀ ω) 1 = pathCoord (R₂ ω) := funext fun q => (h2 q).symm
      rw [this, rd_pathCoord (L₂.cont ω)]
    rw [← explored_pair]
    show _ ∩ _ = _ ∩ _
    congr 1
    refine iUnion_congr (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · show R₁ ω '' _ = rd (F (h₀ ω) 0) '' _
      rw [e1]
    · show R₂ ω '' _ = rd (F (h₀ ω) 1) '' _
      rw [e2]
  let : MeasurableSpace (Set ℂ) := hittingSigma
  refine Measurable.comap_le (measurable_aeSigma_of_version
    (f := fun ω => A (F (h₀ ω))) ?_ he)
  exact (hA.comp hF).comp (comap_measurable h₀)

/-- The mean of the zero-boundary part on the two traces, with the law of the field given the germs
and the histories of the lines. -/
theorem exists_mean_law (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (L₁ : Line h₀ P R₁) (L₂ : Line h₀ P R₂) :
    ∃ g : Ω → DistOn upperHalfPlaneOpens, IsLocalSetMean (pairSet R₁ R₂) h₀ P g ∧
      ∀ φ : TestOn upperHalfPlaneOpens,
        P[fun ω => Complex.exp (Complex.I * (h₀ ω φ : ℂ))
            | germSigma (pairSet R₁ R₂) h₀ ⊔ pairHist R₁ R₂] =ᵐ[P]
          fun ω => Complex.exp (Complex.I * (g ω φ : ℂ)) *
            ((Real.exp (-(1 / 2) * QuantumZipper.zeroGFFTestCov
              (QuantumZipper.H \ pairSet R₁ R₂ ω) φ φ) : ℝ) : ℂ) := by
  have hA := measurable_pairSet L₁ L₂
  have hl := isLocalSet_pairSet hh₀ L₁ L₂
  have hℋ := pairHist_le L₁ L₂
  have hmark := isHistoryAvoidanceLocal_pairSet hh₀.measurable L₁ L₂
  have hAc : ∀ᵐ ω ∂P, pairSet R₁ R₂ ω ⊆ QuantumZipper.H ∧
      IsOpen (QuantumZipper.H \ pairSet R₁ R₂ ω) :=
    Eventually.of_forall fun ω =>
      ⟨inter_subset_right, isOpen_compl_pairSet (L₁.closed ω) (L₂.closed ω)⟩
  obtain ⟨g, hg⟩ := LocalSets.IsLocalSet.exists_isLocalSetMean hh₀ hA hl
  refine ⟨g, hg, fun φ => ?_⟩
  have hle := germSigma_le hA hh₀.measurable
  obtain ⟨M, hMm, hM1, hM2⟩ :=
    WholeField.exists_condExp_germSigma_history hh₀ hA hℋ hmark hAc φ
  have hMi : Integrable M P := integrable_condExp.congr hM1.symm
  have hMg : M =ᵐ[P] fun ω => g ω φ := by
    have e1 : P[P[fun ω => h₀ ω φ | germSigma (pairSet R₁ R₂) h₀ ⊔ pairHist R₁ R₂]
          | germSigma (pairSet R₁ R₂) h₀] =ᵐ[P]
        P[fun ω => h₀ ω φ | germSigma (pairSet R₁ R₂) h₀] :=
      condExp_condExp_of_le le_sup_left (sup_le hle hℋ)
    have e2 : P[P[fun ω => h₀ ω φ | germSigma (pairSet R₁ R₂) h₀ ⊔ pairHist R₁ R₂]
          | germSigma (pairSet R₁ R₂) h₀] =ᵐ[P] P[M | germSigma (pairSet R₁ R₂) h₀] :=
      condExp_congr_ae hM1.symm
    rw [condExp_of_stronglyMeasurable hle hMm.stronglyMeasurable hMi] at e2
    exact e2.symm.trans (e1.trans (IsLocalSetMean.ae_eq_condExp_germSigma hh₀ hA hl hg φ).symm)
  filter_upwards [hM2, hMg, hAc] with ω hω hωM ⟨hAH, hωo⟩
  rw [← hω, hωM, relClosureH_eq hAH hωo]

/-- **The mean given a variable which reads the lines.** The variable `F` is equal almost surely to one
which is a function of the histories, and the mean and the covariance are functions of `F`. -/
theorem green_given {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h₀ : Ω → DistOn upperHalfPlaneOpens} {R₁ R₂ : Ω → ℝ≥0 → ℂ}
    (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (L₁ : Line h₀ P R₁) (L₂ : Line h₀ P R₂)
    (h : Ω → DistOn upperHalfPlaneOpens) (s : DistOn upperHalfPlaneOpens)
    (hsplit : ∀ ω, h ω = h₀ ω + s) (hs : IsHarmonicDistOn s QuantumZipper.H)
    (hG : G ≤ mΩ) (hGm : G ≤ aeSigma (pairHist R₁ R₂) P)
    (A' : Ω → Set ℂ) (hA' : ∀ᵐ ω ∂P, A' ω = QuantumZipper.H \ pairSet R₁ R₂ ω)
    (hcov : ∀ φ : TestOn upperHalfPlaneOpens, ∃ c : Ω → ℝ, Measurable[G] c ∧
      ∀ᵐ ω ∂P, QuantumZipper.zeroGFFTestCov (A' ω) φ φ = c ω)
    (hmean : ∀ g : Ω → DistOn upperHalfPlaneOpens, IsLocalSetMean (pairSet R₁ R₂) h₀ P g →
      ∀ φ : TestOn upperHalfPlaneOpens, ∃ f : Ω → ℝ, Measurable[G] f ∧ ∀ᵐ ω ∂P, g ω φ = f ω) :
    ∃ g : Ω → DistOn upperHalfPlaneOpens, IsLocalSetMean (pairSet R₁ R₂) h₀ P g ∧
      (∀ᵐ ω ∂P, HarmonicDist (U := upperHalfPlaneOpens) (g ω + s) (A' ω)) ∧
      GreenGiven (U := upperHalfPlaneOpens) P G h (fun ω => g ω + s) A' := by
  obtain ⟨g, hg, hlaw⟩ := exists_mean_law hh₀ L₁ L₂
  have hA := measurable_pairSet L₁ L₂
  have hle := germSigma_le hA hh₀.measurable
  have hℋ := pairHist_le L₁ L₂
  have hgm : Measurable g := hg.1.mono hle le_rfl
  have hadd : ∀ ω (φ : TestOn upperHalfPlaneOpens), (g ω + s) φ = g ω φ + s φ := fun _ _ => rfl
  have hsadd : ∀ ω (φ : TestOn upperHalfPlaneOpens), h ω φ = h₀ ω φ + s φ := fun ω φ => by
    rw [hsplit ω]
    rfl
  have hev : ∀ φ : TestOn upperHalfPlaneOpens, Measurable fun u : DistOn upperHalfPlaneOpens => u φ :=
    fun φ => (measurable_pi_apply φ).comp (comap_measurable _)
  have hMm : Measurable fun ω => g ω + s := by
    refine measurable_comap_iff.2 (Measurable.of_eval fun φ => ?_)
    exact ((hev φ).comp hgm).add_const (s φ)
  have hMG : Measurable[aeSigma G P] fun ω => g ω + s := by
    refine measurable_comap_iff.2 (@Measurable.of_eval _ _ _ (aeSigma G P) _ _ fun φ => ?_)
    obtain ⟨f, hf, he⟩ := hmean g hg φ
    refine measurable_aeSigma_of_version (f := fun ω => f ω + s φ) (hf.add_const _) ?_
    filter_upwards [he] with ω hω
    show (g ω + s) φ = f ω + s φ
    rw [hadd, hω]
  refine ⟨g, hg, ?_, hMm.aemeasurable, fun B hB => ?_, fun φ => ?_⟩
  · filter_upwards [hg.2.1, hA'] with ω hω hω'
    have ho : IsOpen (QuantumZipper.H \ pairSet R₁ R₂ ω) :=
      isOpen_compl_pairSet (L₁.closed ω) (L₂.closed ω)
    obtain ⟨v, hv, hv'⟩ := hs
    have hs' : IsHarmonicDistOn s (QuantumZipper.H \ pairSet R₁ R₂ ω) :=
      ⟨v, fun z hz => hv z hz.1, fun φ hφ => hv' φ (hφ.trans sdiff_subset)⟩
    rw [hω']
    exact Coupling.IsHarmonicDistOn.add' ho hω hs'
  · obtain ⟨B', hB', he⟩ := hMG hB
    exact ⟨B', hB', he.mem_iff⟩
  · obtain ⟨c, hcm, hc⟩ := hcov φ
    obtain ⟨f, hf, he⟩ := hmean g hg φ
    set m := germSigma (pairSet R₁ R₂) h₀ ⊔ pairHist R₁ R₂ with hm_def
    let : MeasurableSpace Ω := mΩ
    have hm : m ≤ mΩ := sup_le hle hℋ
    have hGm' : G ≤ aeSigma m P := fun t ht => by
      obtain ⟨t', ht', het⟩ := hGm t ht
      exact ⟨t', (le_sup_right : pairHist R₁ R₂ ≤ m) t' ht', het⟩
    set Z : Ω → ℂ := fun ω => Complex.exp (Complex.I * (s φ : ℂ)) *
      (Complex.exp (Complex.I * (f ω : ℂ)) * ((Real.exp (-(1 / 2) * c ω) : ℝ) : ℂ)) with hZ_def
    have hZm : StronglyMeasurable[G] Z := by
      have h1 : Measurable[G] fun ω => Complex.exp (Complex.I * (f ω : ℂ)) :=
        Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp hf))
      have h2 : Measurable[G] fun ω => ((Real.exp (-(1 / 2) * c ω) : ℝ) : ℂ) :=
        Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hcm))
      exact ((h1.mul h2).const_mul _).stronglyMeasurable
    have hcis : (fun ω => cis (h ω φ)) =
        Complex.exp (Complex.I * (s φ : ℂ)) • fun ω => Complex.exp (Complex.I * (h₀ ω φ : ℂ)) := by
      funext ω
      rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_add, cis, hsadd]
      congr 1
      push_cast
      ring
    have hint : Integrable (fun ω => cis (h ω φ)) P := by
      have hm' : Measurable fun ω => cis (h ω φ) := by
        have h1 : Measurable fun ω => h ω φ := by
          have : (fun ω => h ω φ) = fun ω => h₀ ω φ + s φ := funext fun ω => hsadd ω φ
          rw [this]
          exact ((hev φ).comp hh₀.measurable).add_const _
        exact Complex.measurable_exp.comp
          ((Complex.measurable_ofReal.comp h1).mul_const _)
      refine Integrable.of_bound hm'.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
      rw [cis, Complex.norm_exp_ofReal_mul_I]
    have hZae : P[fun ω => cis (h ω φ) | m] =ᵐ[P] Z := by
      rw [hcis]
      refine (condExp_smul (Complex.exp (Complex.I * (s φ : ℂ)))
        (fun ω => Complex.exp (Complex.I * (h₀ ω φ : ℂ))) m).trans ?_
      filter_upwards [hlaw φ, he, hc, hA'] with ω h1 h2 h3 h4
      rw [Pi.smul_apply, smul_eq_mul, hm_def, h1, h2, ← h4, h3]
    have hZi : Integrable Z P := integrable_condExp.congr hZae
    have h5 : P[fun ω => cis (h ω φ) | G] =ᵐ[P] Z := by
      refine (condExp_tower_ae hm hG hGm' hint).symm.trans ((condExp_congr_ae hZae).trans ?_)
      rw [condExp_of_stronglyMeasurable hG hZm hZi]
    filter_upwards [h5, he, hc] with ω h1 h2 h3
    rw [h1]
    have hv : greenCov (A' ω) φ φ = c ω := h3
    rw [hv, hadd, h2, hZ_def]
    simp only [charGaussian]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

end Pair

end IGBlueprint.Lib.PrintedP8a
