import IGBlueprint.Boundary
import LQGMetric.Field.StandardBorelRange
import IGBlueprint.SurveyKernels
import InteractingSLE.GFF.LocalSets.Prop38
import InteractingSLE.GFF.LocalSets.SubdomainLaw
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.PrintedP8aHarmEnds
import IGBlueprint.Lib.PrintedP8aReadDim
import IGBlueprint.Lib.PrintedP8aLocal
import InteractingSLE.Spec.Supplement.SB2FinCompP38
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.P4R1DThin
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N30_2EnergyLocalRep
import IGBlueprint.Lib.PrintedP8aCrossing
import IGBlueprint.Lib.ChartChoice
import InteractingSLE.GFF.LocalSets.Prop38Geom
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Spec.Supplement.SB3Top
import InteractingSLE.GFF.LocalSets.Unions
import InteractingSLE.Spec.Sec6.Prop61BGlobal

/-!
# The union mean of two boundary flow lines is a function of the two lines: the statements, second version

The dimension of a line (`line_dim`) replaces the area of its neighbourhoods, and `readable_of_dim` removes the
restriction to tests which miss the lines.  The case of tests which miss the lines is cut into: the mean given one line
(`line_off_readable`); the boundary values of the difference of the two means (`union_boundaryZero`); a uniqueness
statement for harmonic functions (`harmonic_zero_of_ends`); the finiteness of the exceptional ends
(`ends_between_lines`, from the theorems on two flow lines); a measurable record which determines the union mean off
the lines (`union_record`); and a general fact on conditional laws (`comp_of_section_value`).

Lines are ordered, or cross with an angle gap below `π`.  Lines in the wrong order with an angle gap of `π` or more are
not covered.  So of `boundary_two_law`, which has no condition on the angles, only the narrow form follows from these
statements.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.LocalSets
open scoped NNReal ENNReal Real Classical

open SupercriticalConformalCovariance (IsConformalBijection)
open Metric

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- A boundary flow line has Hausdorff dimension at most `1 + k / 8` in the upper half plane. -/
theorem line_dim (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X : Ω → Curve) (hX : BoundaryLine k b x θ P h X) :
    ∀ᵐ ω ∂P, dimH ((X ω).finiteTrace ∩ QuantumZipper.H) ≤ ENNReal.ofReal (1 + k / 8) := by
  obtain ⟨-, η, ζ, hF, hXe⟩ := hX
  have htr := IGBlueprint.Lib.N5_2.ae_transient hk.1 (IGBlueprint.Lib.N5_2.word_ordered b k x θ) hF
  have hdim := IGBlueprint.Lib.P4R1D.ae_line_dim hk.1 (show k < 8 by linarith [hk.2]) hF
  have hgen : ∀ᵐ ω ∂P, ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} := by
    obtain ⟨h', 𝓕, W, VL, VR, B, -, -, hgen⟩ := hF
    filter_upwards [hgen] with ω hgen
    have hsub : Continuous fun w : ℂ => w + (x : ℂ) := continuous_id.add continuous_const
    refine (hsub.comp_continuousOn hgen.2.1).congr fun t _ => ?_
    exact (sub_add_cancel (η ω t) (x : ℂ)).symm
  filter_upwards [htr, hgen, hdim, hXe] with ω htr hc hdim hXe
  have hr : IGBlueprint.Lib.N5_2.Regular (η ω) (ζ ω) := ⟨hc, htr⟩
  rw [hXe, IGBlueprint.Lib.N5_2.finiteTrace_completed hr]
  exact (dimH_mono (inter_subset_inter_left _ subset_closure)).trans (hdim (ζ ω) le_rfl)

/-- If almost surely `(Z, C)` lies in a measurable set on whose section over `Z` the function `F` takes one value, then
`F (Z, C)` is a measurable function of `Z`. -/
theorem comp_of_section_value {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → α) (C : Ω → β)
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P) (S : Set (α × β)) (hS : MeasurableSet S)
    (F : α × β → ℝ) (hF : Measurable F) (hmem : ∀ᵐ ω ∂P, (Z ω, C ω) ∈ S)
    (huniq : ∀ᵐ ω ∂P, ∀ c c', (Z ω, c) ∈ S → (Z ω, c') ∈ S → F (Z ω, c) = F (Z ω, c')) :
    ∃ Φ : α → ℝ, Measurable Φ ∧ ∀ᵐ ω ∂P, F (Z ω, C ω) = Φ (Z ω) := by
  haveI : Nonempty β := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact ⟨C ω⟩
  set κ := condDistrib C Z P with hκ
  have hcp : (P.map Z) ⊗ₘ κ = P.map fun ω => (Z ω, C ω) := compProd_map_condDistrib hC
  have h1 : ∀ᵐ q ∂((P.map Z) ⊗ₘ κ), q ∈ S := by
    rw [hcp]
    exact (ae_map_iff (hZ.prodMk hC) hS).2 hmem
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ c ∂κ (Z ω), (Z ω, c) ∈ S := ae_of_ae_map hZ (Measure.ae_ae_of_ae_compProd h1)
  set G : α → ℝ := fun z => ∫ c, Real.arctan (F (z, c)) ∂κ z with hG
  have hGm : StronglyMeasurable G :=
    StronglyMeasurable.integral_kernel_prod_right' (f := fun q : α × β => Real.arctan (F q))
      (Real.continuous_arctan.measurable.comp hF).stronglyMeasurable
  refine ⟨fun z => Real.sin (G z) / Real.cos (G z), ?_, ?_⟩
  · exact (Real.measurable_sin.comp hGm.measurable).div (Real.measurable_cos.comp hGm.measurable)
  filter_upwards [h2, hmem, huniq] with ω h3 h4 h5
  have h6 : G (Z ω) = Real.arctan (F (Z ω, C ω)) := by
    have h7 : ∀ᵐ c ∂κ (Z ω), Real.arctan (F (Z ω, c)) = Real.arctan (F (Z ω, C ω)) := by
      filter_upwards [h3] with c hc
      rw [h5 c (C ω) hc h4]
    rw [hG]
    dsimp only
    rw [integral_congr_ae h7, integral_const, probReal_univ, one_smul]
  show F (Z ω, C ω) = Real.sin (G (Z ω)) / Real.cos (G (Z ω))
  rw [h6, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

/-- A local set of dimension below `7 / 4` carries no mass of its mean: if the pairings of the mean with the tests
which miss the set are functions of `Z`, and so is the set, then all pairings are. -/
theorem readable_of_dim (P : Measure Ω) [IsProbabilityMeasure P]
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (A : Ω → Set ℂ) (hA : Measurable[mΩ, hittingSigma] A)
    (g : Ω → HField) (hg : IsLocalSetMean A h₀ P g)
    {α : Type} [MeasurableSpace α] (Z : Ω → α) (hZ : AEMeasurable Z P)
    (AZ : α → Set ℂ) (hAZ : Measurable[_, hittingSigma] AZ) (hAAZ : ∀ᵐ ω ∂P, A ω = AZ (Z ω))
    (d : ℝ) (hd : d < 7 / 4)
    (hdim : ∀ᵐ ω ∂P, dimH (closure (A ω) ∩ QuantumZipper.H) ≤ ENNReal.ofReal d)
    (hoff : ∀ ψ : HTest, ∃ Ψ : α → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (A ω) → g ω ψ = Ψ (Z ω))
    (ψ : HTest) :
    ∃ Ψ : α → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, g ω ψ = Ψ (Z ω) := by
  obtain ⟨J, hJ, L, χ, hLc, hLH, hχ, hsep⟩ := exists_countable_tests
  choose Φ hΦm hΦ using fun j => hoff (χ j)
  obtain ⟨ζ, hζ⟩ := IGBlueprint.Lib.N4_7Reg.exists_cutoffs hWin
  have hG : germSigma A h₀ ≤ mΩ := germSigma_le hA hh₀.measurable
  have hgm : AEMeasurable g P := (hg.1.mono hG le_rfl).aemeasurable
  have hce : ∀ φ : HTest, (fun ω => g ω φ) =ᵐ[P] condExp (germSigma A h₀) P (fun ω => h₀ ω φ) := fun φ =>
    condExp_apply_of_condZero hG hh₀ hg.1 (fun ω => QuantumZipper.H \ A ω) (fun _ => sdiff_subset) hg.2.2 φ
  have hgff : GFF P h₀ (fun _ => 0) := by
    refine ⟨inferInstance, hh₀.measurable, ?_⟩
    simpa using hh₀.process
  have hreg : ∀ᵐ ω ∂P, ∀ n, InteractingSLE.Sobolev.negSobolevSq (1 / 8) (g ω) (ζ n) < ⊤ :=
    ae_all_iff.2 fun n => IGBlueprint.Lib.N30_2AmbientMean.condMean_regular hgff IGBlueprint.Lib.N7_1F.hWin_adm
      (InnerProductSpace.harmonicOnNhd_const (0 : ℝ)) hG hce (by norm_num) (by norm_num) (ζ n)
  set S : Set (α × HField) :=
    {q | ∀ n, InteractingSLE.Sobolev.negSobolevSq (1 / 8) q.2 (ζ n) < ⊤} ∩
      {q | ∀ j, Disjoint (L j) (relClosureH (AZ q.1)) → q.2 (χ j) = Φ j q.1} with hSdef
  have hS : MeasurableSet S := by
    refine MeasurableSet.inter ?_ ?_
    · have e : {q : α × HField | ∀ n, InteractingSLE.Sobolev.negSobolevSq (1 / 8) q.2 (ζ n) < ⊤}
          = ⋂ n, {q : α × HField | InteractingSLE.Sobolev.negSobolevSq (1 / 8) q.2 (ζ n) < ⊤} := by
        ext q
        simp
      rw [e]
      exact MeasurableSet.iInter fun n => measurableSet_lt
        ((InteractingSLE.Sobolev.measurable_negSobolevSq (1 / 8) (ζ n)).comp measurable_snd) measurable_const
    · have e : {q : α × HField | ∀ j, Disjoint (L j) (relClosureH (AZ q.1)) → q.2 (χ j) = Φ j q.1}
          = ⋂ j, ((Prod.fst ⁻¹' (AZ ⁻¹' {T | Disjoint (L j) (relClosureH T)}))ᶜ ∪
              {q : α × HField | q.2 (χ j) = Φ j q.1}) := by
        ext q
        simp only [mem_iInter, mem_union, mem_compl_iff, mem_preimage]
        exact forall_congr' fun j => imp_iff_not_or
      rw [e]
      refine MeasurableSet.iInter fun j => MeasurableSet.union ?_ ?_
      · exact (measurable_fst (hAZ (measurableSet_disjoint_relClosureH (hLc j) (hLH j)))).compl
      · exact measurableSet_eq_fun ((LQGMetric.measurable_distOn_apply (χ j)).comp measurable_snd)
          ((hΦm j).comp measurable_fst)
  have hmem : ∀ᵐ ω ∂P, (Z ω, g ω) ∈ S := by
    filter_upwards [hreg, ae_all_iff.2 hΦ, hAAZ] with ω h1 h2 h3
    refine ⟨h1, fun j hj => h2 j (disjoint_left.2 fun z hz hzA => ?_)⟩
    have hzH : z ∈ QuantumZipper.H := hLH j (hχ j hz)
    rw [← h3] at hj
    exact hj.le_bot ⟨hχ j hz, hzH, subset_closure ⟨hzA, hzH⟩⟩
  set f : α × HField → ℝ := fun q => q.2 ψ with hf
  have hfm : Measurable f := (LQGMetric.measurable_distOn_apply ψ).comp measurable_snd
  have huniq : ∀ᵐ ω ∂P, ∀ c c' : HField, (Z ω, c) ∈ S → (Z ω, c') ∈ S → f (Z ω, c) = f (Z ω, c') := by
    filter_upwards [hdim, hAAZ] with ω hd' h3 c c' hc hc'
    have key : c = c' := by
      set E : Set ℂ := relClosureH (AZ (Z ω)) with hE
      have hEo : IsOpen (QuantumZipper.H \ E) := isOpen_H_diff_relClosureH _
      have hEc : closure E ∩ points hWin ⊆ E := by
        rintro z ⟨hz, hzH⟩
        refine ⟨hzH, ?_⟩
        exact closure_minimal (inter_subset_right : E ⊆ closure (AZ (Z ω) ∩ QuantumZipper.H)) isClosed_closure hz
      have hEd : dimH E < ENNReal.ofReal (2 - 2 * (1 / 8)) := by
        have h1 : E ⊆ closure (A ω) ∩ QuantumZipper.H := by
          rintro z ⟨hzH, hz⟩
          rw [h3]
          exact ⟨closure_mono inter_subset_left hz, hzH⟩
        refine ((dimH_mono h1).trans hd').trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_)
        linarith
      refine IGBlueprint.Lib.N4_7.eq_of_dimH_lt (s := 1 / 8) (by norm_num) (by norm_num) hEc hEd
        (IGBlueprint.Lib.N4_7Reg.negSob_of_cutoffs (by norm_num) hζ hc.1)
        (IGBlueprint.Lib.N4_7Reg.negSob_of_cutoffs (by norm_num) hζ hc'.1) fun φ hφ => ?_
      exact hsep E hEo c c' (fun j hj => (hc.2 j hj).trans (hc'.2 j hj).symm) φ hφ
    rw [key]
  exact comp_of_section_value P Z g hZ hgm S hS f hfm hmem huniq

/-- `w` has boundary value zero on the component `V` at the trace `A` and at the real line: on every closed disc where
the trace `B`, as far as it lies in the closure of `V`, is inside `A`, `w` tends to zero uniformly on `V` near `A` and
the real line. -/
def BoundaryZero (A B V : Set ℂ) (w : ℂ → ℝ) : Prop :=
  ∀ (c : ℂ) (ρ : ℝ), 0 < ρ → B ∩ closure V ∩ closedBall c ρ ⊆ A → ∀ ε > 0, ∃ δ > 0,
    ∀ z ∈ V, z ∈ closedBall c (ρ / 2) → infDist z (A ∪ {p : ℂ | p.im = 0}) < δ → |w z| < ε

/-- Every component of the complement of the two traces which is not a component of the complement of one of them is a
conformal image of the disc with finitely many exceptional boundary points: at every other point the map has a limit,
near which one of the traces, as far as it lies in the closure of the component, is inside the other one.  (With the
whole traces the statement looks false for lines which cross and then bounce off each other.) -/
def EndsBetween (A B : Set ℂ) : Prop :=
  ∀ z₀ ∈ QuantumZipper.H \ (A ∪ B),
    connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀ ≠ connectedComponentIn (QuantumZipper.H \ A) z₀ →
    connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀ ≠ connectedComponentIn (QuantumZipper.H \ B) z₀ →
    ∃ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) ∧
      ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
        ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
          ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧
              ∃ r > 0, A ∩ closure (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) ∩ ball p r ⊆ B) ∨
            (p ∈ A ∪ {z : ℂ | z.im = 0} ∧
              ∃ r > 0, B ∩ closure (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) ∩ ball p r ⊆ A))

/-- One boundary flow line: for a test which misses the line, the mean of the zero-boundary part given the line is a
measurable function of the line. -/
theorem line_off_readable (P : Measure Ω) [IsProbabilityMeasure P]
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
  sorry

/-- On every component off the two lines, the union mean minus the mean given the first line has boundary value zero
on the first line and on the real line, away from the second line.  No assumption on the angles. -/
theorem union_boundaryZero (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (g gX : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g)
    (hgX : IsLocalSetMean AX h₀ P gX) :
    ∀ᵐ ω ∂P, ∀ v vX : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd v (QuantumZipper.H \ (AX ω ∪ AY ω)) →
      (∀ φ' : HTest, tsupport φ' ⊆ QuantumZipper.H \ (AX ω ∪ AY ω) → g ω φ' = ∫ z, v z * φ' z) →
      InnerProductSpace.HarmonicOnNhd vX (QuantumZipper.H \ AX ω) →
      (∀ φ' : HTest, tsupport φ' ⊆ QuantumZipper.H \ AX ω → gX ω φ' = ∫ z, vX z * φ' z) →
      ∀ z₀ ∈ QuantumZipper.H \ (AX ω ∪ AY ω), BoundaryZero (AX ω) (AY ω)
        (connectedComponentIn (QuantumZipper.H \ (AX ω ∪ AY ω)) z₀) (fun z => v z - vX z) := by
  have lx := line_local P k x θ hk b hb h hh X hX F hF h₀ hh₀ hsplit AX hAX hAXX
  have ly := line_local P k y φ hk b hb h hh Y hY F hF h₀ hh₀ hsplit AY hAY hAYY
  have hci : LQGMetric.CondIndepEv (MeasurableSpace.comap h₀ inferInstance)
      (MeasurableSpace.comap AY hittingSigma) (MeasurableSpace.comap AX hittingSigma) P :=
    InteractingSLE.Sec6.condIndepEv_of_le_aeSigma hh₀.measurable.comap_le hAX.comap_le
      (fun a ha => ly.2.1 a ha)
  have hunb : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (AX ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (AX ω)) z) := by
    filter_upwards [lx.2.2.1] with ω hpc z hz hbd
    have h1 : {w : ℂ | w.im ≤ 0} ⊆ connectedComponentIn (lowerUnion (AX ω)) z :=
      (show {w : ℂ | w.im ≤ 0} ⊆ lowerUnion (AX ω) from subset_union_right).trans
        (hpc.subset_connectedComponentIn hz Subset.rfl)
    obtain ⟨C, hC⟩ := (hbd.subset h1).exists_norm_le
    have h2 := hC ((|C| + 1 : ℝ) : ℂ) (by show (((|C| + 1 : ℝ)) : ℂ).im ≤ 0; rw [Complex.ofReal_im])
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith [le_abs_self C]
  have hg' : IsLocalSetMean (fun ω => AY ω ∪ AX ω) h₀ P g := by
    have e : (fun ω => AY ω ∪ AX ω) = fun ω => AX ω ∪ AY ω := funext fun ω => union_comm _ _
    rw [e]
    exact hg
  filter_upwards [InteractingSLE.Theorem14.SB.FinRel.ae_tendsto_sub_of_union_comp hh₀ hAY hAX hci ly.1 lx.1
    hunb hg' hgX, lx.1.2.1, ly.1.2.1, lx.2.2.2] with ω ⟨u, huh, hur, hul⟩ oX oY hcX v vX hv hvr hvX hvXr z₀ hz₀
  set D : Set ℂ := QuantumZipper.H \ (AX ω ∪ AY ω) with hD
  have e : QuantumZipper.H \ (AY ω ∪ AX ω) = D := by rw [union_comm]
  have hDo : IsOpen D := by
    have e' : D = (QuantumZipper.H \ AX ω) ∩ (QuantumZipper.H \ AY ω) := by
      ext z; simp only [hD, Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto
    rw [e']; exact oX.inter oY
  have hsub : D ⊆ QuantumZipper.H \ AX ω := fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
  have hval : ∀ z ∈ D, v z - vX z = u z := by
    intro z hz
    have huD : Harmonic D u := by rw [e] at huh; exact huh
    have hvXD : Harmonic D vX := fun w hw => hvX w (hsub hw)
    have hrep : Represents (g ω) D (vX + u) := by
      intro ψ hψ
      let ψ' : Test (⟨D, hDo⟩ : Window) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
      have i1 : Integrable fun w => vX w * ψ w :=
        IGBlueprint.Lib.N30_2EnergyLocalRep.integrable_mul_test (U := ⟨D, hDo⟩)
          (fun w hw => (hvXD w hw).1.continuousAt.continuousWithinAt) ψ'
      have i2 : Integrable fun w => u w * ψ w :=
        IGBlueprint.Lib.N30_2EnergyLocalRep.integrable_mul_test (U := ⟨D, hDo⟩)
          (fun w hw => (huD w hw).1.continuousAt.continuousWithinAt) ψ'
      have h1 := hur ψ (by rw [e]; exact hψ)
      have h2 := hvXr ψ (hψ.trans hsub)
      have h3 : g ω ψ = (∫ w, vX w * ψ w) + ∫ w, u w * ψ w := by
        rw [← h2, ← h1]
        ring
      rw [h3, ← integral_add i1 i2]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show _ = (vX w + u w) * ψ w
      ring
    have hDH : D ⊆ QuantumZipper.H := fun w hw => hw.1
    have a1 := IGBlueprint.Lib.N26_2.hvalue_eq (U := hWin) (T := g ω) hDo hDH (g := v) hv (fun ψ hψ => hvr ψ hψ) hz
    have a2 := IGBlueprint.Lib.N26_2.hvalue_eq (U := hWin) hDo hDH (hvXD.add huD) hrep hz
    rw [a1, Pi.add_apply] at a2
    linarith
  intro c ρ hρ hsubB ε hε
  set V := connectedComponentIn D z₀ with hV
  by_contra hcon
  push Not at hcon
  choose zs hzV hzc hzd hzε using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨p, hp, σ, hσ, hlim⟩ := (isCompact_closedBall c (ρ / 2)).tendsto_subseq hzc
  set S : Set ℂ := AX ω ∪ {p : ℂ | p.im = 0} with hS
  have hne : S.Nonempty := ⟨0, Or.inr (show (0 : ℂ).im = 0 from rfl)⟩
  have hpA : p ∈ S := by
    have hcl : IsClosed S := by
      refine isClosed_of_closure_subset ?_
      rw [hS, closure_union]
      refine union_subset hcX ?_
      exact (isClosed_eq Complex.continuous_im continuous_const).closure_subset.trans subset_union_right
    rw [hcl.mem_iff_infDist_zero hne]
    have h1 : Tendsto (fun n => infDist (zs (σ n)) S) atTop (𝓝 (infDist p S)) :=
      ((continuous_infDist_pt S).tendsto p).comp hlim
    have h2 : Tendsto (fun n => infDist (zs (σ n)) S) atTop (𝓝 0) :=
      squeeze_zero (fun n => infDist_nonneg) (fun n => (hzd (σ n)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hσ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hlimu := hul p hpA (ρ / 2) hρ2
  have hmem : ∀ᶠ n in atTop,
      zs (σ n) ∈ InteractingSLE.Theorem14.SB.FinRel.freeNear (AY ω) (AX ω) p (ρ / 2) := by
    filter_upwards [hlim.eventually (ball_mem_nhds p hρ2)] with n hn
    have hwD : zs (σ n) ∈ D := connectedComponentIn_subset _ _ (hzV (σ n))
    have hwN : zs (σ n) ∈ (QuantumZipper.H \ AX ω) ∩ ball p (ρ / 2) := ⟨hsub hwD, hn⟩
    refine ⟨hwN, ?_⟩
    have hCV : connectedComponentIn ((QuantumZipper.H \ AX ω) ∩ ball p (ρ / 2)) (zs (σ n)) ⊆ V := by
      have hVo : IsOpen V := hDo.connectedComponentIn
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
        ⟨_, mem_connectedComponentIn hwN, hzV (σ n)⟩ ?_
      rintro y ⟨hyV, hyC⟩
      have hyN := connectedComponentIn_subset _ _ hyC
      have hyD : y ∈ D := by
        refine ⟨hyN.1.1, fun hy => hy.elim hyN.1.2 fun hyY => hyN.1.2 (hsubB ⟨⟨hyY, hyV⟩, ?_⟩)⟩
        rw [mem_closedBall]
        have h0 := dist_triangle y p c
        have h1 : dist y p < ρ / 2 := hyN.2
        have h2 : dist p c ≤ ρ / 2 := hp
        linarith
      obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDo y hyD
      obtain ⟨t, htV, htr⟩ := Metric.mem_closure_iff.1 hyV r hr
      have h3 := (convex_ball y r).isPreconnected.subset_connectedComponentIn
        (show t ∈ ball y r by rwa [mem_ball, dist_comm]) hrD
      show y ∈ connectedComponentIn D z₀
      rw [connectedComponentIn_eq htV]
      exact h3 (mem_ball_self hr)
    exact Set.disjoint_left.2 fun y hyC hyY => (connectedComponentIn_subset D z₀ (hCV hyC)).2 (Or.inr hyY)
  have h6 := hlimu.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hmem⟩)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 h6 ε hε).exists
  have hn' : |u (zs (σ n))| < ε := by simpa [Real.dist_eq] using hn
  have h8 : ε ≤ |v (zs (σ n)) - vX (zs (σ n))| := hzε (σ n)
  rw [hval _ (connectedComponentIn_subset _ _ (hzV (σ n)))] at h8
  linarith

/-- A harmonic function of logarithmic growth on a component between two traces, with finitely many exceptional ends
and boundary value zero on both traces, vanishes. -/
theorem harmonic_zero_of_ends (A B V : Set ℂ) (hVo : IsOpen V) (hV : V ⊆ QuantumZipper.H \ (A ∪ B))
    (f : ℂ → ℂ) (hf : IsConformalBijection f (ball 0 1) V) (E : Set ℂ) (hE : E.Finite)
    (hends : ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, A ∩ closure V ∩ ball p r ⊆ B) ∨
          (p ∈ A ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, B ∩ closure V ∩ ball p r ⊆ A)))
    (w : ℂ → ℝ) (hw : InnerProductSpace.HarmonicOnNhd w V) (K : ℝ)
    (hgrowth : ∀ z ∈ V, |w z| ≤ K * (1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z Vᶜ)⁻¹)))
    (hA : BoundaryZero A B V w) (hB : BoundaryZero B A V w) : EqOn w 0 V := by
  refine harmonic_zero_of_disc_limits V (fun z hz => (hV hz).1) f hf E hE w hw hVo K hgrowth fun q hq hqE => ?_
  obtain ⟨p, hp, h⟩ := hends q hq hqE
  have key : ∀ C D : Set ℂ, BoundaryZero C D V w → p ∈ C ∪ {z : ℂ | z.im = 0} →
      (∃ r > 0, D ∩ closure V ∩ ball p r ⊆ C) → Tendsto (fun z => w (f z)) (𝓝[ball (0 : ℂ) 1] q) (𝓝 0) := by
    rintro C D hC hpC ⟨r, hr, hsub⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hz⟩ := hC p (r / 2) (half_pos hr)
      (fun x hx => hsub ⟨hx.1, closedBall_subset_ball (half_lt_self hr) hx.2⟩) ε hε
    filter_upwards [hp (ball_mem_nhds p (lt_min hδ (show (0 : ℝ) < r / 4 by positivity))),
      self_mem_nhdsWithin] with z hzp hz1
    have h1 : dist (f z) p < min δ (r / 4) := hzp
    have h2 := hz (f z) (hf.2.mapsTo hz1)
      (mem_closedBall.2 ((h1.trans_le (min_le_right _ _)).le.trans (by linarith)))
      ((infDist_le_dist_of_mem hpC).trans_lt (h1.trans_le (min_le_left _ _)))
    rwa [Real.dist_eq, sub_zero]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key B A hB h1 h2
  · exact key A B hA h1 h2

/-- A path which starts on the real line, together with the lower half plane, is connected. -/
theorem preconnected_lowerUnion_path (γ : ℝ≥0 → ℂ) (z : ℝ≥0∞) (hc : ContinuousOn γ {t | (t : ℝ≥0∞) ≤ z})
    (h0 : (γ 0).im = 0) :
    IsPreconnected (lowerUnion (γ '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ z} ∩ QuantumZipper.H)) := by
  have hL : IsPreconnected {w : ℂ | w.im ≤ 0} := (convex_halfSpace_im_le 0).isPreconnected
  refine isPreconnected_of_forall 0 fun y hy => ?_
  by_cases hy0 : y.im ≤ 0
  · exact ⟨{w | w.im ≤ 0}, subset_union_right, by simp, hy0, hL⟩
  have hy' : y ∈ γ '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ z} ∩ QuantumZipper.H :=
    (show y ∈ (γ '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ z} ∩ QuantumZipper.H) ∪ {w : ℂ | w.im ≤ 0} from hy).resolve_right hy0
  obtain ⟨t, ht, rfl⟩ := hy'.1
  have hI : Icc 0 t ⊆ {u : ℝ≥0 | (u : ℝ≥0∞) ≤ z} := fun u hu => le_trans (ENNReal.coe_le_coe.2 hu.2) ht
  set S : Set ℝ≥0 := Icc 0 t ∩ (fun u => (γ u).im) ⁻¹' Iic 0 with hS
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le⟩, le_of_eq h0⟩
  have hSc : IsClosed S :=
    (Complex.continuous_im.comp_continuousOn (hc.mono hI)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsS : sSup S ∈ S := hSc.csSup_mem hSne ⟨t, fun u hu => hu.1.2⟩
  have hJ : Icc (sSup S) t ⊆ Icc 0 t := Icc_subset_Icc_left zero_le
  refine ⟨{w | w.im ≤ 0} ∪ γ '' Icc (sSup S) t, ?_, Or.inl (by simp),
    Or.inr ⟨t, ⟨hsS.1.2, le_rfl⟩, rfl⟩, ?_⟩
  · rintro w (hw | ⟨u, hu, rfl⟩)
    · exact Or.inr hw
    by_cases h2 : (γ u).im ≤ 0
    · exact Or.inr h2
    exact Or.inl ⟨⟨u, hI (hJ hu), rfl⟩, not_le.1 h2⟩
  · exact hL.union (γ (sSup S)) hsS.2 ⟨_, ⟨le_rfl, hsS.1.2⟩, rfl⟩
      (isPreconnected_Icc.image _ (hc.mono (hJ.trans hI)))

/-- The finiteness of the exceptional ends for two boundary flow lines which are ordered, or cross with an angle gap
below `π`.  It joins two results proved elsewhere: `two_lines_finite_exceptional_ends` for ordered lines, and
`crossing_lines_finite_exceptional_ends`, in the same form as here, for lines which cross.  The second is not to be
proved again here. -/
theorem ends_between_lines (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (hgap : (y < x → θ < φ + Real.pi) ∧ (x < y → φ < θ + Real.pi)) :
    ∀ᵐ ω ∂P, EndsBetween ((X ω).finiteTrace ∩ QuantumZipper.H) ((Y ω).finiteTrace ∩ QuantumZipper.H) := by
  obtain ⟨-, η, ζ, hfl, hXe⟩ := hX
  obtain ⟨-, η', ζ', hfl', hYe⟩ := hY
  have htr := IGBlueprint.Lib.N5_2.ae_transient hk.1 (IGBlueprint.Lib.N5_2.word_ordered b k x θ) hfl
  have htr' := IGBlueprint.Lib.N5_2.ae_transient hk.1 (IGBlueprint.Lib.N5_2.word_ordered b k y φ) hfl'
  have hs := InteractingSLE.Theorem14.SB.IsFlowLine.ae_seed_continuousOn hfl
  have hs' := InteractingSLE.Theorem14.SB.IsFlowLine.ae_seed_continuousOn hfl'
  have key : ∀ᵐ ω ∂P, ∀ A B : Set ℂ, A = η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} →
      B = η' ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ' ω} → ∀ z₀ ∈ QuantumZipper.H \ (A ∪ B),
      connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀ ≠ connectedComponentIn (QuantumZipper.H \ A) z₀ →
      connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀ ≠ connectedComponentIn (QuantumZipper.H \ B) z₀ →
      ∀ f : ℂ → ℂ, IsConformalBijection f (ball 0 1) (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) →
        ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
          ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
            ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧
                ∃ r > 0, A ∩ closure (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) ∩ ball p r ⊆ B) ∨
              (p ∈ A ∪ {z : ℂ | z.im = 0} ∧
                ∃ r > 0, B ∩ closure (connectedComponentIn (QuantumZipper.H \ (A ∪ B)) z₀) ∩ ball p r ⊆ A)) := by
    by_cases hord : (x < y → φ ≤ θ) ∧ (y < x → θ ≤ φ)
    · filter_upwards [two_lines_finite_exceptional_ends P k x y θ φ hk.1 hk.2 b hb h hh η ζ hfl η' ζ' hfl' hord]
        with ω h1
      intro A B hA hB z₀ hz₀ n1 n2 f hf
      subst hA hB
      obtain ⟨E, hE, h2⟩ := h1 z₀ hz₀ n1 n2 f hf
      refine ⟨E, hE, fun q hq hqE => ?_⟩
      obtain ⟨p, hp, h3⟩ := h2 q hq hqE
      refine ⟨p, hp, ?_⟩
      rcases h3 with ⟨a, r, hr, hsub⟩ | ⟨a, r, hr, hsub⟩
      · exact Or.inl ⟨a, r, hr, fun w hw => hsub ⟨hw.1.1, hw.2⟩⟩
      · exact Or.inr ⟨a, r, hr, fun w hw => hsub ⟨hw.1.1, hw.2⟩⟩
    · rw [not_and_or] at hord
      push Not at hord
      rcases hord with ⟨hxy, hθ⟩ | ⟨hyx, hφ⟩
      · filter_upwards [crossing_lines_finite_exceptional_ends P k x y θ φ hk.1 hk.2 b hb h hh η ζ hfl η' ζ' hfl'
          hxy hθ (hgap.2 hxy)] with ω h1
        intro A B hA hB z₀ hz₀ n1 n2 f hf
        subst hA hB
        exact h1 z₀ hz₀ n1 n2 f hf
      · filter_upwards [crossing_lines_finite_exceptional_ends P k y x φ θ hk.1 hk.2 b hb h hh η' ζ' hfl' η ζ hfl
          hyx hφ (hgap.1 hyx)] with ω h1
        intro A B hA hB z₀ hz₀ n1 n2 f hf
        have e : QuantumZipper.H \ (B ∪ A) = QuantumZipper.H \ (A ∪ B) := by rw [union_comm]
        have h4 : ∀ w₀ ∈ QuantumZipper.H \ (B ∪ A),
            connectedComponentIn (QuantumZipper.H \ (B ∪ A)) w₀ ≠ connectedComponentIn (QuantumZipper.H \ B) w₀ →
            connectedComponentIn (QuantumZipper.H \ (B ∪ A)) w₀ ≠ connectedComponentIn (QuantumZipper.H \ A) w₀ →
            ∀ g : ℂ → ℂ, IsConformalBijection g (ball 0 1) (connectedComponentIn (QuantumZipper.H \ (B ∪ A)) w₀) →
              ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
                ∃ p : ℂ, Tendsto g (𝓝[ball 0 1] q) (𝓝 p) ∧
                  ((p ∈ A ∪ {z : ℂ | z.im = 0} ∧
                      ∃ r > 0, B ∩ closure (connectedComponentIn (QuantumZipper.H \ (B ∪ A)) w₀) ∩ ball p r ⊆ A) ∨
                    (p ∈ B ∪ {z : ℂ | z.im = 0} ∧
                      ∃ r > 0, A ∩ closure (connectedComponentIn (QuantumZipper.H \ (B ∪ A)) w₀) ∩ ball p r ⊆ B)) := by
          subst hA hB
          exact h1
        rw [e] at h4
        obtain ⟨E, hE, h2⟩ := h4 z₀ hz₀ n2 n1 f hf
        refine ⟨E, hE, fun q hq hqE => ?_⟩
        obtain ⟨p, hp, h3⟩ := h2 q hq hqE
        exact ⟨p, hp, h3.symm⟩
  filter_upwards [key, htr, htr', hs, hs', hXe, hYe] with ω hkey htr htr' hs hs' hXe hYe
  set A : Set ℂ := η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} with hA
  set B : Set ℂ := η' ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ' ω} with hB
  have eX : (X ω).finiteTrace ∩ QuantumZipper.H = A ∩ QuantumZipper.H := by
    rw [hXe, IGBlueprint.Lib.N5_2.finiteTrace_completed (show IGBlueprint.Lib.N5_2.Regular (η ω) (ζ ω) from
      ⟨hs.2, htr⟩)]
  have eY : (Y ω).finiteTrace ∩ QuantumZipper.H = B ∩ QuantumZipper.H := by
    rw [hYe, IGBlueprint.Lib.N5_2.finiteTrace_completed (show IGBlueprint.Lib.N5_2.Regular (η' ω) (ζ' ω) from
      ⟨hs'.2, htr'⟩)]
  have oX : IsOpen (QuantumZipper.H \ (A ∩ QuantumZipper.H)) := by
    rw [← eX, sdiff_inter_self_eq_sdiff]
    exact QuantumZipper.isOpen_H.sdiff (IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace (X ω))
  have oY : IsOpen (QuantumZipper.H \ (B ∩ QuantumZipper.H)) := by
    rw [← eY, sdiff_inter_self_eq_sdiff]
    exact QuantumZipper.isOpen_H.sdiff (IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace (Y ω))
  rw [eX, eY]
  intro z₀ hz₀ n1 n2
  have e1 : QuantumZipper.H \ (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H) = QuantumZipper.H \ (A ∪ B) := by
    rw [← union_inter_distrib_right, sdiff_inter_self_eq_sdiff]
  have eA : QuantumZipper.H \ (A ∩ QuantumZipper.H) = QuantumZipper.H \ A := sdiff_inter_self_eq_sdiff
  have eB : QuantumZipper.H \ (B ∩ QuantumZipper.H) = QuantumZipper.H \ B := sdiff_inter_self_eq_sdiff
  have hSo : IsOpen (QuantumZipper.H \ (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H)) := by
    have e' : QuantumZipper.H \ (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H) =
        (QuantumZipper.H \ (A ∩ QuantumZipper.H)) ∩ (QuantumZipper.H \ (B ∩ QuantumZipper.H)) := by
      ext w; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto
    rw [e']; exact oX.inter oY
  have hpc : IsPreconnected (lowerUnion (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H)) := by
    have p1 := preconnected_lowerUnion_path (η ω) (ζ ω) hs.2 (by rw [hs.1]; exact Complex.ofReal_im x)
    have p2 := preconnected_lowerUnion_path (η' ω) (ζ' ω) hs'.2 (by rw [hs'.1]; exact Complex.ofReal_im y)
    have e' : lowerUnion (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H) =
        lowerUnion (A ∩ QuantumZipper.H) ∪ lowerUnion (B ∩ QuantumZipper.H) := by
      simp only [lowerUnion]
      exact union_union_distrib_right _ _ _
    rw [e']
    exact p1.union 0 (Or.inr (show (0 : ℂ).im ≤ 0 by simp)) (Or.inr (show (0 : ℂ).im ≤ 0 by simp)) p2
  have hunb : ∀ w ∈ lowerUnion (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H), ¬ Bornology.IsBounded
      (connectedComponentIn (lowerUnion (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H)) w) := by
    intro w hw hbd
    have h1 : {w : ℂ | w.im ≤ 0} ⊆
        connectedComponentIn (lowerUnion (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H)) w :=
      (show {w : ℂ | w.im ≤ 0} ⊆ lowerUnion (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H) from
        subset_union_right).trans (hpc.subset_connectedComponentIn hw Subset.rfl)
    obtain ⟨C, hC⟩ := (hbd.subset h1).exists_norm_le
    have h2 := hC ((|C| + 1 : ℝ) : ℂ) (by show (((|C| + 1 : ℝ)) : ℂ).im ≤ 0; rw [Complex.ofReal_im])
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith [le_abs_self C]
  have hsc := isSimplyConnected_connectedComponentIn_compl hSo hunb hz₀
  have hCo := hSo.connectedComponentIn (x := z₀)
  have hCc := isConnected_connectedComponentIn_iff.2 hz₀
  have hCne : connectedComponentIn (QuantumZipper.H \ (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H)) z₀ ≠ univ := by
    intro hu
    have h0 : (0 : ℂ) ∈ QuantumZipper.H :=
      (connectedComponentIn_subset _ _ (show (0 : ℂ) ∈ connectedComponentIn
        (QuantumZipper.H \ (A ∩ QuantumZipper.H ∪ B ∩ QuantumZipper.H)) z₀ by rw [hu]; trivial)).1
    exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : ℂ).im from h0)
  obtain ⟨f, hf, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto hCo hCc hsc hCne
    (mem_connectedComponentIn hz₀)
  refine ⟨f, hf, ?_⟩
  rw [e1] at hz₀ n1 n2 hf ⊢
  rw [eA] at n1
  rw [eB] at n2
  obtain ⟨E, hE, h2⟩ := hkey A B hA hB z₀ hz₀ n1 n2 f hf
  refine ⟨E, hE, fun q hq hqE => ?_⟩
  obtain ⟨p, hp, h3⟩ := h2 q hq hqE
  refine ⟨p, hp, ?_⟩
  have hp0 : 0 ≤ p.im := by
    haveI : (𝓝[ball (0 : ℂ) 1] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hq)
    refine ge_of_tendsto ((Complex.continuous_im.tendsto p).comp hp) (eventually_mem_nhdsWithin.mono fun w hw => ?_)
    exact le_of_lt (show (0 : ℝ) < (f w).im from (connectedComponentIn_subset _ _ (hf.2.mapsTo hw)).1)
  have hmem : ∀ T : Set ℂ, p ∈ T ∪ {z : ℂ | z.im = 0} → p ∈ T ∩ QuantumZipper.H ∪ {z : ℂ | z.im = 0} := by
    rintro T (hT | hT)
    · rcases hp0.eq_or_lt with h0 | h0
      · exact Or.inr h0.symm
      · exact Or.inl ⟨hT, h0⟩
    · exact Or.inr hT
  rcases h3 with ⟨a, r, hr, hsub⟩ | ⟨a, r, hr, hsub⟩
  · exact Or.inl ⟨hmem B a, r, hr, fun w hw => ⟨hsub ⟨⟨hw.1.1.1, hw.1.2⟩, hw.2⟩, hw.1.1.2⟩⟩
  · exact Or.inr ⟨hmem A a, r, hr, fun w hw => ⟨hsub ⟨⟨hw.1.1.1, hw.1.2⟩, hw.2⟩, hw.1.1.2⟩⟩

/-- There is a measurable set of records `(the two lines, a field)` which contains the lines with the union mean, and
on which the lines determine the field on the tests which miss them. -/
theorem union_record (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (hends : ∀ᵐ ω ∂P, EndsBetween (AX ω) (AY ω))
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g) :
    ∃ S : Set ((Curve × Curve) × HField), MeasurableSet S ∧ (∀ᵐ ω ∂P, ((X ω, Y ω), g ω) ∈ S) ∧
      ∀ᵐ ω ∂P, ∀ c c' : HField, ((X ω, Y ω), c) ∈ S → ((X ω, Y ω), c') ∈ S →
        ∀ ψ : HTest, Disjoint (tsupport ψ) (AX ω ∪ AY ω) → c ψ = c' ψ := by
  sorry

/-- The set of the two traces is a measurable function of the two lines. -/
theorem measurable_two_traces :
    Measurable[_, hittingSigma] fun c : Curve × Curve =>
      (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H := by
  have h1 : Measurable[_, hittingSigma] fun c : Curve × Curve => c.1.finiteTrace ∪ c.2.finiteTrace := by
    exact measurable_union_hitting (IGBlueprint.Lib.N4_5M.measurable_finiteTrace.comp measurable_fst)
      (IGBlueprint.Lib.N4_5M.measurable_finiteTrace.comp measurable_snd)
  have h2 : Measurable[hittingSigma, hittingSigma] fun S : Set ℂ => S ∩ QuantumZipper.H := by
    refine @measurable_generateFrom (Set ℂ) (Set ℂ) hittingSigma _ _ ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have e : (fun S : Set ℂ => S ∩ QuantumZipper.H) ⁻¹' {A | (A ∩ U).Nonempty}
        = {A | (A ∩ U).Nonempty} := by
      ext S
      show ((S ∩ QuantumZipper.H) ∩ U).Nonempty ↔ (S ∩ U).Nonempty
      rw [inter_assoc, inter_eq_right.2 hUH]
    rw [e]
    exact MeasurableSpace.measurableSet_generateFrom ⟨U, hU, hUH, rfl⟩
  exact h2.comp h1

/-- The tests off the lines, for two lines ordered or with an angle gap below `π`. -/
theorem union_off_readable_narrow (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (hgap : (y < x → θ < φ + Real.pi) ∧ (x < y → φ < θ + Real.pi))
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g)
    (ψ : HTest) :
    ∃ Ψ : Curve × Curve → ℝ, Measurable Ψ ∧
      ∀ᵐ ω ∂P, Disjoint (tsupport ψ) (AX ω ∪ AY ω) → g ω ψ = Ψ (X ω, Y ω) := by
  have hA : Measurable[mΩ, hittingSigma] fun ω => AX ω ∪ AY ω := measurable_union_hitting hAX hAY
  have hends : ∀ᵐ ω ∂P, EndsBetween (AX ω) (AY ω) := by
    filter_upwards [hAXX, hAYY, ends_between_lines P k x y θ φ hk b hb h hh X Y hX hY hgap] with ω h1 h2 h3
    rw [h1, h2]
    exact h3
  obtain ⟨S, hS, hmem, huniq⟩ :=
    union_record P k x y θ φ hk b hb h hh X Y hX hY F hF h₀ hh₀ hsplit AX AY hAX hAY hAXX hAYY hends g hg
  -- the lines which the test misses
  set G : Set (Curve × Curve) :=
    {c | Disjoint (tsupport ψ) ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H)} with hG
  have hGm : MeasurableSet G := by
    have e : G = (fun c : Curve × Curve => (c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H) ⁻¹'
        {T | Disjoint (tsupport ψ) (relClosureH T)} := by
      ext c
      have ho : IsOpen (QuantumZipper.H \ ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H)) := by
        rw [sdiff_inter_self_eq_sdiff]
        exact QuantumZipper.isOpen_H.sdiff ((IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c.1).union
          (IGBlueprint.Lib.ChartChoice.isClosed_finiteTrace c.2))
      show Disjoint (tsupport ψ) ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H) ↔
        Disjoint (tsupport ψ) (relClosureH ((c.1.finiteTrace ∪ c.2.finiteTrace) ∩ QuantumZipper.H))
      rw [relClosureH_eq inter_subset_right ho]
    rw [e]
    exact measurable_two_traces (measurableSet_disjoint_relClosureH ψ.hasCompactSupport ψ.tsupport_subset)
  have hZ : AEMeasurable (fun ω => (X ω, Y ω)) P := hX.1.prodMk hY.1
  have hGX : ∀ᵐ ω ∂P, ((X ω, Y ω) ∈ G ↔ Disjoint (tsupport ψ) (AX ω ∪ AY ω)) := by
    filter_upwards [hAXX, hAYY] with ω h1 h2
    rw [h1, h2, ← union_inter_distrib_right]
    rfl
  set Fψ : (Curve × Curve) × HField → ℝ :=
    (Prod.fst ⁻¹' G).indicator (fun q : (Curve × Curve) × HField => q.2 ψ) with hFψ
  have hFm : Measurable Fψ :=
    ((LQGMetric.measurable_distOn_apply ψ).comp measurable_snd).indicator (measurable_fst hGm)
  have hgm : AEMeasurable g P := (hg.1.mono (germSigma_le hA hh₀.measurable) le_rfl).aemeasurable
  have hon : ∀ (z : Curve × Curve) (c : HField), z ∈ G → Fψ (z, c) = c ψ := fun z c hz =>
    indicator_of_mem (show (z, c) ∈ Prod.fst ⁻¹' G from hz) _
  have hoff : ∀ (z : Curve × Curve) (c : HField), z ∉ G → Fψ (z, c) = 0 := fun z c hz =>
    indicator_of_notMem (show (z, c) ∉ Prod.fst ⁻¹' G from hz) _
  have hu : ∀ᵐ ω ∂P, ∀ c c' : HField, ((X ω, Y ω), c) ∈ S → ((X ω, Y ω), c') ∈ S →
      Fψ ((X ω, Y ω), c) = Fψ ((X ω, Y ω), c') := by
    filter_upwards [huniq, hGX] with ω h1 h2 c c' hc hc'
    by_cases hg' : (X ω, Y ω) ∈ G
    · rw [hon _ c hg', hon _ c' hg']
      exact h1 c c' hc hc' ψ (h2.1 hg')
    · rw [hoff _ c hg', hoff _ c' hg']
  obtain ⟨Ψ, hΨ, he⟩ := comp_of_section_value P (fun ω => (X ω, Y ω)) g hZ hgm S hS Fψ hFm hmem hu
  refine ⟨Ψ, hΨ, ?_⟩
  filter_upwards [he, hGX] with ω h1 h2 h3
  exact (hon _ (g ω) (h2.2 h3)).symm.trans h1

end IGBlueprint.PrintedIV
