import IGBlueprint.Lib.N47_2FinLawHgt

/-!
# Node 47.2, step `LawStep`: the mean of the field given the two walks

`ae_moment`: for each test function in the region between the walks the mean under the conditional law given the two histories is the
value of the local-set mean of the union of the walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Complex Metric
open scoped NNReal ENNReal
open LQGMetric (TestOn DistOn)

namespace IGBlueprint.Lib.N47_2FinLaw

local notation "QH" => QuantumZipper.H

open InteractingSLE InteractingSLE.Wire InteractingSLE.Theorem14
open WalkLaw GW3Between LocalSets WalkMean WalkBdry GW3Joint

/-- The setting: a field with its counterflow and the regular histories of its boundary walks. -/
structure Setting (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → DistOn upperHalfPlaneOpens) (W' : ℝ≥0 → Ω → ℝ) (ζ' : Ω → ℝ≥0∞)
    (E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) : Prop where
  pos : 0 < κ
  lt : κ < 4
  pc : IsPiecewiseConstantBoundaryData b jumps
  gff : IsGFFWithBoundaryData P h b jumps
  flow : IsCenteredCounterflowDriver κ P h W' ζ'
  life : ∀ᵐ ω ∂P, ζ' ω = ⊤
  hist : ∀ spec : ExplSpec, IsBoundaryContinuedProgram spec.2.2 → IsStagedHistory κ b jumps P h spec (E spec)
  reg : ∀ spec : ExplSpec, IsBoundaryContinuedProgram spec.2.2 → StagedPiecesRegular κ b jumps P spec (E spec)
  drv : ∀ (spec : ExplSpec) (k : ℕ) (ω : Ω), Exist.Staged.IsRegularDriver (E spec k ω)

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens}
  {W' : ℝ≥0 → Ω → ℝ} {ζ' : Ω → ℝ≥0∞} {E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}

/-- The right walk. -/
def rgt (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (ω : Ω) : Set ℂ :=
  physOf (boundaryWalkSpec b jumps (-(Real.pi / 2)) true) (walkRuns κ b jumps E ω).1

/-- The left walk. -/
def lft (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (ω : Ω) : Set ℂ :=
  physOf (boundaryWalkSpec b jumps (Real.pi / 2) false) (walkRuns κ b jumps E ω).2

/-- The conditional law given the histories of the two walks. -/
abbrev knl (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (ω : Ω) : Measure Ω :=
  condExpKernel P (jointPast κ b jumps E) ω

/-- **The mean of the field given the two walks.** -/
theorem ae_moment (S : Setting κ b jumps P h W' ζ' E) {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b jumps u₀) :
    ∃ (A' : Ω → Set ℂ) (g : Ω → DistOn upperHalfPlaneOpens), Measurable[mΩ, hittingSigma] A' ∧
      (∀ᵐ ω ∂P, A' ω = walkUnionSet κ b jumps E ω) ∧ (∀ᵐ ω ∂P, IsOpen (QH \ A' ω)) ∧
      IsLocalSetMean A' (WholeField.centredField h u₀) P g ∧
      ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω₀ ∂P, tsupport φ ⊆ betweenUnion (rgt κ b jumps E ω₀) (lft κ b jumps E ω₀) →
        ∫ ω, h ω φ ∂(knl κ b jumps P E ω₀) = g ω₀ φ + ∫ z, u₀ z * φ z := by
  classical
  obtain ⟨hκ, hκ4, hb, hh, hcf, hζ', hE, hreg, hreg'⟩ := S
  have h12p : Exist.Staged.Theorem12ParamStatement.{0} := thm12p
  have h13 : Exist.Theorem13Statement.{0} := thm13
  have hpi := Real.pi_pos
  set wR := boundaryWalkSpec b jumps (-(Real.pi / 2)) true with hwR
  set wL := boundaryWalkSpec b jumps (Real.pi / 2) false with hwL
  have hprR : IsBoundaryContinuedProgram wR.2.2 := GW1X.isBoundaryContinuedProgram_walkR b jumps
  have hprL : IsBoundaryContinuedProgram wL.2.2 := GW1X.isBoundaryContinuedProgram_walkL b jumps
  have hdet := pastDetRegStatement_of_thm12_thm13 h12p h13
  have hRl := WalkLeaf.walkMarkedLocalRegAEStatement_of_thm12_thm13 h12p h13 (θ := -(Real.pi / 2))
    ⟨le_rfl, by linarith⟩ true
  have hLl := WalkLeaf.walkMarkedLocalRegAEStatement_of_thm12_thm13 h12p h13 (θ := Real.pi / 2)
    ⟨by linarith, le_rfl⟩ false
  obtain ⟨hAev, hAo, -, hloc₁⟩ := walkUnion_markedAE hdet hRl hLl hκ hκ4 hb hh hE hreg hreg' hu₀
  have hJle : jointPast κ b jumps E ≤ mΩ := sup_le ((hE _ hprR).2.1 _) ((hE _ hprL).2.1 _)
  obtain ⟨A', -, hA'ae, hA'ev⟩ := exists_version_of_aeSigma (A := walkUnionSet κ b jumps E)
    (fun ω => union_subset (walkSet_subset_H _ _ _ _ _ ω) (walkSet_subset_H _ _ _ _ _ ω)) hAo hAev
  have hA'm : Measurable[mΩ, hittingSigma] A' := WalkMean.measurable_hitting_of_avoid hJle hA'ev
  have hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens (WholeField.centredField h u₀) P :=
    Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have hloc : WholeField.IsHistoryAvoidanceLocal (jointPast κ b jumps E) A' (WholeField.centredField h u₀) P :=
    isHistoryAvoidanceLocal_congr_ae (hA'ae.mono fun ω h => h.symm) hloc₁
  have hAc : ∀ᵐ ω ∂P, A' ω ⊆ QH ∧ IsOpen (QH \ A' ω) := by
    filter_upwards [hA'ae, hAo] with ω h1 h2
    rw [h1]
    exact ⟨union_subset (walkSet_subset_H _ _ _ _ _ _) (walkSet_subset_H _ _ _ _ _ _), h2⟩
  have hlocA : IsLocalSet A' (WholeField.centredField h u₀) P :=
    ((isLocalSet_tfae hh0 hA'm hAc).out 1 4).1 hloc.isAvoidanceLocal
  obtain ⟨g, hg⟩ := IsLocalSet.exists_isLocalSetMean hh0 hA'm hlocA
  obtain ⟨Φ, hΦ⟩ := mean_path κ hκ hκ4 b jumps hb P h hh W' ζ' hcf hζ' E hE hreg hreg' u₀ hu₀ A' hA'm hA'ae g hg
  -- the walks are fixed under the conditional law
  obtain ⟨NR, hNR, hfibR⟩ := exists_run_eq_of_pastMap_eq (hreg _ hprR) wR.2.2.length
  obtain ⟨NL, hNL, hfibL⟩ := exists_run_eq_of_pastMap_eq (hreg _ hprL) wL.2.2.length
  have hpRm : Measurable[jointPast κ b jumps E] (Exist.Staged.pastMap κ b jumps wR (E wR) wR.2.2.length) :=
    (comap_measurable _).mono le_sup_left le_rfl
  have hpLm : Measurable[jointPast κ b jumps E] (Exist.Staged.pastMap κ b jumps wL (E wL) wL.2.2.length) :=
    (comap_measurable _).mono le_sup_right le_rfl
  have hfR := Sec7.Aux122Disint.ae_ae_condExpKernel_eq (P := P) hJle hpRm
  have hfL := Sec7.Aux122Disint.ae_ae_condExpKernel_eq (P := P) hJle hpLm
  have hNRk := KernelTower.ae_ae_condExpKernel_of_ae (P := P) hJle hNR
  have hNLk := KernelTower.ae_ae_condExpKernel_of_ae (P := P) hJle hNL
  have hfib : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂(condExpKernel P (jointPast κ b jumps E) ω₀),
      walkRuns κ b jumps E ω = walkRuns κ b jumps E ω₀ := by
    filter_upwards [hfR, hfL, hNRk, hNLk, hNR, hNL] with ω₀ e1 e2 n1 n2 h0R h0L
    filter_upwards [e1, e2, n1, n2] with ω f1 f2 m1 m2
    exact Prod.ext (hfibR ω m1 ω₀ h0R f1) (hfibL ω m2 ω₀ h0L f2)
  refine ⟨A', g, hA'm, hA'ae, hAc.mono fun ω h => h.2, hg, fun φ => ?_⟩
  have hhi : Integrable (fun ω => WholeField.centredField h u₀ ω φ) P :=
    (hh0.process.gaussian.hasGaussianLaw_eval φ).integrable
  have hgm := WangWu.IsLocalSetMean.ae_eq_condExp_germSigma_sup hh0 hA'm hlocA hJle hloc hg φ
  have hgi : Integrable (fun ω => g ω φ) P := integrable_condExp.congr hgm.symm
  have hle : germSigma A' (WholeField.centredField h u₀) ⊔ jointPast κ b jumps E ≤ mΩ :=
    sup_le (germSigma_le hA'm hh0.measurable) hJle
  have h1 : P[fun ω => g ω φ | jointPast κ b jumps E] =ᵐ[P]
      P[fun ω => WholeField.centredField h u₀ ω φ | jointPast κ b jumps E] :=
    (condExp_congr_ae hgm).trans (condExp_condExp_of_le le_sup_right hle)
  filter_upwards [h1, condExp_ae_eq_integral_condExpKernel hJle hgi, condExp_ae_eq_integral_condExpKernel hJle hhi,
    hhi.condExpKernel_ae (m := jointPast κ b jumps E), hfib,
    KernelTower.ae_ae_condExpKernel_of_ae (P := P) hJle hΦ, hΦ] with ω₀ e1 e2 e3 e0 e4 e5 e6 hs
  have hs' : tsupport φ ⊆ betweenUnion (ExplState.physSet κ b jumps wR (fun k => E wR k ω₀))
      (ExplState.physSet κ b jumps wL (fun k => E wL k ω₀)) := hs
  have a1 : ∫ ω, g ω φ ∂(knl κ b jumps P E ω₀) = g ω₀ φ := by
    have : (fun ω => g ω φ) =ᵐ[knl κ b jumps P E ω₀] fun _ => g ω₀ φ := by
      filter_upwards [e4, e5] with ω f1 f2
      have f3 := f2.2.1 φ (by
        change tsupport φ ⊆ betweenUnion (physOf wR (walkRuns κ b jumps E ω).1) (physOf wL (walkRuns κ b jumps E ω).2)
        rw [f1]; exact hs)
      rw [f3, f1, e6.2.1 φ hs']
    rw [integral_congr_ae this, integral_const, probReal_univ, one_smul]
  have a2 : ∫ ω, WholeField.centredField h u₀ ω φ ∂(knl κ b jumps P E ω₀) = g ω₀ φ := by
    rw [← a1]; exact e3.symm.trans (e1.symm.trans e2)
  have a3 : ∀ ω, h ω φ = WholeField.centredField h u₀ ω φ + ∫ z, u₀ z * φ z := fun ω => by
    rw [WholeField.centredField_apply h hu₀.1 ω φ, sub_add_cancel]
  simp_rw [a3]
  rw [integral_add e0 (integrable_const _), a2, integral_const, probReal_univ, one_smul]

end IGBlueprint.Lib.N47_2FinLaw
