import IGBlueprint.Lib.N47_2FinLawNrm
import InteractingSLE.Spec.Supplement.WalkInfSide

/-!
# Node 47.2, step `LawStep`: the heights of the walks in a normalized chart

`norm_tendsto`: the mean of the field given the two walks, read in a normalized chart of a component, has the value of the word at all
but finitely many real points. The proof is the one of `WalkBdry.walkUnionBdryStatement_of_side` in the first paper, stated for every
normalized chart. `mean_path`: the mean is a function of the two walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Complex Metric
open scoped NNReal ENNReal
open LQGMetric (TestOn DistOn)

namespace IGBlueprint.Lib.N47_2FinLaw

local notation "QH" => QuantumZipper.H

open InteractingSLE InteractingSLE.Wire InteractingSLE.Theorem14
open WalkLaw GW3Between LocalSets WalkMean WalkBdry

theorem thm12p : Exist.Staged.Theorem12ParamStatement.{0} :=
  Exist.Param12.theorem12ParamStatement_of_thm12_thm13 T14Asm7.h12 T14Asm7.h13

theorem thm13 : Exist.Theorem13Statement.{0} := T14Asm7.h13

theorem side_right : WalkPrefixSideStatement.{0} (-(Real.pi / 2)) true :=
  WalkInf.walkPrefixSideStatement_right_of_thm12_thm13 thm12p thm13

theorem side_left : WalkPrefixSideStatement.{0} (Real.pi / 2) false :=
  WalkInf.walkPrefixSideStatement_left_of_thm12_thm13 thm12p thm13

/-- The mean of the two walks is determined by the walks. -/
theorem mean_path : WalkUnionMeanPathStatement.{0} :=
  walkUnionMeanPathStatement_of_bdry thm12p thm13
    (walkUnionBdryStatement_of_side thm12p thm13 walk_facts.1 walk_facts.2.1 side_right side_left walk_facts.2.2)

/-- **The mean in a normalized chart has the values of the word.** -/
theorem norm_tendsto {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {b : ℝ → ℝ} {jumps : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b jumps) {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistOn upperHalfPlaneOpens} (hh : IsGFFWithBoundaryData P h b jumps)
    {W' : ℝ≥0 → Ω → ℝ} {ζ' : Ω → ℝ≥0∞} (hcf : IsCenteredCounterflowDriver κ P h W' ζ') (hζ' : ∀ᵐ ω ∂P, ζ' ω = ⊤)
    {E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}
    (hE : ∀ spec : ExplSpec, IsBoundaryContinuedProgram spec.2.2 → IsStagedHistory κ b jumps P h spec (E spec))
    (hreg : ∀ spec : ExplSpec, IsBoundaryContinuedProgram spec.2.2 → StagedPiecesRegular κ b jumps P spec (E spec))
    (hreg' : ∀ (spec : ExplSpec) (k : ℕ) (ω : Ω), Exist.Staged.IsRegularDriver (E spec k ω))
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b jumps u₀)
    {A' : Ω → Set ℂ} (hA'm : Measurable[mΩ, hittingSigma] A') (hA'ae : ∀ᵐ ω ∂P, A' ω = walkUnionSet κ b jumps E ω)
    {g : Ω → DistOn upperHalfPlaneOpens} (hg : IsLocalSetMean A' (WholeField.centredField h u₀) P g) :
    ∀ᵐ ω ∂P, ∀ C ∈ betweenComponents
        (physOf (boundaryWalkSpec b jumps (-(Real.pi / 2)) true) (walkRuns κ b jumps E ω).1)
        (physOf (boundaryWalkSpec b jumps (Real.pi / 2) false) (walkRuns κ b jumps E ω).2),
      ∀ t, IsNormChart κ b jumps (walkRuns κ b jumps E ω) C t → ∀ v : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd v (QH \ A' ω) →
        (∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ QH \ A' ω → g ω φ = ∫ z, v z * φ z) →
        ∃ Eℝ : Set ℝ, Eℝ.Finite ∧ ∀ x : ℝ, x ∉ Eℝ →
          Tendsto (fun w => v (t.1.2.1 w) + u₀ (t.1.2.1 w) + QuantumZipper.chiC κ * t.1.2.2 (t.1.2.1 w))
            (𝓝[QH] (x : ℂ)) (𝓝 (t.2.1 x)) := by
  classical
  have hPR : WalkCont.RightWalkProperRegStatement.{0} := walk_facts.1
  have hPL : GW3SidedProof.LeftWalkProperRegStatement.{0} := walk_facts.2.1
  have hSR : WalkPrefixSideStatement.{0} (-(Real.pi / 2)) true := side_right
  have hSL : WalkPrefixSideStatement.{0} (Real.pi / 2) false := side_left
  have h12p : Exist.Staged.Theorem12ParamStatement.{0} := thm12p
  have h13 : Exist.Theorem13Statement.{0} := thm13
  have hpi := Real.pi_pos
  have hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens (WholeField.centredField h u₀) P :=
    Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have hprR := GW1X.isBoundaryContinuedProgram_walkR b jumps
  have hprL := GW1X.isBoundaryContinuedProgram_walkL b jumps
  -- the two walks
  obtain ⟨AR, -, hARae, hARp, hARm, hARloc⟩ := exists_walkVersion h12p h13 (θ := -(Real.pi / 2))
    ⟨le_rfl, by linarith⟩ true hκ hκ4 hb hh hE hreg hreg' hu₀
  obtain ⟨AL, -, hALae, hALp, hALm, hALloc⟩ := exists_walkVersion h12p h13 (θ := Real.pi / 2)
    ⟨by linarith, le_rfl⟩ false hκ hκ4 hb hh hE hreg hreg' hu₀
  obtain ⟨gR, hgR⟩ := IsLocalSet.exists_isLocalSetMean hh0 hARm hARloc
  obtain ⟨gL, hgL⟩ := IsLocalSet.exists_isLocalSetMean hh0 hALm hALloc
  -- the union
  have hdet := pastDetRegStatement_of_thm12_thm13 thm12p thm13
  have hRl := WalkLeaf.walkMarkedLocalRegAEStatement_of_thm12_thm13 h12p h13 (θ := -(Real.pi / 2))
    ⟨le_rfl, by linarith⟩ true
  have hLl := WalkLeaf.walkMarkedLocalRegAEStatement_of_thm12_thm13 h12p h13 (θ := Real.pi / 2)
    ⟨by linarith, le_rfl⟩ false
  obtain ⟨hUev, hUo, -, hlocU⟩ := walkUnion_markedAE hdet hRl hLl hκ hκ4 hb hh hE hreg hreg' hu₀
  have hA'c : ∀ᵐ ω ∂P, A' ω ⊆ QH ∧ IsOpen (QH \ A' ω) := by
    filter_upwards [hA'ae, hUo] with ω h1 h2
    rw [h1]
    exact ⟨union_subset (walkSet_subset_H _ _ _ _ _ _) (walkSet_subset_H _ _ _ _ _ _), h2⟩
  have hA'loc : IsLocalSet A' (WholeField.centredField h u₀) P :=
    ((isLocalSet_tfae hh0 hA'm hA'c).out 1 4).1
      (isHistoryAvoidanceLocal_congr_ae (hA'ae.mono fun ω h => h.symm) hlocU).isAvoidanceLocal
  have hA'J : MeasurableSpace.comap A' hittingSigma ≤ aeSigma (jointPast κ b jumps E) P :=
    hitting_comap_le_aeSigma (avoid_aeSigma_congr hA'ae hUev)
  have hARJ : MeasurableSpace.comap AR hittingSigma ≤ aeSigma (jointPast κ b jumps E) P :=
    hARp.comap_le.trans (le_sup_left.trans (le_aeSigma _ P))
  have hALJ : MeasurableSpace.comap AL hittingSigma ≤ aeSigma (jointPast κ b jumps E) P :=
    hALp.comap_le.trans (le_sup_right.trans (le_aeSigma _ P))
  -- unbounded lower unions
  have hPRω := hPR κ hκ hκ4 b jumps hb P h hh W' ζ' hcf hζ' E hE hreg
  have hPLω := hPL κ hκ hκ4 b jumps hb P h hh W' ζ' hcf hζ' E hE hreg
  have hunbR : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (AR ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (AR ω)) z) := by
    filter_upwards [hPRω, hARae] with ω ⟨γ, hγ, _, hγr⟩ he
    rw [he]
    exact unbounded_lowerUnion_of_range hγ hγr.symm
  have hunbL : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (AL ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (AL ω)) z) := by
    filter_upwards [hPLω, hALae] with ω ⟨γ, hγ, _, hγr⟩ he
    rw [he]
    exact unbounded_lowerUnion_of_range hγ hγr.symm
  have hunbU : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (A' ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (A' ω)) z) := by
    filter_upwards [hPRω, hPLω, hA'ae] with ω ⟨γ₁, hγ₁, h₁₀, hγ₁r⟩ ⟨γ₂, hγ₂, h₂₀, hγ₂r⟩ he
    rw [he]
    exact unbounded_lowerUnion_of_range₂ hγ₁ hγ₂ h₁₀ h₂₀ hγ₁r.symm hγ₂r.symm
  -- the comparisons with the union
  have hURae : ∀ᵐ ω ∂P, AR ω ∪ A' ω = walkUnionSet κ b jumps E ω := by
    filter_upwards [hARae, hA'ae] with ω h1 h2
    rw [h1, h2, walkUnionSet]
    exact union_eq_right.2 subset_union_left
  have hULae : ∀ᵐ ω ∂P, AL ω ∪ A' ω = walkUnionSet κ b jumps E ω := by
    filter_upwards [hALae, hA'ae] with ω h1 h2
    rw [h1, h2, walkUnionSet]
    exact union_eq_right.2 subset_union_right
  have hcR := ae_tendsto_sub_of_walkUnion h12p h13 hκ hκ4 hb hh hE hreg hreg' hu₀ hARm hA'm hARloc hA'loc
    hARJ hA'J hURae hunbR hunbU hgR hg
  have hcL := ae_tendsto_sub_of_walkUnion h12p h13 hκ hκ4 hb hh hE hreg hreg' hu₀ hALm hA'm hALloc hA'loc
    hALJ hA'J hULae hunbL hunbU hgL hg
  have hreal := Sec7.IsLocalSetMean.ae_tendsto_zero_of_real hh0 hA'm hA'loc hg
  have hSRω := hSR κ hκ hκ4 b jumps hb P h hh W' ζ' hcf hζ' E hE hreg hreg' u₀ hu₀ AR hARm hARae gR hgR
  have hSLω := hSL κ hκ hκ4 b jumps hb P h hh W' ζ' hcf hζ' E hE hreg hreg' u₀ hu₀ AL hALm hALae gL hgL
  filter_upwards [hSRω, hSLω, hcR, hcL, hreal, hgR.2.1, hgL.2.1, hARae, hALae, hA'ae]
    with ω hSRω hSLω hcRω hcLω hrealω hgRω hgLω hARω hALω hA'ω
  intro C hC t ht v hv hvrep
  obtain ⟨hc, hpc, hcbd, Eℝ, hEf, hmatch⟩ := ht
  obtain ⟨wR, hwR, hwRrep⟩ := hgRω
  obtain ⟨wL, hwL, hwLrep⟩ := hgLω
  -- the sets at `ω`
  have hRw : walkSet κ b jumps (boundaryWalkSpec b jumps (-(Real.pi / 2)) true)
      (E (boundaryWalkSpec b jumps (-(Real.pi / 2)) true)) ω = wsetOf (walkRuns κ b jumps E ω).1 :=
    walkSet_eq_wsetOf _ _ _ _ _ ω
  have hLw : walkSet κ b jumps (boundaryWalkSpec b jumps (Real.pi / 2) false)
      (E (boundaryWalkSpec b jumps (Real.pi / 2) false)) ω = wsetOf (walkRuns κ b jumps E ω).2 :=
    walkSet_eq_wsetOf _ _ _ _ _ ω
  have hA'w : A' ω = wsetOf (walkRuns κ b jumps E ω).1 ∪ wsetOf (walkRuns κ b jumps E ω).2 := by
    rw [hA'ω, walkUnionSet, hRw, hLw]
  have hARw : AR ω = wsetOf (walkRuns κ b jumps E ω).1 := hARω.trans hRw
  have hALw : AL ω = wsetOf (walkRuns κ b jumps E ω).2 := hALω.trans hLw
  -- the chart's inverse avoids both ranges
  have hCsub : C ⊆ QH \ (wsetOf (walkRuns κ b jumps E ω).1 ∪ wsetOf (walkRuns κ b jumps E ω).2) := by
    obtain ⟨z, -, -, -, rfl⟩ := hC
    intro w hw
    have hw' := connectedComponentIn_subset _ _ hw
    refine ⟨hw'.1, fun hwU => hw'.2 ?_⟩
    rcases hwU with hw1 | hw2
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 (mem_iUnion₂.1 hw1.1))))
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 (mem_iUnion₂.1 hw2.1))))
  have hcHR : ∀ z ∈ QH, t.1.2.1 z ∈ QH \ (AR ω ∪ A' ω) := fun z hz => by
    rw [hARw, hA'w, ← union_assoc, union_self]
    exact hCsub (hc.2.2.1 hz)
  have hcHL : ∀ z ∈ QH, t.1.2.1 z ∈ QH \ (AL ω ∪ A' ω) := fun z hz => by
    rw [hALw, hA'w, union_comm (wsetOf _) (wsetOf _), ← union_assoc, union_self, union_comm]
    exact hCsub (hc.2.2.1 hz)
  have hcHU : ∀ z ∈ QH, t.1.2.1 z ∈ QH \ A' ω := fun z hz => by
    rw [hA'w]
    exact hCsub (hc.2.2.1 hz)
  -- the real matches
  have hrealx : ∀ x : ℝ, IsRealMatch (walkRuns κ b jumps E ω).1 (walkRuns κ b jumps E ω).2 b jumps t.1 x (t.2.1 x) →
      Tendsto (fun w => v (t.1.2.1 w) + u₀ (t.1.2.1 w) + QuantumZipper.chiC κ * t.1.2.2 (t.1.2.1 w))
        (𝓝[QH] (x : ℂ)) (𝓝 (t.2.1 x)) := fun x hm =>
    tendsto_of_realMatch hm hcHU hA'w.le (fun a ha => hrealω v hv hvrep a ha) hu₀
  refine ⟨insert 0 Eℝ, hEf.insert 0, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h0 => hx (Or.inl h0)
  have hxE : x ∉ Eℝ := fun h' => hx (Or.inr h')
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · rcases (hmatch x hxE).2 hneg with ⟨hpm, hval⟩ | hrm
    · rw [hval, bigLambda]
      refine tendsto_of_pieceMatch (w := wL) hpm hcHL ?_ ?_
      · intro pre post pc τ hs hτ y p hinv hpP hloc hside
        have := (hSLω wL hwL hwLrep pre post pc hs τ hτ y p hinv hpP (by rwa [hLw])).2
          (by simpa using hside)
        exact this
      · intro p hp hloc
        refine hcLω wL v hwL hwLrep hv hvrep p (by rw [hALw]; exact hp) ?_ ?_ ?_
        · rw [hA'w]
          rcases hp with hp | hp
          · exact Or.inl (Or.inr hp)
          · exact Or.inr hp
        · obtain ⟨r, hr, hsub⟩ := hloc
          refine ⟨r, hr, ?_⟩
          rw [hA'w, hALw, union_inter_distrib_right]
          exact union_subset hsub inter_subset_left
        · refine ⟨1, one_pos, ?_⟩
          rw [hA'w, hALw]
          exact inter_subset_left.trans subset_union_right
    · exact hrealx x hrm
  · rcases (hmatch x hxE).1 hpos with ⟨hpm, hval⟩ | hrm
    · rw [hval, bigLambda]
      refine tendsto_of_pieceMatch (w := wR) hpm hcHR ?_ ?_
      · intro pre post pc τ hs hτ y p hinv hpP hloc hside
        have := (hSRω wR hwR hwRrep pre post pc hs τ hτ y p hinv hpP (by rwa [hRw])).1
          (by simpa using hside)
        rw [show -(sleLambda κ - Real.pi / 2 * QuantumZipper.chiC κ) =
          -sleLambda κ - -(Real.pi / 2) * QuantumZipper.chiC κ by ring]
        exact this
      · intro p hp hloc
        refine hcRω wR v hwR hwRrep hv hvrep p (by rw [hARw]; exact hp) ?_ ?_ ?_
        · rw [hA'w]
          rcases hp with hp | hp
          · exact Or.inl (Or.inl hp)
          · exact Or.inr hp
        · obtain ⟨r, hr, hsub⟩ := hloc
          refine ⟨r, hr, ?_⟩
          rw [hA'w, hARw, union_inter_distrib_right]
          exact union_subset inter_subset_left hsub
        · refine ⟨1, one_pos, ?_⟩
          rw [hA'w, hARw]
          exact inter_subset_left.trans subset_union_left
    · exact hrealx x hrm

end IGBlueprint.Lib.N47_2FinLaw
