import IGBlueprint.Lib.N15_1Relative

/-! Conditional pocket data for every component simultaneously, using only
the retained histories of the two walks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N15_1
open IGBlueprint InteractingSLE InteractingSLE.Theorem14

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {b : Steps} {h : Ω → HField}
  {X : Ω → Stage} {E : History Ω} {K : ℝ}

theorem conditional_components (hK : 4 < K) (hb : b.valid)
    (hgff : IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : IsCenteredCounterflowDriver (dual K) P h (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (walksPast (dual K) b E) ω₀,
      CompData (X ω).W (boundaryWalkSet (dual K) b E .right ω)
        (boundaryWalkSet (dual K) b E .left ω) := by
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := hlife.mono fun _ hl => hl.1
  have hk := IsCenteredCounterflowDriver.componentKernels (dual_pos hK) (dual_lt_four hK)
    b.value b.changes hb hgff hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2)
  filter_upwards [hk,fixed_walks hE,ae_context P b h X E hK hb hgff hcf hlife hE]
    with ω₀ hcomp hfix hctx
  let ν := condExpKernel P (walksPast (dual K) b E) ω₀
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let R := boundaryWalkSet (dual K) b E .right ω₀
  let L := boundaryWalkSet (dual K) b E .left ω₀
  obtain ⟨⟨γR,γL,heR,heL,hR,hL⟩,hf⟩ := hctx
  have hU := (hf γR γL heR heL hR hL).2.2.2.2.2.2
  rw [heR,heL] at hU
  have hopen : ∀ C ∈ betweenComponents R L, IsOpen C := fun C hC => (hU C hC).1
  have hch : ∀ C ∈ betweenComponents R L, ∃ c : Chart, IsComponentChart R L C c := by
    unfold R L
    rw [walk_right,walk_left]
    exact hcomp.1
  classical
  let cs : Set ℂ → Chart := fun C =>
    if hC : C ∈ betweenComponents R L then (hch C hC).choose else default
  have hcs : ∀ C ∈ betweenComponents R L, IsComponentChart R L C (cs C) := fun C hC => by
    simp only [cs, dite_eq_left hC]
    exact (hch C hC).choose_spec
  have hcs' := hcs
  unfold R L at hcs'
  rw [walk_right, walk_left] at hcs'
  obtain ⟨ℓ,hC,WC,ζC,hdata,-⟩ := hcomp.2 cs hcs'
  have hall : ∀ᵐ ω ∂ν, CompData (X ω).W R L := by
    unfold CompData
    refine (ae_ball_iff (countable_between hopen)).2 ?_
    intro C hmem
    have hmem' := hmem
    unfold R L at hmem'
    rw [walk_right, walk_left] at hmem'
    obtain ⟨_,_,⟨bC,JC,hbC,_,hhC⟩,hwC,htC⟩ := hdata C hmem'
    have hl : ∀ᵐ ω ∂ν, ζC C ω = ⊤ := htC.mono fun _ hω => hω.1
    have ha := relative_facts (dual_pos hK) (dual_lt_four hK) hbC hhC hwC hl
    filter_upwards [htC,ha] with ω ht ⟨⟨hw,h0⟩,hg,hn⟩
    exact ⟨hopen C hmem,cs C,hcs C hmem,fun t => WC C t ω,hw,h0,ht.2,hg,hn⟩
  filter_upwards [hall,hfix] with ω hd hfixω
  rw [hfixω.1,hfixω.2]
  exact hd

end IGBlueprint.Lib.N15_1
