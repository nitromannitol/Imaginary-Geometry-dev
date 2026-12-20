import IGBlueprint.Lib.N15_1Entry
import InteractingSLE.Spec.Supplement.GW4BarrierCond

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint InteractingSLE InteractingSLE.Theorem14

/-- **The component data** of a driver `W` and two walls. -/
def CompData (W : ℝ≥0 → ℝ) (R L : Set ℂ) : Prop :=
  ∀ C ∈ betweenComponents R L, IsOpen C ∧ ∃ c : Chart, IsComponentChart R L C c ∧
    ∃ WC : ℝ≥0 → ℝ, Continuous WC ∧ WC 0 = 0 ∧ IsComponentTraversal c.2.1 W WC ∧
      (∃ γ : ℝ≥0 → ℂ, IsGeneratingTrace WC ⊤ γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
      ∀ γ : ℝ≥0 → ℂ, IsGeneratingTrace WC ⊤ γ → ∀ t : ℝ≥0, 0 < t → γ t ≠ 0

/-- **Step 6, the named deterministic input**: in a band with the frontier facts, the component data
give the entry input (IG.tex 7152: "the traversal never repeats its ends by the opening argument"). -/
def PocketStep : Prop :=
  ∀ (W : ℝ≥0 → ℝ) (γ γR γL : ℝ≥0 → ℂ), Continuous W → W 0 = 0 → IsGeneratingTrace W ⊤ γ →
    GB10.NoSimpleArcInterval γ ⊤ → GB11.IsGB11Barrier γR γL γ → GW4Reg.WalkPocketShape γR γL →
    CompData W (range γR) (range γL) → EntryOnce γR γL γ

/-- Distinct components between two walls are disjoint. -/
theorem pairwiseDisjoint_between (R L : Set ℂ) : (betweenComponents R L).PairwiseDisjoint id := by
  rintro C ⟨z, -, -, -, rfl⟩ C' ⟨z', -, -, -, rfl⟩ hne
  refine Set.disjoint_left.2 fun w hw hw' => hne ?_
  simp only [id] at hw hw' ⊢
  rw [connectedComponentIn_eq hw, connectedComponentIn_eq hw']

/-- Open components between two walls are countably many. -/
theorem countable_between {R L : Set ℂ} (h : ∀ C ∈ betweenComponents R L, IsOpen C) :
    (betweenComponents R L).Countable := by
  refine (pairwiseDisjoint_between R L).countable_of_isOpen h ?_
  rintro C ⟨z, hz, -, -, rfl⟩
  exact ⟨z, mem_connectedComponentIn hz⟩

theorem properCurve_of_flow {γ : ℝ≥0 → ℂ} (h : GB11.IsCompleteSimpleFlow γ) :
    Supp9B.IsProperCurve γ :=
  ⟨h.1, h.2.1, fun t => h.2.2.2.1 t, h.2.2.2.2⟩

section Context

variable {K : ℝ} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
  (X : Ω → Stage) (E : History Ω)

/-- **Step 5 and the frontier facts**, for every parametrization of the walks. -/
theorem ae_context (hK : 4 < K) (hb : b.valid)
    (hgff : IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : IsCenteredCounterflowDriver (dual K) P h (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    ∀ᵐ ω ∂P, (∃ γR γL : ℝ≥0 → ℂ, range γR = boundaryWalkSet (dual K) b E .right ω ∧
        range γL = boundaryWalkSet (dual K) b E .left ω ∧
        GB11.IsCompleteSimpleFlow γR ∧ GB11.IsCompleteSimpleFlow γL) ∧
      ∀ γR γL : ℝ≥0 → ℂ, range γR = boundaryWalkSet (dual K) b E .right ω →
        range γL = boundaryWalkSet (dual K) b E .left ω →
        GB11.IsCompleteSimpleFlow γR → GB11.IsCompleteSimpleFlow γL →
        Continuous (fun t => (X ω).W t) ∧ (X ω).W 0 = 0 ∧
        IsGeneratingTrace (fun t => (X ω).W t) ⊤ (X ω).η ∧ GB10.NoSimpleArcInterval (X ω).η ⊤ ∧
        GB11.IsGB11Barrier γR γL (X ω).η ∧ GW4Reg.WalkPocketShape γR γL ∧
        ∀ C ∈ betweenComponents (range γR) (range γL),
          GW3.HasOrientedUniformizer (range γR) (range γL) C := by
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by filter_upwards [hlife] with ω h using h.1
  have hcf' := hcf
  obtain ⟨_, _, _, _, _, hfl⟩ := hcf'
  have h12 : InteractingSLE.Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : InteractingSLE.Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13
  have hPP := InteractingSLE.Wire.walkProperRegStatements_of_thm12_thm13 h12 h13 h12 h13
  have hNR := InteractingSLE.Theorem14.WalkPiece.rightWalkNegRealRegStatement_of_theorem13 hPP.1 h13
  filter_upwards [InteractingSLE.AuditFix.frontierBridge_holds (dual K) (dual_pos hK)
      (dual_lt_four hK) b.value b.changes hb P h hgff _ _ hcf hζ E
      (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    contactOrder_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    noContinuum_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    hNR (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    wallOrder_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    ae_noArc (dual_pos hK) (dual_lt_four hK) hcf hζ,
    walks_in_range hK P b h X E hb hgff hcf hlife hE, hlife,
    InteractingSLE.Theorem14.SB.Lv.ae_continuousOn_of_isFlowLineDriver hfl]
    with ω hω hco hnc hneg hVO hGB hin hl hW
  obtain ⟨⟨⟨γR₀, hR1, hR2, hR3, hR4, hR0, hRr⟩, ⟨γL₀, hL1, hL2, hL3, hL4, hL0, hLr⟩⟩, -⟩ := hω
  refine ⟨⟨γR₀, γL₀, ?_, ?_, flowR ⟨hR1, hR2, hR3, hR4⟩ hR0, flowR ⟨hL1, hL2, hL3, hL4⟩ hL0⟩, ?_⟩
  · exact hRr.trans (walk_right _ _ _ _).symm
  · exact hLr.trans (walk_left _ _ _ _).symm
  intro γR γL hRr' hLr' hfR hfL
  have hRr : range γR = _ := hRr'.trans (walk_right _ _ _ _)
  have hLr : range γL = _ := hLr'.trans (walk_left _ _ _ _)
  have hγR := properCurve_of_flow hfR
  have hγL := properCurve_of_flow hfL
  have hR0 : γR 0 = 0 := hfR.2.2.1
  have hL0 : γL 0 = 0 := hfL.2.2.1
  have hco' := hco γR γL hRr hLr hfR hfL
  have hVO := hVO γR γL hRr hLr hfR hfL (X ω).η (hl.1 ▸ hl.2.1)
  have hWc : Continuous fun t => (X ω).W t := by
    have := hW.1
    rw [hl.1] at this
    simp only [ENNReal.coe_lt_top, Set.ofPred_true] at this
    exact continuousOn_univ.1 this
  obtain ⟨⟨hRK, hRside⟩, ⟨hLK, hLside⟩⟩ := hin
  rw [← hRr'] at hRK hRside
  rw [← hLr'] at hLK hLside
  have hnoSeg : ∀ a b : ℝ≥0, a < b → ¬ γR '' Icc a b ⊆ range γL := by
    intro a b' hab hsub
    have hS : γR '' Icc a b' ⊆ range γR ∩ range γL := fun z hz =>
      ⟨image_subset_range _ _ hz, hsub hz⟩
    rw [hRr, hLr] at hS
    have hsing := hnc _ hS (isPreconnected_Icc.image _ hγR.1.continuousOn)
    exact hab.ne (hγR.2.1 (hsing ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩ ⟨b', ⟨hab.le, le_rfl⟩, rfl⟩))
  have hdL : Disjoint (range γL) (InteractingSLE.rightSideOf (range γR)) := by
    rw [Set.disjoint_left]
    intro z hzL hzR
    exact (Set.eq_empty_iff_forall_notMem.1 hRside) z ⟨hLK hzL, hzR⟩
  have hdR : Disjoint (range γR) (InteractingSLE.leftSideOf (range γL)) := by
    rw [Set.disjoint_left]
    intro z hzR hzL
    exact (Set.eq_empty_iff_forall_notMem.1 hLside) z ⟨hRK hzR, hzL⟩
  have hneg' : ∀ x : ℝ, x < 0 → (x : ℂ) ∈ range γR → (x : ℂ) ∈ range γL :=
    InteractingSLE.Theorem14.GW3SidedProof.neg_real_mem_of_frontier hγR
      (InteractingSLE.Theorem14.GW3SidedProof.isClosed_range_of_isProperCurve hγL hL0) hRK hLside
      (by rw [hRr]; exact hneg)
  have hU : ∀ C ∈ betweenComponents (range γR) (range γL),
      GW3.HasOrientedUniformizer (range γR) (range γL) C := fun C hC =>
    InteractingSLE.Theorem14.GW3SidedProof.hasOrientedUniformizer_of_touching hγR hR0 hγL hL0 hdR hneg' hC
  have hshape : GW4Reg.WalkPocketShape γR γL :=
    InteractingSLE.Theorem14.PocketMirror.pocketShapeDetStatement γR γL hfR hfL hco' hnoSeg hdL hdR
      fun C hC => Or.inr (hU C hC)
  have hγ : IsGeneratingTrace (fun t => (X ω).W t) ⊤ (X ω).η := hl.1 ▸ hl.2.1
  have hB : GB11.IsGB11Barrier γR γL (X ω).η :=
    ⟨hfR, hfL, hco', hnoSeg, fun t ht =>
      InteractingSLE.Theorem14.GW4BarrierSelf.mem_barrierRegion_of_frontier hWc hW.2 hγ
        (InteractingSLE.Theorem14.GW3SidedProof.isClosed_range_of_isProperCurve hγR hR0)
        (InteractingSLE.Theorem14.GW3SidedProof.isClosed_range_of_isProperCurve hγL hL0)
        hRside hLside t ht, hVO.1, hVO.2⟩
  exact ⟨hWc, hW.2, hγ, hGB (X ω).η hγ, hB, hshape, hU⟩

end Context

end IGBlueprint.Lib.N15_1
