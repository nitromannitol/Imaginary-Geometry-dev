import IGBlueprint.Lib.N17_3FinWalls
import IGBlueprint.Lib.N17_1FinSplit
import IGBlueprint.Lib.N27_4FinFacts
import IGBlueprint.Lib.N6_5FinTurn
import IGBlueprint.Lib.ExtYuFlipLaw

/-!
# Node 17.3: the walks of a counterflow with two constant data

`first_line`: if the first word of a boundary walk is legal, the walk contains its first flow line, a full chord of
ordinary points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.N17_1Fin
open IGBlueprint.Lib.N5_3Fin (Good)
open QuantumZipper (chiC)

variable {K : ℝ}

/-- **The first piece of a boundary walk consists of ordinary points.** -/
theorem first_ord {κ θ : ℝ} {b : ℝ → ℝ} {J : Finset ℝ} {r : Bool} {D : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞}
    {η : ℝ≥0 → ℂ} (h0 : (D 0).1 0 = 0) (hW : ContinuousOn (D 0).1 {t | (t : ℝ≥0∞) ≤ (D 0).2})
    (hη : IsGeneratingTrace (D 0).1 (D 0).2 η) :
    η '' {t | (t : ℝ≥0∞) ≤ (D 0).2} ⊆ ExplState.ordinarySet κ b J (boundaryWalkSpec b J θ r) D := by
  have hspec : (boundaryWalkSpec b J θ r).2.2[0]? = some (Sum.inl (θ, ⊤)) := by
    simp [boundaryWalkSpec, List.replicate_succ]
  have hlen : 0 < (boundaryWalkSpec b J θ r).2.2.length := (List.getElem?_eq_some_iff.1 hspec).1
  have hi : Exist.StagedLaw.instrTime (boundaryWalkSpec b J θ r) 0 = ⊤ := by
    unfold Exist.StagedLaw.instrTime; rw [hspec]
  have e : ExplState.ordinarySet κ b J (boundaryWalkSpec b J θ r) D =
      ⋃ k ∈ Finset.range (boundaryWalkSpec b J θ r).2.2.length,
        Theorem14.GW2aCont.pieceTips κ b J (boundaryWalkSpec b J θ r) D k :=
    Theorem14.GW2aCont.iUnion_pieces_run _ _ _
  rw [e]
  intro z hz
  refine mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hlen, ?_⟩
  unfold Theorem14.GW2aCont.pieceTips
  have hne : (ExplState.run κ b J (boundaryWalkSpec b J θ r) D (0 + 1)).2.2.2.1 0 ≠ none := by
    rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
    exact Option.some_ne_none _
  rw [ite_eq_right hne]
  unfold Theorem14.GW2aMulti.stoppedDriver Theorem14.GW2aMulti.pieceStop
  rw [hi, top_inf_eq]
  show z ∈ (Chart.id.recenter 0).tipSet _ _
  rw [Theorem14.CounterflowRange.tipSet_stopped_eq (Theorem14.CounterflowRange.continuous_recenter_id_inv 0) hη hW h0]
  exact ⟨z, hz, by simp [Chart.recenter, Chart.id]⟩

/-- The angle of a boundary walk. -/
def ang (s : Side) : ℝ := -s.sign * Real.pi / 2

theorem flow_dual (hK : narrow K) : flowing (dual K) :=
  ⟨dual_pos' (by linarith [hK.1]), N15_1.dual_lt_four hK.1⟩

/-- The chord of a line from `0`. -/
def lineOf {Ω : Type} (Γ : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ω : Ω) : Curve :=
  completedTrace (fun t => Γ ω t - ((0 : ℝ) : ℂ)) (ζ ω)

variable {b : Steps} {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

/-- **The first line of a walk.** -/
theorem first_line (hK : narrow K) (F : N17_1Fin.Frame K b w P h X E) (s : Side)
    (hl : (b.word (dual K) 0 (ang s)).legal) :
    ∃ (Γ : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      IsFlowLine (dual K) b.value b.changes 0 (ang s) P h Γ ζ ∧
      ∀ᵐ ω ∂P, Good (lineOf Γ ζ ω) ∧ (lineOf Γ ζ ω).finiteTrace ⊆ ordOf (dual K) b E s ω ∧
        (lineOf Γ ζ ω).finiteTrace ⊆ boundaryWalkSet (dual K) b E s ω := by
  have hk := flow_dual hK
  set spec := boundaryWalkSpec b.value b.changes (ang s) (decide (s = .right)) with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 := by
    refine Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ?_ _
    unfold ang
    constructor <;> cases s <;> simp [Side.sign] <;> linarith [Real.pi_pos]
  have hF : IsFlowLineDriver (dual K) b.value b.changes (ang s) P h
      (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hk.1 F.valid F.gff (F.hist spec hprog).1 rfl (t := ⊤)
      (rest := (spec.2.2).tail) ?_
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  have hγ := Theorem14.GW2aSingle.ae_chosenTrace InteractingSLE.Wire.T14Asm7.h13 hk.1 hF
  set Γ := Theorem14.GW2aSingle.chosenTrace (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) with hΓ
  have hline : IsFlowLine (dual K) b.value b.changes 0 (ang s) P h Γ (fun ω => (E spec 0 ω).2) := by
    obtain ⟨h₁, 𝓕, VL, VR, B, h2, hC⟩ := hF
    refine ⟨h₁, 𝓕, _, VL, VR, B, h2, hC, ?_⟩
    filter_upwards [hγ] with ω hω
    simpa using hω.1
  refine ⟨Γ, _, hline, ?_⟩
  filter_upwards [hγ, N27_4Fin.ae_full hk F.valid F.gff hl hline, Supp8.GB6.ae_driver_zero_continuousOn hF,
    N5_2.ae_continuousOn hline, N5_2.ae_transient hk.1 hl.1 hline] with ω h1 ⟨h2, _, h3⟩ h4 h5 h6
  have hWc : ContinuousOn (E spec 0 ω).1 {t | (t : ℝ≥0∞) ≤ (E spec 0 ω).2} := by
    have hc := h4.2
    rw [h2] at hc ⊢
    simp only [ENNReal.coe_lt_top, ofPred_true] at hc
    exact hc.mono (subset_univ _)
  have hsub : (lineOf Γ (fun ω => (E spec 0 ω).2) ω).finiteTrace ⊆
      Γ ω '' {t | (t : ℝ≥0∞) ≤ (E spec 0 ω).2} := by
    intro z hz
    have hr : N5_2.Regular (fun t => Γ ω t - ((0 : ℝ) : ℂ)) ⊤ := by
      refine ⟨?_, fun h => ?_⟩
      · have := h5
        rw [h2] at this
        exact this.sub continuousOn_const
      · have := h6 h2
        refine this.congr fun t => ?_
        simp
    obtain ⟨u, hu, he⟩ := (show pt z ∈ (lineOf Γ (fun ω => (E spec 0 ω).2) ω).trace from hz)
    unfold lineOf at he
    simp only [h2] at he ⊢
    rcases hu.2.lt_or_eq with h7 | rfl
    · obtain ⟨v, -, -, e⟩ := N5_2.ct_run_lt hr hu.1 h7
      rw [e] at he
      have h8 := OnePoint.coe_injective he
      exact ⟨_, show _ ≤ (⊤ : ℝ≥0∞) from le_top, by simpa using h8⟩
    · rw [N5_2.ct_run_one hr] at he
      exact absurd he.symm (OnePoint.coe_ne_infty _)
  exact ⟨h3, hsub.trans (first_ord (D := fun j => E spec j ω) h4.1 hWc h1.1),
    hsub.trans (first_tips (D := fun j => E spec j ω) h4.1 hWc h1.1)⟩

end IGBlueprint.Lib.N17_3Fin
