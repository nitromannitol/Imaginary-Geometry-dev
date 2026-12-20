import IGBlueprint.Lib.N15_1Diag
import InteractingSLE.Frozen.Spec.IsCenteredCounterflowDriver_componentKernels
import InteractingSLE.Spec.Supplement.GW2ConeData

/-! A relative traversal of an infinite-lifetime component is transient and
avoids its launch after time zero. This uses no restrictions on the
boundary values of the component beyond the sealed component theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N15_1
open IGBlueprint InteractingSLE InteractingSLE.Theorem14

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem relative_facts {κ : ℝ} (hk : 0 < κ) (hk4 : κ < 4)
    {b : ℝ → ℝ} {J : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b J)
    {h : Ω → HField} (hh : IsGFFWithBoundaryData P h b J)
    {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hw : IsCenteredCounterflowDriver κ P h W ζ)
    (hl : ∀ᵐ ω ∂P, ζ ω = ⊤) :
    ∀ᵐ ω ∂P, (Continuous (fun t => W t ω) ∧ W 0 ω = 0) ∧
      (∃ γ : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) ⊤ γ ∧
        Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
      ∀ γ : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) ⊤ γ → ∀ t : ℝ≥0, 0 < t → γ t ≠ 0 := by
  have h13 : Exist.Theorem13Statement.{0} := Wire.T14Asm7.h13
  have hnr := Wire.counterflowNoReturnStatement_of_theorem13 h13 κ hk hk4 b J hb P h hh W ζ hw hl
  obtain ⟨_, _, _, 𝓕, VL, VR, B, _, hC⟩ := GW2Cone.isFlowLineDriver_counterflowData hk hb hh hw
  have htr : LP.HasTransientGeneratingTrace P W ζ :=
    Wire.completeForceWord_of_theorem13 h13 (div_pos (by norm_num) hk : 0 < 16 / κ) _ _
      (Theorem15.isOrderedForceWord_flowLine _ _ _) P 𝓕 W VL VR B ζ hC.1
  filter_upwards [htr, hl, hnr, hC.1.2.2.2.2] with ω ⟨γ,hγ,ht⟩ hz hn hpath
  have hc : Continuous fun t => W t ω := by
    have := hpath.2.2.2.1
    rw [hz] at this
    simp only [ENNReal.coe_lt_top, Set.ofPred_true] at this
    exact continuousOn_univ.1 this
  rw [hz] at hγ
  exact ⟨⟨hc,hpath.1⟩,⟨γ,hγ,ht hz⟩,hn⟩

variable [StandardBorelSpace Ω]

@[instance_reducible] def walksPast (k : ℝ) (b : Steps) (E : History Ω) : MeasurableSpace Ω :=
  let wR := boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true
  let wL := boundaryWalkSpec b.value b.changes (Real.pi / 2) false
  pastSigma k b.value b.changes wR (E wR) wR.2.2.length ⊔
    pastSigma k b.value b.changes wL (E wL) wL.2.2.length

theorem fixed_walks {k : ℝ} {b : Steps} {h : Ω → HField} {E : History Ω}
    (hE : IGHistories k b P h E) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (walksPast k b E) ω₀,
      boundaryWalkSet k b E .right ω = boundaryWalkSet k b E .right ω₀ ∧
      boundaryWalkSet k b E .left ω = boundaryWalkSet k b E .left ω₀ := by
  let wR := boundaryWalkSpec b.value b.changes (-(Real.pi / 2)) true
  let wL := boundaryWalkSpec b.value b.changes (Real.pi / 2) false
  have hpR : IsBoundaryContinuedProgram wR.2.2 :=
    isBoundaryContinuedProgram_boundaryWalkSpec _ _ (θ := -(Real.pi / 2))
      ⟨le_rfl,by linarith [Real.pi_pos]⟩ true
  have hpL : IsBoundaryContinuedProgram wL.2.2 :=
    isBoundaryContinuedProgram_boundaryWalkSpec _ _ (θ := Real.pi / 2)
      ⟨by linarith [Real.pi_pos],le_rfl⟩ false
  have hm : walksPast k b E ≤ mΩ :=
    sup_le ((hE wR hpR).1.2.1 _) ((hE wL hpL).1.2.1 _)
  filter_upwards [GW4Reg.ae_ae_physSet_eq (hE wR hpR).2 hm le_sup_left,
    GW4Reg.ae_ae_physSet_eq (hE wL hpL).2 hm le_sup_right] with ω₀ hR hL
  filter_upwards [hR,hL] with ω hr hl
  rw [walk_right,walk_right,walk_left,walk_left]
  exact ⟨hr,hl⟩

end IGBlueprint.Lib.N15_1
