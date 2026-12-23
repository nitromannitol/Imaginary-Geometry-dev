import IGBlueprint.Lib.N11_1FinAsmB
import IGBlueprint.Lib.CurveMapCongr

/-! # Node 11.1: the frozen statement from the nine remaining ones -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinDefs

open IGBlueprint IGBlueprint.Lib.N11_1FinGeo IGBlueprint.Lib.N11_1FinCov IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinAff

variable {n N : ℕ} {B δ : ℝ}

theorem common_half {P : Partition n} (h : P.valid N B δ) : P.common ⊆ half := by
  obtain ⟨z, -, e⟩ := h.2.2.2.2.2.1
  rw [e]
  exact (connectedComponentIn_subset _ _).trans diff_subset

theorem cm_eq {P : Partition n} (h : P.valid N B δ) : fc P.d '' {z | pt z ∈ P.common} =
    value '' ((P.d.f ∘ P.core) '' half) := by
  ext w
  constructor
  · rintro ⟨z, ⟨p, hp, hz⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by show value (P.d.f (P.core p)) = _; rw [hz]; rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have h1 : P.core p ∈ half := common_half h (mem_image_of_mem _ hp)
    obtain ⟨z, -, hz⟩ := h1
    refine ⟨z, ?_, ?_⟩
    · show pt z ∈ P.common
      rw [hz]; exact mem_image_of_mem _ hp
    · show value (P.d.f (pt z)) = _
      rw [hz]; rfl

theorem place_box {z : ℂ} (hz : z ∈ box (Ioo (-(7 / 2)) (7 / 2)) 0 1) : z ∈ box J 0 1 :=
  ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩

theorem cm_H {P : Partition n} (h : P.valid N B δ) : cm P ⊆ IGBlueprint.H := by
  rintro w (⟨z, hz, rfl⟩ | hw)
  · obtain ⟨y, hy, e⟩ := common_half h hz
    exact (fc_pt h.1 (by rw [← pt_inj e]; exact hy)).2
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hw
    exact dm_H h.1 (gf_mem h i (place_box hz))

theorem vis_empty {P : Partition n} (h : P.valid N B δ) {R : ℝ} {c : Curve}
    (hd : Disjoint c.trace (P.nearby R)) : vis P R c = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi => hi ?_
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hc
  have h1 := connectedComponentIn_subset _ _ hz
  refine disjoint_left.1 hd hc (zo_nearby (fun h0 => ?_) h1.2)
  have := cm_H h h1.1
  rw [h0] at this
  exact lt_irrefl (0 : ℝ) this

variable {k : ℝ} {C E : Comparison n}

theorem af_triangle {X : Type*} [MeasurableSpace X] {P P' Q Q' : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {η : ℝ}
    (h1 : 1 - η ≤ af P P') (h2 : 1 - η ≤ af Q Q') :
    |af P Q - af P' Q'| ≤ 2 * √(2 * η) := by
  have a1 := af_close P P' Q
  have a2 := af_close Q Q' P'
  rw [af_comm Q P', af_comm Q' P'] at a2
  have b1 : √(2 * (1 - af P P')) ≤ √(2 * η) := Real.sqrt_le_sqrt (by linarith)
  have b2 : √(2 * (1 - af Q Q')) ≤ √(2 * η) := Real.sqrt_le_sqrt (by linarith)
  have := abs_sub_le (af P Q) (af P' Q) (af P' Q')
  linarith

end IGBlueprint.Lib.N11_1FinDefs
