import IGBlueprint.Lib.N6_3CondLine
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N21_2FieldSequence
import InteractingSLE.Spec.Sec5.CfRegQ

/-!
# Node 6.3: the merger coupling on the paired law

IG.tex 2398-2410 couples the line `A` from `0` with the line `B` from `y` of one field. Here the
coupling lives on the paired law of the word at `0` itself: `Ω = Curve × HField` with
`P = paired k (b.word k 0 0)` and field `Prod.snd`. Then:

* `gff_paired_zero`: the field coordinate is the GFF with the boundary data of `b`;
* `ae_identify`: the boundary lines from `0` and from `y` are, almost surely, the curve coordinate
  and the second line `secondLine` of the field coordinate moved back to `y`;
* `ae_condKernel_of_ae`: an almost sure property of a pair passes to almost every conditional
  kernel (disintegration), with no measurability of the property.

So an almost sure statement about the two boundary lines (such as the merger after a contact,
`N6_3MergeAfter.ae_trace_after_merge`) holds for almost every curve `c` and almost every field
of the conditional kernel at `c`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N6_3PairedCoupling
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N6_3CondLine

/-- **Almost sure properties pass to the conditional kernels.** -/
theorem ae_condKernel_of_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {P : Measure (X × Y)} [IsFiniteMeasure P]
    {p : X × Y → Prop} (h : ∀ᵐ z ∂P, p z) :
    ∀ᵐ c ∂P.fst, ∀ᵐ H ∂P.condKernel c, p (c, H) := by
  rw [← P.disintegrate P.condKernel] at h
  exact Measure.ae_ae_of_ae_compProd h

/-- Recentring a field at `0` with height `0` does nothing. -/
theorem recenter_zero (k : ℝ) (H : HField) :
    pullAdd hWin (fun z : ℂ => z + ((0 : ℝ) : ℂ)) (fun _ => (0 : ℝ) * QuantumZipper.chiC k) H = H := by
  have e1 : (fun z : ℂ => z + ((0 : ℝ) : ℂ)) = fun z => z := by
    funext z
    simp
  have e2 : (fun _ : ℂ => (0 : ℝ) * QuantumZipper.chiC k) = fun _ => 0 := by
    funext z
    simp
  rw [e1, e2, N4_6.pullAdd_id le_rfl (fun _ => 0) (fun _ => rfl) H, N21_2.restrictField_self]

/-- **The field coordinate of the paired law at `0` is the GFF of `b`.** -/
theorem gff_paired_zero {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {h₀ : Ω₀ → HField}
    (hh₀ : InteractingSLE.IsGFFWithBoundaryData P₀ h₀ b.value b.changes) :
    InteractingSLE.IsGFFWithBoundaryData (paired k (b.word k 0 0)) Prod.snd b.value b.changes := by
  have hl := (law_recentered_field hk hb hh₀ 0 0).2
  have e : (fun ω => pullAdd hWin (fun z : ℂ => z + ((0 : ℝ) : ℂ))
      (fun _ => (0 : ℝ) * QuantumZipper.chiC k) (h₀ ω)) = h₀ := by
    funext ω
    exact recenter_zero k (h₀ ω)
  rw [e] at hl
  refine InteractingSLE.Sec5.CfRegQ.isGFFWithBoundaryData_of_map_eq hh₀ measurable_snd ?_
  rw [hl, N4_1.paired_snd' hk.1 (word_ordered b k 0 0)]

/-- **The two boundary lines on the paired law.** On `paired k (b.word k 0 0)`, the boundary line
from `0` is almost surely the curve coordinate, and the boundary line from `y` is almost surely
the second line of the field coordinate, moved to `y`. -/
theorem ae_identify {k : ℝ} (hk : flowing k) {b : Steps} {y : ℝ}
    {A B : Curve × HField → Curve}
    (hA : BoundaryLine k b 0 0 (paired k (b.word k 0 0)) Prod.snd A)
    (hB : BoundaryLine k b y 0 (paired k (b.word k 0 0)) Prod.snd B)
    [IsProbabilityMeasure (paired k (b.word k 0 0))] :
    ∀ᵐ p ∂paired k (b.word k 0 0), A p = p.1 ∧
      B p = (secondLine k (b.word k y 0) y p.2).map (translate (y : ℂ)) := by
  set P := paired k (b.word k 0 0) with hP
  obtain ⟨HA, hTA, hPA⟩ := pathOf_boundary_all hk.1 hA
  obtain ⟨HB, hTB, hPB⟩ := pathOf_boundary_all hk.1 hB
  have hHA (p : Curve × HField) : HA p = p.2 := by
    rw [translate_eq_pullAdd (hTA p), recenter_zero]
  have hHB (p : Curve × HField) :
      HB p = pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) p.2 := by
    rw [translate_eq_pullAdd (hTB p)]
    congr 1
    funext z
    simp
  have hGA : ∀ᵐ p ∂P, graphPath k (b.word k 0 0) (HA p) = (A p).map (translate (-((0 : ℝ) : ℂ))) := by
    have hG := (N5_4.fieldGraph_graphPath hk.1 (word_ordered b k 0 0)).2
    rw [← hPA.2] at hG
    exact ae_of_ae_map hPA.1 hG
  have hGB : ∀ᵐ p ∂P, graphPath k (b.word k y 0) (HB p) = (B p).map (translate (-(y : ℂ))) := by
    have hG := (N5_4.fieldGraph_graphPath hk.1 (word_ordered b k y 0)).2
    rw [← hPB.2] at hG
    exact ae_of_ae_map hPB.1 hG
  have hG0 : ∀ᵐ p ∂P, graphPath k (b.word k 0 0) p.2 = p.1 :=
    (N5_4.fieldGraph_graphPath hk.1 (word_ordered b k 0 0)).2
  filter_upwards [hGA, hGB, hG0] with p h1 h2 h3
  refine ⟨?_, ?_⟩
  · rw [← N7_1L.map_translate_zero (A p), ← h1, hHA p, h3]
  · have hc : translate (y : ℂ) ∘ translate (-(y : ℂ)) = id := by
      funext q
      rcases q with _ | z
      · rfl
      · show OnePoint.map (fun z => z + (y : ℂ)) (OnePoint.map (fun z => z + -(y : ℂ)) (z : Sph)) = (z : Sph)
        rw [OnePoint.map_some, OnePoint.map_some]
        congr 1
        ring
    rw [secondLine, ← hHB p, h2, N61_1.map_comp_curve (N5_2.continuous_translate _)
      (N5_2.continuous_translate _), hc, N61_1.map_id_curve]

end IGBlueprint.Lib.N6_3PairedCoupling
