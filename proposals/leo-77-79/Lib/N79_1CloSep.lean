import IGBlueprint.Lib.N50_2FinTmc
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.CurveBorel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Node 79.1, `CutLocal`: the measure theory

`read_off`: an event which, off a null set, does not change when the observation `π` does not change, is almost surely an event of `π`
(Lusin separation of the two images). `meas_free`: that a fixed compact set stays in the component of the pole off a curve is a Borel event of curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib

attribute [-instance] curveTopology

theorem read_off {Ω Y : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} {π : Ω → Y} (hπ : Measurable π) {G : Set Ω} (hG : NullMeasurableSet G P) {R : Ω → Prop} (hR : ∀ᵐ x ∂P, R x)
    (h : ∀ x y, R x → R y → π x = π y → x ∈ G → y ∈ G) :
    ∃ S : Set Y, MeasurableSet S ∧ ∀ᵐ x ∂P, x ∈ π ⁻¹' S ↔ x ∈ G := by
  obtain ⟨G', hG', e⟩ := hG
  set N := (toMeasurable P {x | ¬ (R x ∧ (x ∈ G ↔ x ∈ G'))})ᶜ with hN
  have hNm : MeasurableSet N := (measurableSet_toMeasurable _ _).compl
  have hN1 : ∀ x ∈ N, R x ∧ (x ∈ G ↔ x ∈ G') := fun x hx => not_not.1 fun hn => hx (subset_toMeasurable _ _ hn)
  have hN0 : ∀ᵐ x ∂P, x ∈ N := by
    have h1 : ∀ᵐ x ∂P, R x ∧ (x ∈ G ↔ x ∈ G') := hR.and e.mem_iff
    refine ae_iff.2 ?_
    have : {x | ¬ x ∈ N} = toMeasurable P {x | ¬ (R x ∧ (x ∈ G ↔ x ∈ G'))} := by
      ext x; simp [hN]
    rw [this, measure_toMeasurable]
    exact ae_iff.1 h1
  obtain ⟨S, h1, h2, hS⟩ : MeasurablySeparable (π '' (N ∩ G')) (π '' (N \ G')) := by
    obtain ⟨tΩ, hb, hp⟩ := StandardBorelSpace.polish (α := Ω)
    obtain ⟨tY, hbY, hpY⟩ := StandardBorelSpace.polish (α := Y)
    let _ := tΩ
    let _ := tY
    refine ((hNm.inter hG').analyticSet_image hπ).measurablySeparable ((hNm.diff hG').analyticSet_image hπ) ?_
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨y, ⟨hy, hy'⟩, hxy⟩
    exact hy' ((hN1 y hy).2.1 (h x y (hN1 x hx).1 (hN1 y hy).1 hxy.symm ((hN1 x hx).2.2 hx')))
  refine ⟨S, hS, hN0.mono fun x hx => ⟨fun hs => ?_, fun hg => h1 ⟨x, ⟨hx, (hN1 x hx).2.1 hg⟩, rfl⟩⟩⟩
  by_contra hg
  exact Set.disjoint_left.1 h2 ⟨x, ⟨hx, fun h' => hg ((hN1 x hx).2.2 h')⟩, rfl⟩ hs

/-! ### The fill of a curve -/

/-- The curves which leave a compact set in the component of the pole are an open set. -/
theorem isOpen_free {C : Set Sph} (hC : IsCompact C) : IsOpen {c : Curve | C ⊆ connectedComponentIn c.traceᶜ pole} := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp
  refine isOpen_iff_mem_nhds.2 fun c hc => ?_
  have hO : IsOpen (connectedComponentIn c.traceᶜ pole) := (N4_1.isCompact_trace c).isClosed.isOpen_compl.connectedComponentIn
  have hp : pole ∈ c.traceᶜ := connectedComponentIn_nonempty_iff.1 ⟨q₀, hc hq₀⟩
  choose! L l1 l2 l3 l4 l5 using fun q (hq : q ∈ C) =>
    N50_2Fin.ex_cpt hO isPreconnected_connectedComponentIn (mem_connectedComponentIn hp) (hc hq)
  obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover L l5
  have hcl : ∀ q ∈ t, IsClosed (L q) := fun q hq => (l1 q (ht q hq)).isClosed
  have h1 : ∀ᶠ d in 𝓝 c, ∀ q ∈ t, d.trace ⊆ (L q)ᶜ := (Filter.eventually_all_finset t).2 fun q hq =>
    (IGBlueprint.Lib.N7_4.isOpen_traceIn (hcl q hq).isOpen_compl).mem_nhds fun z hz hz' =>
      connectedComponentIn_subset _ _ (l4 q (ht q hq) hz') hz
  filter_upwards [h1] with d hd x hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hcov hx)
  exact (l2 q (ht q hq)).subset_connectedComponentIn (l3 q (ht q hq)) (fun w hw hw' => hd q hq hw' hw) hxq

theorem meas_free {C : Set Sph} (hC : IsCompact C) : MeasurableSet {c : Curve | C ⊆ connectedComponentIn c.traceᶜ pole} :=
  (isOpen_free hC).measurableSet

end IGBlueprint.Lib.N79_1Clo
