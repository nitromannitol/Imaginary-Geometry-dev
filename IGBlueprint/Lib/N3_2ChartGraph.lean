import IGBlueprint.Lib.N3_2Free
import IGBlueprint.Lib.N1_2Chart
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Borel tests for a chart on the compactified closed half-plane. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- A universal open condition on a sigma-compact space is Borel in the parameter. -/
theorem all_open {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] {p : X → Y → Prop}
    (ho : IsOpen {z : X × Y | p z.1 z.2}) : MeasurableSet {x | ∀ y, p x y} := by
  have he : {x | ∀ y, p x y} = ⋂ n : ℕ, {x | ∀ y : compactCovering Y n, p x y} := by
    ext x
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · exact fun h _ y => h y
    · intro h y
      obtain ⟨n,hy⟩ := exists_mem_compactCovering y
      exact h n ⟨y,hy⟩
  rw [he]
  refine MeasurableSet.iInter fun n => ?_
  let K := compactCovering Y n
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_compactCovering _ _)
  have hK : IsOpen {z : X × K | p z.1 z.2} :=
    ho.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hm := (isClosedMap_fst_of_compactSpace _ hK.isClosed_compl).isOpen_compl.measurableSet
  convert hm using 1
  ext x
  simp [Set.mem_image,K]

theorem all_closed {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {p : X → Y → Prop}
    (hc : ∀ y, IsClosed {x | p x y}) : MeasurableSet {x | ∀ y, p x y} := by
  rw [show {x | ∀ y, p x y} = ⋂ y, {x | p x y} by ext; simp]
  exact (isClosed_iInter hc).measurableSet

theorem closed_hits {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z] {f : X → Y → Z} {g : X → Z}
    (hf : Continuous (fun a : X × Y => f a.1 a.2)) (hg : Continuous g) :
    IsClosed {x | g x ∈ range (f x)} := by
  have h := isClosedMap_fst_of_compactSpace _ (isClosed_eq hf (hg.comp continuous_fst))
  convert h using 1
  ext x
  simp [mem_range,mem_image]

abbrev BankDomain := ↥(closure half)
abbrev BankMap := C(BankDomain,Sph)
abbrev UpperMap := C(↥H,ℂ)

def upperVal (f : UpperMap) (z : ℂ) : ℂ := if h : z ∈ H then f ⟨z,h⟩ else 0

theorem upper_on (f : UpperMap) (z : H) : upperVal f z = f z := dif_pos z.2

theorem analytic_closed : IsClosed {f : UpperMap | DifferentiableOn ℂ (upperVal f) H} := by
  letI : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace
  apply isClosed_of_closure_subset
  intro f h
  let S := {g : UpperMap | DifferentiableOn ℂ (upperVal g) H}
  haveI : (𝓝[S] f).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h
  have ht : TendstoLocallyUniformlyOn upperVal (upperVal f) (𝓝[S] f) H := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    simp only [Function.comp_def,upper_on]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      (show Tendsto id (𝓝[S] f) (𝓝 f) from tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ht.differentiableOn eventually_mem_nhdsWithin N1_1.isOpen_H

theorem bankMap_injective : MeasurableSet {f : BankMap | Function.Injective f} := by
  let W := {p : BankDomain × BankDomain | p.1 ≠ p.2}
  have ho : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  letI : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : LocallyCompactSpace W := ho.locallyCompactSpace
  have he : {f : BankMap | Function.Injective f} =
      {f : BankMap | ∀ p : W, f p.val.1 ≠ f p.val.2} := by
    ext f
    exact ⟨fun h p => h.ne p.2,fun h x y e => Classical.byContradiction fun hne => h ⟨(x,y),hne⟩ e⟩
  rw [he]
  exact all_open (isOpen_ne_fun (by fun_prop) (by fun_prop))

end IGBlueprint.Lib.N3_2
