import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_SelectLabels
import IGBlueprint.Lib.N1_1Cond

/-! Node 27.1, piece 13l: the labels are a measurable function of the receiver ray, on the actual
experiment and on the resampled one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

namespace Items
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ}
  {R : Kernel Rc (Input d.b)}

-- 13l
theorem selectSlice (hv : d.valid k)
    (hR : IsMarkovKernel R) (hG : Given d.P d.rc d.raw R)
    {E : Set Rc} (hE : MeasurableSet E)
    (he : ∀ᵐ x ∂d.P, d.rc x ∈ E ↔ d.eligible k x) :
    ∃ jf : Ray → ℕ → ℕ, (∀ n, Measurable fun v => jf v n) ∧
      (∀ v n, jf v n ≠ 0) ∧ (∀ v, Function.Injective (jf v)) ∧
      (∀ᵐ x ∂d.P, d.eligible k x → jf (d.γ x 0) = d.i x) ∧
      ∀ᵐ r ∂d.P.map d.rc, r ∈ E → r.2.2.1 < r.1.1 ∧
        ∀ᵐ x ∂R r, jf x.2 = r.2.2.2 := by
  have : IsProbabilityMeasure d.P := hv.1.2.2.1
  set V := around d.b.U (d.z 0) with hV
  have hc : ∀ᵐ x ∂d.P, ∀ m, d.γ x 0 m ∈ N20_0.planeCont := by
    filter_upwards [(LabelRegular hv.1 0).1] with x hx m
    exact (hx m).1
  obtain ⟨jf, hj, h0, hinj, hsel⟩ :=
    SelectLabels (V := V) (X := fun x => d.γ x 0) hc hv.2.1 hv.2.2 d.z
  have hact : ∀ᵐ x ∂d.P, d.eligible k x → jf (d.γ x 0) = d.i x := by
    filter_upwards [hsel] with x hx hel
    exact hx hel.2.2.2.1 hel.2.2.2.2.1
  refine ⟨jf, hj, h0, hinj, hact, ?_⟩
  set S : Set (Rc × Input d.b) :=
    {z | z.1 ∈ E → z.1.2.2.1 < z.1.1.1 ∧ jf z.2.2 = z.1.2.2.2} with hSdef
  have hS : MeasurableSet S := by
    have hjm : Measurable fun z : Rc × Input d.b => jf z.2.2 :=
      (Measurable.of_eval (f := jf) hj).comp (measurable_snd.comp measurable_snd)
    have h1 : MeasurableSet {z : Rc × Input d.b | z.1.2.2.1 < z.1.1.1} :=
      measurableSet_lt
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
    have h2 : MeasurableSet {z : Rc × Input d.b | jf z.2.2 = z.1.2.2.2} :=
      measurableSet_eq_fun hjm
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
    have h3 : S = (Prod.fst ⁻¹' E)ᶜ ∪ ({z | z.1.2.2.1 < z.1.1.1} ∩ {z | jf z.2.2 = z.1.2.2.2}) := by
      ext z
      simp only [hSdef, mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, mem_inter_iff]
      exact imp_iff_not_or
    rw [h3]
    exact (measurable_fst hE).compl.union (h1.inter h2)
  have hx : ∀ᵐ x ∂d.P, (d.rc x, d.raw x) ∈ S := by
    filter_upwards [he, hact] with x hx hsx hmem
    have hel := hx.1 hmem
    exact ⟨hel.1, hsx hel⟩
  have hm : AEMeasurable (fun x => (d.rc x, d.raw x)) d.P := hG.1.prodMk hG.2.1
  have hx' : ∀ᵐ z ∂d.P.map (fun x => (d.rc x, d.raw x)), z ∈ S := (ae_map_iff hm hS).2 hx
  have : Nonempty (Input d.b) := by
    obtain ⟨x⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure d.P
    exact ⟨d.raw x⟩
  obtain ⟨κ, _, hκR, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  rw [hlaw] at hx'
  filter_upwards [Measure.ae_ae_of_ae_compProd hx', hκR] with r hr hrR hmem
  rw [hrR] at hr
  have : IsProbabilityMeasure (R r) := hR.isProbabilityMeasure r
  obtain ⟨y, hy⟩ := hr.exists
  refine ⟨(hy hmem).1, ?_⟩
  filter_upwards [hr] with z hz
  exact (hz hmem).2

end Versions
end Items
end IGBlueprint.Lib.N27_1.Q025
