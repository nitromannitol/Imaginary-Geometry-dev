import IGBlueprint.Lib.N29_8PlaneFix
import IGBlueprint.Lib.N29_8PlaneCode
import IGBlueprint.Lib.N29_8PlaneMeas

/-!
# Node 29.8, from the plane to the fibres: from the fibres back to all lenses at once

`back`: a null measurable set is almost surely missed at the points whose fibre is null. `all_lenses`: the graph
statement for every lens almost surely in almost every fibre gives, almost surely, the graph statement for all lenses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_7Fin

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem ae_fst {ν : Measure X} [SFinite ν] {κ : Kernel X Y} [IsMarkovKernel κ] {q : X → Prop} (h : ∀ᵐ a ∂ν, q a) :
    ∀ᵐ z ∂(ν ⊗ₘ κ), q z.1 := by
  have h1 : (ν ⊗ₘ κ).map Prod.fst = ν := Measure.fst_compProd ν κ
  rw [← h1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- **A null measurable set is almost surely missed at the points whose fibre is null.** -/
theorem back {ν : Measure X} [SFinite ν] {κ : Kernel X Y} [IsMarkovKernel κ] {N : Set (X × Y)}
    (hN : NullMeasurableSet N (ν ⊗ₘ κ)) : ∀ᵐ z ∂(ν ⊗ₘ κ), κ z.1 {y | (z.1, y) ∈ N} = 0 → z ∉ N := by
  obtain ⟨t, hNt, ht, hae⟩ := hN.exists_measurable_superset_ae_eq
  have hf : Measurable fun a => κ a (Prod.mk a ⁻¹' t) := Kernel.measurable_kernel_prodMk_left ht
  set M : Set (X × Y) := t ∩ Prod.fst ⁻¹' {a | κ a (Prod.mk a ⁻¹' t) = 0} with hM
  have hMm : MeasurableSet M := ht.inter (measurable_fst (hf (measurableSet_singleton 0)))
  have hM0 : (ν ⊗ₘ κ) M = 0 := by
    rw [Measure.compProd_apply hMm]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun a => ?_)
    show κ a (Prod.mk a ⁻¹' M) = 0
    by_cases h : κ a (Prod.mk a ⁻¹' t) = 0
    · exact measure_mono_null (fun y hy => hy.1) h
    · have h1 : Prod.mk a ⁻¹' M = ∅ := by
        ext y; exact ⟨fun hy => h hy.2, fun hy => hy.elim⟩
      rw [h1, measure_empty]
  have h1 : ∀ᵐ a ∂ν, ∀ᵐ y ∂κ a, (a, y) ∈ t → (a, y) ∈ N :=
    Measure.ae_ae_of_ae_compProd (p := fun z => z ∈ t → z ∈ N) (hae.mono fun z hz h => by
      have h2 : (z ∈ t) = (z ∈ N) := hz
      exact h2 ▸ h)
  filter_upwards [ae_fst h1, measure_eq_zero_iff_ae_notMem.1 hM0] with z h2 h3 h4 h5
  refine h3 ⟨hNt h5, ?_⟩
  show κ z.1 (Prod.mk z.1 ⁻¹' t) = 0
  have h6 : ∀ᵐ y ∂κ z.1, (z.1, y) ∉ N := measure_eq_zero_iff_ae_notMem.1 h4
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h2, h6] with y h7 h8 h9
  exact h8 (h7 h9)

/-- **All lenses at once.** `G` is a measurable map from fields to curves. -/
theorem all_lenses (hcode : HasCode) {p : Seed} {θ φ : ℝ} {G : HField → Curve} (hG : Measurable G) {ν : Measure RayPath}
    [IsFiniteMeasure ν] {κ : Kernel RayPath Fib} [IsMarkovKernel κ]
    (h : ∀ᵐ a ∂ν, Clean (rayDecode a) ∧ (∀ᵐ y ∂κ a, N29_8Geo.Pair p θ φ (rayDecode a) (rayDecode y.1)) ∧
      ∀ l : Lens, l.based p θ (rayDecode a).sequence → l.scaled →
        ∀ᵐ y ∂κ a, l.transit p φ (rayDecode y.1).sequence = G (l.field p φ y.2.1)) :
    ∀ᵐ z ∂(ν ⊗ₘ κ), N29_8Geo.Pair p θ φ (rayDecode z.1) (rayDecode z.2.1) →
      ∀ l : Lens, l.based p θ (rayDecode z.1).sequence → l.scaled →
        l.transit p φ (rayDecode z.2.1).sequence = G (l.field p φ z.2.2.1) := by
  have h1 : ∀ᵐ z ∂(ν ⊗ₘ κ), ∀ (n j : ℕ) (k : ℤ), κ z.1 {y | (z.1, y) ∈ bad p φ G n j k} = 0 → z ∉ bad p φ G n j k :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun k => back (badNull p φ G hG n j k _)
  filter_upwards [ae_fst h, h1] with z h2 h3 hP l hl hs
  obtain ⟨hc, hpair, hfib⟩ := h2
  obtain ⟨n, j, k, hk⟩ := exists_key hc hl.1 hs
  have h4 : κ z.1 {y | (z.1, y) ∈ bad p φ G n j k} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hpair, hfib l hl hs] with y h5 h6
    rintro ⟨c, h7, h8⟩
    obtain ⟨h9, h10⟩ := rel_unique hc h5 hl.1 hs hk h7
    exact h8 (h9.trans (h6.trans (congrArg G (h10 _).symm)))
  obtain ⟨c, hcR⟩ := hcode p θ φ z.1 z.2.1 l n j k hc hP hl.1 hs hk
  obtain ⟨h9, h10⟩ := rel_unique hc hP hl.1 hs hk hcR
  by_contra hcon
  exact h3 n j k h4 ⟨c, hcR, fun h11 => hcon (h9.symm.trans (h11.trans (congrArg G (h10 _))))⟩

end IGBlueprint.Lib.N29_8Plane
