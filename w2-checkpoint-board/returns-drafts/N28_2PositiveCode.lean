import IGBlueprint.Lib.N28_2HelperCoupling
import IGBlueprint.Laws

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A positive full-sample event which is constant on good fibers of
a measurable local code admits a measurable positive event of that
code. The argument uses its conditional distribution, so no
measurability of the original geometric success predicate is needed. -/
theorem positive_local_code {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [MeasurableEq Y]
    {P : Measure X} [IsProbabilityMeasure P] {F : X→Y}
    (hF : Measurable F) {A G : Set X} (hG : MeasurableSet G) (hGa : ∀ᵐ x∂P,x∈G)
    (hPos : Positive P A) :
    ∃ D : Set Y,MeasurableSet D ∧ 0<(P.map F) D ∧
      ∀ y∈D,∃ x∈A∩G,F x=y := by
  obtain ⟨B,hBm,hBA,hBp⟩ := hPos
  let B' := B∩G
  have hB'm : MeasurableSet B' := hBm.inter hG
  have hB'p : 0<P B' := by
    have he : B'=ᵐ[P] B := by filter_upwards [hGa] with x hx; simp [B',hx]
    rwa [measure_congr he]
  let κ := condDistrib id F P
  let S : Set (Y×X) := {w | w.2∈B' ∧ F w.2=w.1}
  have hSm : MeasurableSet S := (measurable_snd hB'm).inter
    (measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst)
  let D : Set Y := {y | 0<κ y (Prod.mk y ⁻¹' S)}
  have hDm : MeasurableSet D := measurableSet_lt measurable_const
    (Kernel.measurable_kernel_prodMk_left hSm)
  have hκ : P.map F ⊗ₘ κ=P.map (fun x=>(F x,x)) :=
    compProd_map_condDistrib hF.aemeasurable measurable_id.aemeasurable
  have hSpos : 0<(P.map F ⊗ₘ κ) S := by
    rw [hκ,Measure.map_apply (hF.prodMk measurable_id) hSm]
    exact hB'p
  have hDp : 0<(P.map F) D := by
    by_contra! h
    have hzero : ∀ᵐ y∂P.map F,κ y (Prod.mk y ⁻¹' S)=0 := by
      have he : ∀ᵐ y∂P.map F,y∉D := by
        rw [ae_iff]; simpa using (le_antisymm h bot_le)
      filter_upwards [he] with y hy
      exact le_antisymm (not_lt.1 hy) bot_le
    rw [Measure.compProd_apply hSm,lintegral_congr_ae hzero,lintegral_zero] at hSpos
    exact (lt_irrefl 0) hSpos
  refine ⟨D,hDm,hDp,?_⟩
  intro y hy
  have hnon : (Prod.mk y ⁻¹' S).Nonempty := by
    by_contra! h
    exact (ne_of_gt hy) (by rw [Set.not_nonempty_iff_eq_empty.1 h,measure_empty])
  obtain ⟨w,hw⟩ := hnon
  change w∈B' ∧ F w=y at hw
  exact ⟨w,⟨hBA hw.1.1,hw.1.2⟩,hw.2⟩

end IGBlueprint.Lib.N28_2
