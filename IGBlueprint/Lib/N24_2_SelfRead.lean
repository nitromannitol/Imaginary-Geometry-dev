import IGBlueprint.Lib.N21_1PairCopies
import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N24_2_Run
import IGBlueprint.Lib.N21_1PairCodeAtom

/-! A law whose conditionally independent copies agree reads its driver from the field. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem read_self {P : Measure Run} [IsProbabilityMeasure P]
    (hs : ∀ (L : Measure (Run × Run)) [IsProbabilityMeasure L],
      L.map Prod.fst = P → L.map Prod.snd = P →
      (∀ᵐ z ∂L, z.1.2 = z.2.2) → ∀ᵐ z ∂L, z.1.1 = z.2.1) :
    Recovers P Prod.snd Prod.fst := by
  let μ : Measure DiskField := P.map Prod.snd
  let κ : Kernel DiskField RadialCode := condDistrib Prod.fst Prod.snd P
  haveI : IsProbabilityMeasure μ := by
    show IsProbabilityMeasure (P.map Prod.snd)
    infer_instance
  haveI : IsMarkovKernel κ := by
    show IsMarkovKernel (condDistrib Prod.fst Prod.snd P)
    infer_instance
  have hswap : μ ⊗ₘ κ = P.map Prod.swap :=
    compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hback : (μ ⊗ₘ κ).map Prod.swap = P := by
    rw [hswap, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  let m : DiskField × RadialCode × RadialCode → Run × Run :=
    fun p => ((p.2.1, p.1), (p.2.2, p.1))
  have hm : Measurable m :=
    (measurable_snd.fst.prodMk measurable_fst).prodMk (measurable_snd.snd.prodMk measurable_fst)
  let L := (copyLaw μ κ).map m
  haveI : IsProbabilityMeasure L := by
    show IsProbabilityMeasure ((copyLaw μ κ).map m)
    infer_instance
  have h1 : L.map Prod.fst = P := by
    refine Eq.trans ?_ hback
    rw [← copyLaw_left μ κ, Measure.map_map measurable_fst hm,
      Measure.map_map measurable_swap (measurable_fst.prodMk measurable_snd.fst)]
    rfl
  have h2 : L.map Prod.snd = P := by
    refine Eq.trans ?_ hback
    rw [← copyLaw_right μ κ, Measure.map_map measurable_snd hm,
      Measure.map_map measurable_swap (measurable_fst.prodMk measurable_snd.snd)]
    rfl
  have h3 : ∀ᵐ z ∂L, z.1.2 = z.2.2 := AeFactor.ae_map_of_ae hm (ae_of_all _ fun _ => rfl)
  have h4 := ae_of_ae_map hm.aemeasurable (hs L h1 h2 h3)
  have h5 : ∀ᵐ e ∂μ, ∀ᵐ v ∂(κ ×ₖ κ) e, v.1 = v.2 := Measure.ae_ae_of_ae_compProd h4
  have h6 : ∀ᵐ e ∂μ, ∀ᵐ u ∂κ e, radialKernelRead κ e = u := by
    filter_upwards [h5] with e he
    rw [Kernel.prod_apply] at he
    obtain ⟨y, hy⟩ := exists_dirac_of_independent_equal he
    rw [radialKernelRead_dirac hy, hy, ae_dirac_eq]
    exact rfl
  have h7 : ∀ᵐ p ∂(μ ⊗ₘ κ), radialKernelRead κ p.1 = p.2 :=
    (Measure.ae_compProd_iff (measurableSet_eq_fun
      ((measurable_radialKernelRead κ).comp measurable_fst) measurable_snd)).2 h6
  rw [hswap] at h7
  exact ⟨measurable_snd.aemeasurable, radialKernelRead κ, measurable_radialKernelRead κ,
    ae_of_ae_map measurable_swap.aemeasurable h7⟩

end IGBlueprint.Lib.N24_2
