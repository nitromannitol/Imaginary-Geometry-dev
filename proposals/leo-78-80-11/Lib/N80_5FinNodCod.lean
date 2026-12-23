import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.N79_1Lwc
import IGBlueprint.Lib.N80_5FinLvl
import IGBlueprint.Lib.N80_5FinJnCpl

/-! # Node 80.5: `CoupledExtension` from `GrowthVersion`

`GrowthCode`: the joint law of the coded field and the grown cut is a measurable function of the cut and the
level. The grown cut is a Borel function of the cut, the level and the code (`GrowthVersion`), and the law of the
code is measurable in the cut (`LawCode`, proved), so the joint law is the image of a kernel. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

/-- The field code of `N80_5FinLvl` is the one of `N79_1FieldCode`. -/
theorem code_eq (U : Window) (h : Fld U) : code U h = N79_1Field.code U h := rfl

theorem growthCode_of (p : PairParameters) (hV : GrowthVersion p) : Root80_4.GrowthCode p := by
  intro μ hμ hgood
  obtain ⟨G, hG, hGe⟩ := hV μ hμ (hgood.mono fun z h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩)
  obtain ⟨κ, hκM, hκ, -⟩ := QMeas.code_kernel p (N79_1Lwc.lawCode p) μ (hgood.mono fun z h => h.1)
  have hF : Measurable fun w : (AnnularCut × ℝ) × N79_1Field.Code => (w.2, G w) := measurable_snd.prodMk hG
  let η : Kernel (AnnularCut × ℝ) (N79_1Field.Code × AnnularCut) := (Kernel.id ×ₖ κ).map fun w => (w.2, G w)
  refine ⟨η, η.measurable, ?_⟩
  filter_upwards [hκ, hGe] with z h1 h2
  have hs : Measurable fun c : N79_1Field.Code => (c, G (z, c)) := measurable_id.prodMk (hG.comp measurable_prodMk_left)
  have e : η z = (κ z).map fun c => (c, G (z, c)) := by
    show ((Kernel.id ×ₖ κ).map fun w => (w.2, G w)) z = _
    rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hF measurable_prodMk_left]
    rfl
  rw [e, h1, Measure.map_map hs (N79_1Field.measurable_code _)]
  refine Measure.map_congr (h2.mono fun h hh => ?_)
  show (N79_1Field.code z.1.window h, z.1.unselectedGrowth p z.2 h) =
    (N79_1Field.code z.1.window h, G (z, N79_1Field.code z.1.window h))
  rw [← hh]
  rfl

theorem coupledExtension_of (p : PairParameters) (hp : p.good) (hV : GrowthVersion p) : CoupledExtension p :=
  Root80_4.coupledExtension p hp (N79_1Lwc.lawCode p) (growthCode_of p hV)

end IGBlueprint.Root80_5
