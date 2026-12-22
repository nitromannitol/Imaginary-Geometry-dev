import IGBlueprint.Lib.N27_4_SlotDefs

/-! A thin launch is thin on a smaller nest (Node 27.4, card 171). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem thin_restrict {N M : Nest} (hN : N.valid) (hM : M.valid)
    (hm : M.outer.within N.middle) {r : ℝ} {X : Launch} (hX : ThinLaunch N r X) :
    ThinLaunch M r X := by
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩, w1, w2, w3⟩ := hX
  have hmo := hN.2.2.2.2
  have hs : onSphere M.outer.inside ⊆ onSphere N.outer.inside := hm.2.2.1.trans hmo.2.2.1
  have hc := closure_mono hs
  have hp := N4_1.points_subset_of_onSphere hs
  have hl : N.outer.l < M.outer.l := hmo.1.trans hm.1
  have hr : M.outer.r < N.outer.r := hm.2.1.trans hmo.2.1
  have hfl : M.outer.flat ⊆ N.outer.flat := fun x hx =>
    ⟨hl.le.trans hx.1, hx.2.trans hr.le⟩
  exact ⟨⟨v1, v2, v3.mono hc, v4.mono hc, v5.mono_left hs, fun h => v6 (image_mono hc h),
    v7.mono hp, ⟨v8.1.mono hp, fun z hz => v8.2 z (hp hz)⟩, v9.mono hfl,
    fun x hx => v10 x (hfl hx)⟩, w1, fun t ht => w2 t (hfl ht),
    fun t ht => w3 t ⟨hl.trans ht.1, ht.2.trans hr⟩⟩

end IGBlueprint.Lib.N27_4
