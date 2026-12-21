import IGBlueprint.Lib.N4_1ProtectedChartRead
import IGBlueprint.Lib.N4_1InitialRealChart
import InteractingSLE.Spec.Sec5.CrossRestartChart

/-! The canonical reflected chart initially has the exact normalized
passive-target Möbius coordinate and the original outer map-out. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem ProtectedChartGeometry.initial_value {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ}
    {K : Set ℂ} {φ : ℂ → ℂ} (hW : Continuous W)
    (p : ProtectedChartGeometry W T a l r K φ) (hK : IsHPHull K)
    {x : ℝ} (hx : x≠a) :
    canonicalChart a K (fun u => W u) 0 (x:ℂ) =
      reflectMapOut (mapOut K) (Sec7.targetChangeReal a x:ℂ) := by
  have hO : obstacle p.V K (p.C 0)=K := by
    rw [show p.C 0=0 from clk_zero _,obstacle]
    exact (EqOn.image_eq fun z hz => Sec5.CrossRestart.gmap_zero_apply p.Vcont (hK.1 hz)).trans (image_id _)
  have h0 := p.pull.vk_zero (bot_le.trans_lt (ENNReal.coe_lt_coe.2 p.hTS))
  rw [p.canonical_eq hW hK (t:=0) bot_le]
  change reflectMapOut (mapOut (obstacle p.V K (p.C 0))) (mobC a (fun u => W u) p.vk 0 (x:ℂ))=_
  rw [hO,mobC_zero h0 (sub_ne_zero.2 (ofReal_injective.ne hx.symm))]
  rw [Sec7.targetChangeReal,ofReal_div,ofReal_sub]

theorem ProtectedChartGeometry.initial_normalized {W : ℝ → ℝ} {T : ℝ≥0} {a l r : ℝ}
    {K : Set ℂ} {φ : ℂ → ℂ} (hW : Continuous W)
    (p : ProtectedChartGeometry W T a l r K φ) (hK : IsHPHull K)
    {x : ℝ} (hx : x≠a) :
    (canonicalChart a K (fun u => W u) 0 (x:ℂ)).re -
      (canonicalChart a K (fun u => W u) 0 0).re = initialRealChart a (mapOut K) x := by
  rw [p.initial_value hW hK hx]
  have h0 := p.initial_value hW hK (show (0:ℝ)≠a from p.pull.pos.ne)
  simp only [ofReal_zero,Sec7.targetChangeReal,zero_div] at h0
  rw [h0]
  rfl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.ProtectedChartGeometry.initial_normalized
