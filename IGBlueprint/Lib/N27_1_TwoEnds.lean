import IGBlueprint.Lib.N27_1_ClosedRange
import IGBlueprint.Lib.N27_1_FreePole
import IGBlueprint.Lib.N27_1_RotateDisc
import IGBlueprint.Lib.N27_1_FiniteEnd

/-! Node 27.1, card 71: two distinct finite boundary parameters. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut
open HydroBdry

theorem TwoEnds {U : Set Sph} {g : SphereMap} (hg : Extended g disc U)
    {p : ℂ} (hp : pt p ∈ closure U) (hp' : pt p ∉ U)
    (hz : pt 0 ∈ closure U) (hz' : pt 0 ∉ U) (hne : p ≠ 0) :
    ∃ (F : SphereMap) (x y : ℝ), Extended F half U ∧ x ≠ y ∧
      F (realPt x) = pt p ∧ F (realPt y) = pt 0 := by
  obtain ⟨a, ha, han, hga⟩ := ClosedRange hg hp hp'
  obtain ⟨b, hb, hbn, hgb⟩ := ClosedRange hg hz hz'
  obtain ⟨c, hc, hca, hcb⟩ := FreePole a b
  have hn : c ≠ 0 := by rintro rfl; simp at hc
  have hr := RotateDisc hg hc hn
  obtain ⟨S, hS⟩ : ∃ S : Sph ≃ₜ Sph, S = T.trans (mulH c hn) := ⟨_, rfl⟩
  have hSa : ∀ q, S q = mulH c hn (T q) := fun q => by rw [hS]; rfl
  have himg : S '' half = disc := by
    have : S '' half = mulH c hn '' (T '' half) := by
      rw [image_image]; exact image_congr fun q _ => hSa q
    rw [this, T_image_half, mulH_image_disc hc hn]
  have hpole : S pole = pt c := by rw [hSa, T_pole, mulH_pt, mul_one]
  have hF : Extended ((g ∘ mulH c hn) ∘ T) half U := by
    refine extended_comp hr T_image_half isRegion_half' (fun z hz => ?_)
    obtain ⟨y, hy, he⟩ := hz
    have : y = z := OnePoint.coe_injective he
    subst this
    exact ⟨_, T_pt (mem_H_ne hy), holoAt_T (mem_H_ne hy)⟩
  obtain ⟨x, hx⟩ := FiniteEnd himg ha han (by rw [hpole]; exact hca)
  obtain ⟨y, hy⟩ := FiniteEnd himg hb hbn (by rw [hpole]; exact hcb)
  have hFv : ∀ q, ((g ∘ mulH c hn) ∘ T) q = g (S q) := fun q => by rw [hSa]; rfl
  refine ⟨_, x, y, hF, ?_, by rw [hFv, hx, hga], by rw [hFv, hy, hgb]⟩
  rintro rfl
  exact hne (OnePoint.coe_injective (hga.symm.trans ((congrArg g (hx.symm.trans hy)).trans hgb)))

end IGBlueprint.Lib.N27_1
