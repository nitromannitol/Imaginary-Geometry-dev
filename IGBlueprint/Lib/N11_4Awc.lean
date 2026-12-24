import IGBlueprint.Lib.N11_4AwcBnk
import IGBlueprint.Lib.N11_4Avc

/-!
# Node 11.4, `ChartStepC`: the chart of the arrival at the shapes `redraw` and `walk s`

The chart is `exists_chart`, rescaled so that the point of modulus one over the axis of the box is `F (-1/2)`. Its marks are `exists_marks`,
its banks `exists_bank`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4FrC (line_cl)

theorem Ctx.scale {J : Junction} {S : Set Sph} {k : Key} {U : Set Sph} {f : SphereMap} (X : Ctx J S k U f) {c : ℝ} (hc : 0 < c) :
    Ctx J S k U (f ∘ dilation c) :=
  ⟨X.ok, X.slit, X.slitCl, X.apart, X.shore, X.dom, (N16_1Fin.mob_dilation hc).pre X.chart.1, by
    show f (dilation c (pt 0)) = _
    rw [show dilation c (pt 0) = pt 0 from dilationHomeo_zero hc.ne', X.chart.2.1], X.chart.2.2⟩

/-- A chart with a point of modulus one over a given point of the domain. -/
theorem exists_scaled {J : Junction} {S : Set Sph} {k : Key} {U : Set Sph} {f₀ : SphereMap} (X₀ : Ctx J S k U f₀) {p : Sph} (hp : p ∈ U) :
    ∃ f, Ctx J S k U f ∧ ∃ z : ℂ, 0 < z.im ∧ ‖z‖ = 1 ∧ f (pt z) = p := by
  obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := (X₀.chart.1.1.2.2.1.image_eq.symm ▸ hp : p ∈ f₀ '' half)
  have hw : 0 < w.im := hw
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => by rw [h] at hw; simp at hw
  have h1 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨f₀ ∘ dilation ‖w‖, X₀.scale h0, ((‖w‖⁻¹ : ℝ) : ℂ) * w, ?_, ?_, ?_⟩
  · rw [im_ofReal_mul]; exact mul_pos (inv_pos.2 h0) hw
  · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  · rw [← e]
    show f₀ (pt ((‖w‖ : ℂ) * (((‖w‖⁻¹ : ℝ) : ℂ) * w))) = _
    rw [ofReal_inv, mul_inv_cancel_left₀ h1]

/-- **B5, the chart of the arrival at the shapes `redraw` and `walk s`**, in the corrected words. -/
theorem chartStepC : ChartStepC := by
  intro J hJ _ P Z S hP hH r hr N₀ B₀ x ok F hk hR hl hS U D
  obtain ⟨f₀, X₀⟩ := exists_chart hJ hk hl F.apart (shore_cl F) D
  obtain ⟨f, X, hu⟩ := exists_scaled X₀ (p := (J.box .free).F.box.F (((-1 / 2 : ℝ)) : ℂ)) (D.inner ⟨_, by
    refine ⟨?_, ?_⟩
    · show ((-1 / 2 : ℝ) : ℂ).re ∈ _
      rw [ofReal_re]; constructor <;> norm_num
    · show |((-1 / 2 : ℝ) : ℂ).im| < 2
      rw [ofReal_im]; norm_num, rfl⟩)
  obtain ⟨G, b, m, M⟩ := exists_marks X hP F hS
  choose ℓ l0 l1 l2 l3 using fun s => exists_bank X hP F hS hH s (M.bO s)
  have hb : ∀ s, 0 < b s := fun s => (l0 s).trans_le (l1 s)
  have hreg : f '' half = U := X.chart.1.1.2.2.1.image_eq
  have hout := fun s => outer X ok hP F hR hS hH s (M.b0 s) (M.bO s)
  refine ⟨⟨N11_4Avc.wd r b, f⟩, b, ℓ, m,
    { good := ⟨N11_4Avc.wd_ready hb, by show Extended f half (f '' half); rw [hreg]; exact X.chart.1, by
        show f '' half ⊆ half
        rw [hreg]; exact dom_half D⟩
      region := hreg
      launch := X.chart.2.1
      goal := X.chart.2.2
      word := fun s => by cases s <;> rfl
      unit := hu
      order := fun s => ⟨l0 s, l1 s, M.le s⟩
      mark := M.bK
      outer := fun s y hy => ⟨hout s y hy, fun h => M.bO s y hy (Or.inl h), not_not.1 fun h => M.bO s y hy (Or.inr h)⟩
      low := fun s y hy => ?_
      middle := fun s y hy => ?_
      bank := l2
      inj := fun u hu v hv h1 h2 e => X.uniq hu hv h1 h2 e
      tip := fun v hv e => X.uniq_tip hv e }⟩
  · have hy' := (M.le s).trans_lt hy
    exact (M.isFar s).near _ (hout s y hy') (not_not.1 fun h => M.bO s y hy' (Or.inr h)) fun h => M.mO s y hy (Or.inr h)
  · by_cases hT : Vl f s y ∈ (x.key J .redraw).2.trace
    · exact l3 s y hy.1 hT
    · exact rest X ok hP F hR hS hH M s ((l0 s).trans_le hy.1) hy.2 hT

end Lib.N11_4Awc
end IGBlueprint
