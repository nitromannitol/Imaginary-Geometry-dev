import IGBlueprint.Lib.N79_1PosShoRef
import IGBlueprint.Lib.N79_1PosFldTop

/-!
# Step 1a of 79.1: `ShortStep`

The path of the second band and a short line of the edge from a height in the opening do not branch. In the half-plane of the band both are images of
lines of one field, from 0 and from the point `x₀` of the height `y` (`ref_apart`). The property goes to the field of the strip by `ae_strip'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSho

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1PosSta
open IGBlueprint.Lib.N79_1Pos (turn bandWin stripRead mark goal ApartRays capOut ShortStep FieldStep)
open IGBlueprint.Lib.N79_1Edge (halfBall)

/-- **`ShortStep`**, from the comparison of the fields. -/
theorem shortStep_of (hF : FieldStep) : ShortStep := by
  intro p I m η hp hI hse hma hη hR T hT F hFc c ε y r hε hε' hW hr hyc hrM hym hyw
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hηM : 0 < η * I.modulus := mul_pos hη hM
  have hym0 : 0 < |y - mark I true| := by linarith
  have hne : y ≠ mark I true := fun h => by rw [h, sub_self, abs_zero] at hym0; exact lt_irrefl _ hym0
  have hq0 : 0 ≤ 4 * r * |m true| := by positivity
  have hy32 : |y - mark I true| + 4 * r < 3 / 2 * η * I.modulus := by linarith
  have hy2 : |y - mark I true| < 2 * η * I.modulus := by linarith
  have hyε : |y - c| < ε := by linarith
  obtain ⟨x₀, -, hx⟩ := exists_root (N79_1PosLan.cht_of hM hη hT) hy2 hne
  have hc := chord_move (chart_at hT) x₀
  rw [hx] at hc
  -- the half disc lies in the window
  have hin : ∀ z ∈ halfDisk 4, spin r y z ∈ N79_1Pos.band I m true (3 / 2 * η) := fun z hz => by
    have h0 : 0 < z.im := hz.1
    have hn : ‖z‖ < 4 := mem_ball_zero_iff.1 hz.2
    have a1 := (Complex.abs_im_le_norm z).trans_lt hn
    have a2 := (Complex.abs_re_le_norm z).trans_lt hn
    rw [abs_of_pos h0] at a1
    refine ⟨?_, ?_⟩
    · show (spin r y z).re ∈ Ioo 0 I.modulus
      rw [spin_re]; exact ⟨mul_pos hr h0, by nlinarith⟩
    · show |(spin r y z).im - (mark I true + m true * (spin r y z).re)| < 3 / 2 * η * I.modulus
      rw [spin_re, spin_im, show y - r * z.re - (mark I true + m true * (r * z.im)) = (y - mark I true) + -(r * (z.re + m true * z.im)) by ring]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_neg, abs_mul, abs_of_pos hr]
      have a3 : |z.re + m true * z.im| ≤ 4 + |m true| * 4 := (abs_add_le _ _).trans (add_le_add a2.le (by
        rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left a1.le (abs_nonneg _)))
      have a4 := mul_le_mul_of_nonneg_left a3 hr.le
      linarith
  have hreal : ∀ x : ℝ, (spin r y x).re = 0 := fun x => by rw [spin_re, Complex.ofReal_im, mul_zero]
  obtain ⟨G, hG⟩ := exists_flat hc hr (fun w hw => hw.1.1) (fun z hz => N79_1PosSta.band_mono (by linarith) hM (hin z hz))
    (fun x _ h => by have h1 := h.1.1; rw [hreal] at h1; exact lt_irrefl _ h1)
    (fun x _ h => by
      have h1 := congrArg Complex.re (OnePoint.coe_injective h)
      rw [hreal] at h1
      simp at h1
      exact hM.ne' h1)
  obtain ⟨hw, m1, m2, m3⟩ := words hp hM hη hR hT hr hyc hym hy32 hW hG
  obtain ⟨α, a1, a2, a3, a4, R, hRm, r1, r2⟩ := two_launches hp.1.1 hW hw hr hG m1 m2 m3
  have hD : ∀ z : ℂ, ‖z‖ ≤ 3 → 0 ≤ z.im → ‖(r : ℂ) * z + ((-y : ℝ) : ℂ) + c‖ < ε := fun z hz _ => by
    have e : (r : ℂ) * z + ((-y : ℝ) : ℂ) + c = r * z - ((y - c : ℝ) : ℂ) := by push_cast; ring
    have h1 : ‖(r : ℂ) * z‖ ≤ r * 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact mul_le_mul_of_nonneg_left hz hr.le
    have h2 : ‖((y - c : ℝ) : ℂ)‖ = |y - c| := Complex.norm_real _
    rw [e]
    have h3 := norm_sub_le ((r : ℂ) * z) ((y - c : ℝ) : ℂ)
    rw [h2] at h3
    linarith
  have hD2 : ∀ z ∈ halfDisk 2, (r : ℂ) * z + ((-y : ℝ) : ℂ) ∈ points (halfBall (-c) ε) := fun z hz => by
    refine mem_half.2 ⟨?_, ?_⟩
    · have h1 := hD z (by have := mem_ball_zero_iff.1 hz.2; linarith) (show 0 < z.im from hz.1).le
      rwa [Complex.ofReal_neg c, sub_neg_eq_add]
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_pos hr hz.1
  -- the property of the window field
  have h1 : ∀ᵐ h ∂I.gaussian p, ((R (bandTo p r y (stripRead p I true (bandWin I m η true) h))).map (place r y)).trace ⊆ pt '' {w : ℂ | 0 ≤ w.re} ∧
      ApartRays ((R (bandTo p r y (stripRead p I true (bandWin I m η true) h))).map (place r y))
        (F (stripRead p I true (bandWin I m η true) h)) := by
    refine N79_1Pos.ae_strip' hF hp hI hse hma hη hR hT
      (P := fun k => ((R (bandTo p r y k)).map (place r y)).trace ⊆ pt '' {w : ℂ | 0 ≤ w.re} ∧ ApartRays ((R (bandTo p r y k)).map (place r y)) (F k)) ?_
    filter_upwards [ref_apart hp hT hM hη hr hx hy2 hG hin a1 a2 hw a4 r2, hFc.2] with x e1 e2
    rw [e2]; exact e1
  filter_upwards [h1, edge_side hp hI hε hε' hr hyε hW a3 hD hRm r1] with h e1 e2
  rw [strip_field hI hη hR hr hε hε' (fun z hz => hin z ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩) hD2 h, ← e2.2.2] at e1
  rw [cap_through hr e2.2.1 e1.1]
  exact e1.2

/-- **`ShortStep`.** -/
theorem shortStep : ShortStep := shortStep_of N79_1Pos.fieldStep

end IGBlueprint.Lib.N79_1PosSho

