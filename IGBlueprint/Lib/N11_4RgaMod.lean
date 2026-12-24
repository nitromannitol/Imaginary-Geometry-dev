import IGBlueprint.Lib.N14_1FinTrcRomCir

/-!
# Node 11.4, the uniform gate: relative distance from the energy

`rel_dist`: in a chart, a connected set through `0` with a point of modulus `l` and a connected set through `∞`, on which a
function of the target of energy at most `E` has two values which differ by `1`, are at a distance at least
`l exp (-2πE) / 2`. `rel_height`: a point which is joined to `∞` over a set with one value, while the line near the point has
the other value, is not near the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Rga

open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N14_1FinTrcRom (ratio hit)

variable {Φ : SphereMap} {u : ℂ → ℝ} {E c₀ c₁ : ℝ}

/-- The half of `exp (-2πE)`. -/
def relC (E : ℝ) : ℝ := Real.exp (-(2 * π * E)) / 2

theorem relC_pos (E : ℝ) : 0 < relC E := by unfold relC; positivity

theorem relC_le {E : ℝ} (hE : 0 ≤ E) : relC E ≤ 1 / 2 := by
  have : Real.exp (-(2 * π * E)) ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.pi_pos; nlinarith [mul_nonneg this.le hE])
  unfold relC
  linarith

theorem from_log {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) (h : Real.log (r₂ / r₁) ≤ 2 * π * E) :
    r₂ * Real.exp (-(2 * π * E)) ≤ r₁ := by
  have h3 := (Real.log_le_iff_le_exp (div_pos h2 h1)).1 h
  rw [div_le_iff₀ h1] at h3
  calc r₂ * Real.exp (-(2 * π * E)) ≤ Real.exp (2 * π * E) * r₁ * Real.exp (-(2 * π * E)) := by gcongr
    _ = r₁ * (Real.exp (2 * π * E) * Real.exp (-(2 * π * E))) := by ring
    _ = r₁ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem rel_dist (hΦ : Zp Φ) (hu : Tfn u E) (hcc : (c₀ - c₁) ^ 2 = 1) {T W : Set Sph} (hT : IsPreconnected T)
    (hTc : T ⊆ closure half) (hT0 : pt 0 ∈ T) (hTu : ∀ p ∈ T, ext u (Φ p) = c₀) (hW : IsPreconnected W)
    (hWc : W ⊆ closure half) (hWp : pole ∈ W) (hWu : ∀ p ∈ W, ext u (Φ p) = c₁) {m : ℂ} (hm : pt m ∈ T) (hm0 : 0 < ‖m‖)
    {t w : ℂ} (ht : pt t ∈ T) (hw : pt w ∈ W) : relC E * ‖m‖ ≤ ‖t - w‖ := by
  have hE := hu.nonneg
  have hd : 0 < ‖w - t‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
    have h1 := hTu _ ht
    rw [← e, hWu _ hw] at h1
    rw [h1, sub_self] at hcc
    norm_num at hcc
  rw [norm_sub_rev]
  by_cases hlt : ‖w - t‖ < ‖m‖ / 2
  · have htop : ∃ z', pt z' ∈ T ∧ ‖m‖ / 2 ≤ ‖z' - t‖ := by
      by_contra! h
      have h1 := h 0 hT0
      have h2 := h m hm
      rw [zero_sub, norm_neg] at h1
      have h3 : ‖m‖ ≤ ‖m - t‖ + ‖t‖ := by simpa using norm_add_le (m - t) t
      linarith
    obtain ⟨z', hz', h1⟩ := htop
    have h2 := ratio hΦ hu (c := t) (N6_3Fin.closure_half_coe (hTc ht)) hd hlt hcc
      (fun r hr => by
        obtain ⟨v, hv, hvi, hvr⟩ := hit (c := t) hT hTc ht (r := r) (by rw [sub_self, norm_zero]; exact hd.trans hr.1)
          (Or.inr ⟨z', hz', hr.2.trans_le h1⟩)
        exact ⟨v, hTu _ hv, hvi, hvr⟩)
      (fun r hr => by
        obtain ⟨v, hv, hvi, hvr⟩ := hit (c := t) hW hWc hw (r := r) hr.1 (Or.inl hWp)
        exact ⟨v, hWu _ hv, hvi, hvr⟩)
    have h3 := from_log hd (by linarith) h2
    unfold relC
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (relC_le hE) hm0.le
    linarith [not_lt.1 hlt]

theorem rel_height (hΦ : Zp Φ) (hu : Tfn u E) (hcc : (c₀ - c₁) ^ 2 = 1) {B : Set Sph} (hB : IsPreconnected B)
    (hBc : B ⊆ closure half) (hBp : pole ∈ B) (hBu : ∀ p ∈ B, ext u (Φ p) = c₀) {z : ℂ} (hz : 0 < z.im) (hzB : pt z ∈ B)
    {R : ℝ} (hR : 0 < R) (hl : ∀ x : ℝ, ‖(x : ℂ) - z‖ < R → ext u (Φ (realPt x)) = c₁) : relC E * R ≤ z.im := by
  have hE := hu.nonneg
  have hpos := Real.exp_pos (-(2 * π * E))
  by_cases hlt : z.im < R
  · have h2 := ratio hΦ hu (c := z) hz.le hz hlt hcc
      (fun r hr => by
        obtain ⟨v, hv, hvi, hvr⟩ := hit (c := z) hB hBc hzB (r := r) (by rw [sub_self, norm_zero]; exact hz.trans hr.1)
          (Or.inl hBp)
        exact ⟨v, hBu _ hv, hvi, hvr⟩)
      (fun r hr => by
        have hr0 : 0 < r := hz.trans hr.1
        have hsq : 0 ≤ r ^ 2 - z.im ^ 2 := by nlinarith [hr.1]
        have hn : ‖((z.re + Real.sqrt (r ^ 2 - z.im ^ 2) : ℝ) : ℂ) - z‖ = r := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
          have := Real.mul_self_sqrt hsq
          rw [show (z.re + Real.sqrt (r ^ 2 - z.im ^ 2) - z.re) * (z.re + Real.sqrt (r ^ 2 - z.im ^ 2) - z.re) +
            (0 - z.im) * (0 - z.im) = r ^ 2 by nlinarith]
          exact Real.sqrt_sq hr0.le
        exact ⟨_, hl _ (by rw [hn]; exact hr.2), by simp, hn⟩)
    have h3 := from_log hz hR h2
    have h4 := mul_pos hpos hR
    unfold relC
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right (relC_le hE) hR.le
    linarith [not_lt.1 hlt]

end IGBlueprint.Lib.N11_4Rga
