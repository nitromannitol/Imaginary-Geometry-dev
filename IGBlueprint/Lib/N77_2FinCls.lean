import IGBlueprint.Lib.N77_2FinDsc

/-!
# Node 77.2: windows around every time

`Fut.exists_win`: around every time `S` there is a `δ > 0` such that from every cut `s₀ ∈ (S - δ, S]` the future up to
`S + δ` is, in any chart of the exterior at `s₀`, the tip of a generated radial chain (`Win`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

/-- A radial window from the cut `s₀` up to time `S₁` in the chart `F`. -/
structure Win (γ : ℝ → ℂ) (F : SphereMap) (s₀ S₁ : ℝ) (W : Angle) (k : ℝ → ℝ) : Prop where
  lt : s₀ < S₁
  Wc : Continuous W
  k0 : k s₀ = 0
  km : StrictMonoOn k (Icc s₀ S₁)
  kc : ContinuousOn k (Icc s₀ S₁)
  gen : ∀ r : ℝ≥0, (r : ℝ) ≤ k S₁ → diskGenerated W r
  tc : ContinuousOn (radialTip W) {r : ℝ≥0 | (r : ℝ) ≤ k S₁}
  tip : ∀ t ∈ Icc s₀ S₁, F (pt (radialTip W (k t).toNNReal)) = pt (γ t)
  dom : ∀ t ∈ Icc s₀ S₁, ∀ z ∈ D, F (pt z) ∈ Ex γ t ↔ z ∈ radialDomain W (k t).toNNReal

namespace Win

variable {γ : ℝ → ℂ} {F : SphereMap} {s₀ S₁ : ℝ} {W : Angle} {k : ℝ → ℝ} (h : Win γ F s₀ S₁ W k)
include h

theorem k_mem {t : ℝ} (ht : t ∈ Icc s₀ S₁) : 0 ≤ k t ∧ k t ≤ k S₁ := by
  refine ⟨?_, h.km.monotoneOn ht ⟨h.lt.le, le_rfl⟩ ht.2⟩
  rw [← h.k0]; exact h.km.monotoneOn ⟨le_rfl, h.lt.le⟩ ht ht.1

theorem k_coe {t : ℝ} (ht : t ∈ Icc s₀ S₁) : (((k t).toNNReal : ℝ≥0) : ℝ) = k t := Real.coe_toNNReal _ (h.k_mem ht).1

theorem k_surj {t r : ℝ} (ht : t ∈ Icc s₀ S₁) (h0 : 0 ≤ r) (h1 : r ≤ k t) : ∃ v ∈ Icc s₀ t, k v = r := by
  have h2 := (h.kc.mono (Icc_subset_Icc_right ht.2)).surjOn_Icc (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
  rw [h.k0] at h2
  exact h2 ⟨h0, h1⟩

theorem gen' {t : ℝ} (ht : t ∈ Icc s₀ S₁) : diskGenerated W (k t).toNNReal :=
  h.gen _ (by rw [h.k_coe ht]; exact (h.k_mem ht).2)

end Win

theorem exists_base {ζ b : ℂ} (hζ : ‖ζ‖ = 1) (hb : ‖b‖ = 1) (hne : b ≠ ζ) :
    ∃ u ∈ QuantumZipper.H, dh u (ζ⁻¹ * b) = 0 := by
  set w := ζ⁻¹ * b with hw
  have h1 : 1 - w ≠ 0 := fun e => hne (by
    have := mul_inv_cancel_left₀ (zne hζ) b
    rw [← this, ← hw, show w = 1 by linear_combination -e, mul_one])
  have hwn : ‖w‖ = 1 := by rw [hw, norm_mul, norm_inv, hζ, hb]; simp
  have h2 : (dh Complex.I w).im = 0 := by
    rw [dh_im, Complex.normSq_eq_norm_sq w, hwn]; simp
  refine ⟨Complex.I - ((dh Complex.I w).re : ℂ), by show 0 < (Complex.I - ((dh Complex.I w).re : ℂ)).im; simp, ?_⟩
  have h3 : ((dh Complex.I w).re : ℂ) = dh Complex.I w := Complex.ext rfl (by simp [h2])
  have h4 : star (Complex.I - ((dh Complex.I w).re : ℂ)) = -Complex.I - ((dh Complex.I w).re : ℂ) := by
    apply Complex.ext <;> simp
  have h5 : star Complex.I = -Complex.I := by apply Complex.ext <;> simp
  rw [dh, h4, div_eq_zero_iff]
  left
  rw [h3, dh, h5]
  field_simp
  ring

variable {γ : ℝ → ℂ} (h : Fut γ)
include h

/-- **Windows around every time.** -/
theorem Fut.exists_win (S : ℝ) : ∃ δ > 0, ∀ s₀ ∈ Ioc (S - δ) S, ∀ F : SphereMap,
    Extended F disc (Ex γ s₀) → F (pt 0) = pole → (∃ J : Sph → ℂ, ContinuousOn J (Ex γ s₀) ∧
      ∀ y ∈ Ex γ s₀, J y ∈ D ∧ F (pt (J y)) = y) → ∃ (W : Angle) (k : ℝ → ℝ), Win γ F s₀ (S + δ) W k := by
  obtain ⟨δ, hδ, H⟩ := h.exists_access S
  refine ⟨δ / 2, by linarith, fun s₀ hs₀ F hF hF0 ⟨J, hJc, hJ⟩ => ?_⟩
  obtain ⟨ζ, q, Z, z1, z2, z3, z4, z5, z6, z7⟩ := H s₀ ⟨by linarith [hs₀.1], hs₀.2⟩ F J hF hF0 hJc hJ
  obtain ⟨β, hβc, hβ⟩ := h.exists_beta hF hJc hJ
  have hlt : s₀ < S + δ / 2 := by linarith [hs₀.2]
  have hb1 : ‖β s₀‖ = 1 := by
    have h1 := hβ s₀ le_rfl
    refine le_antisymm (mem_closedBall_zero_iff.1 h1.1) (not_lt.1 fun h2 => ?_)
    have h3 : F (pt (β s₀)) ∈ Ex γ s₀ := hF.1.2.2.1.mapsTo ⟨_, mem_ball_zero_iff.2 h2, rfl⟩
    rw [h1.2] at h3
    exact not_mem_of_ex h3 (Or.inr ⟨s₀, self_mem_Iic, rfl⟩)
  have hb2 : β s₀ ≠ ζ := fun e =>
    (z7 s₀ le_rfl hlt.le).1 (OnePoint.coe_injective ((hβ s₀ le_rfl).2.symm.trans (e ▸ z2)))
  obtain ⟨u, hu, hub⟩ := exists_base z1 hb1 hb2
  have sl : Slot γ s₀ (S + δ / 2) F J β ζ q u Z :=
    ⟨h, hlt, hF, hF0, hJc, hJ, hβc, hβ, z1, z2, z3, z4, z5, z6, z7, hu, hub⟩
  obtain ⟨W, k, w1, w2, w3, w4, w5, w6, w7⟩ := sl.exists_radial
  refine ⟨W, k, hlt, w1, w2, w3, w4, w5, w6, fun t ht => by rw [w7 t ht]; exact (hβ t ht.1).2, fun t ht z hz => ?_⟩
  have m0 : s₀ ∈ Icc s₀ (S + δ / 2) := ⟨le_rfl, hlt.le⟩
  have hk0 : 0 ≤ k t := by rw [← w2]; exact w3.monotoneOn m0 ht ht.1
  have hk1 : k t ≤ k (S + δ / 2) := w3.monotoneOn ht ⟨hlt.le, le_rfl⟩ ht.2
  have hg := w5 (k t).toNNReal (by rw [Real.coe_toNNReal _ hk0]; exact hk1)
  rw [sl.dom_iff ht.1 hz, show radialDomain W (k t).toNNReal = _ from hg.2.2.2.2.2]
  have e : radialTip W '' Icc 0 (k t).toNNReal = β '' Icc s₀ t := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 := (w4.mono (Icc_subset_Icc_right ht.2)).surjOn_Icc (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
      rw [w2] at h1
      have h2 : (r : ℝ) ≤ k t := by rw [← Real.coe_toNNReal _ hk0]; exact_mod_cast hr.2
      obtain ⟨v, hv, e⟩ := h1 ⟨r.2, h2⟩
      refine ⟨v, hv, ?_⟩
      rw [← w7 v ⟨hv.1, hv.2.trans ht.2⟩, e]
      exact congrArg _ (Real.toNNReal_coe (r := r))
    · rintro ⟨v, hv, rfl⟩
      have hv' : v ∈ Icc s₀ (S + δ / 2) := ⟨hv.1, hv.2.trans ht.2⟩
      exact ⟨(k v).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal (w3.monotoneOn hv' ht hv.2)⟩, w7 v hv'⟩
  rw [e]

end IGBlueprint.Lib.N77_2Fin
