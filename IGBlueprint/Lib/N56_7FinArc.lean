import IGBlueprint.Lib.N56_7FinRad
import IGBlueprint.Lib.N20_1ControlledPreimages
import IGBlueprint.Lib.N38_6FinDC

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

/-! # Node 56.7: no circle visits after the first short time (deterministic)

`tip_inside`: while all circle points that are still alive keep away from the driver, the tip is inside
the disk. `tip_inside_after`: after the turn it stays inside if the restarted tip misses the force point.
`circleBound_of`: with `OnceW` up to the first time this gives at most one visit of every original
boundary point. -/

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib N20_1 N20_1J
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)

theorem tip_inside {W : Angle} (hA : AllGen W) {s T : ℝ≥0} {J : Set ℝ}
    (hstart : ∀ z ∈ closure D, radialInv W s z ∉ D → ∃ x ∈ J, z = cis (x + W s))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 π)
    (htraj : ∀ x ∈ J, ∃ θ : ℝ → ℝ, θ 0 = x + W s ∧
      (∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt θ
        (Real.cot ((θ r - W (s + r.toNNReal)) / 2)) (Icc 0 (T : ℝ)) r) ∧
      ∀ r ∈ Icc 0 (T : ℝ), θ r - W (s + r.toNNReal) ∈ Icc δ (2 * π - δ)) :
    ∀ t ≤ T, radialTip W (s + t) ∈ D := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht)
  by_contra hbad
  have h := preimages_after_angle_control hA.cont (hA.gen0 s) (hA.gen s t) (N := {cis (W (s + t))}ᶜ)
    hstart hδ (fun x hx => ?_) (cis (W (s + t))) (RadSew.mem_closure_D_cis _) hbad
  · exact h rfl
  · obtain ⟨θ, h0, h1, h2⟩ := htraj x hx
    refine ⟨θ, h0, fun h => ?_, fun r hr => (h1 r (hsub hr)).mono hsub, fun r hr => h2 r (hsub hr)⟩
    have hb := h2 t ⟨t.2, NNReal.coe_le_coe.2 ht⟩
    rw [Real.toNNReal_coe] at hb
    have h3 := sep_of_gap hδ.1 hb
    have h4 := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ.1) (by linarith [hδ.2, Real.pi_pos])
    have h5 : cis (θ t - W (s + t)) = 1 := by
      rw [sub_eq_add_neg, ← cis_mul_cis, mem_singleton_iff.1 h, cis_mul_cis, add_neg_cancel]
      simp [cis]
    rw [h5, sub_self, norm_zero] at h3
    linarith

theorem tip_inside_after {W : Angle} (hA : AllGen W) {τ : ℝ≥0} {p : ℂ} {d : ℝ}
    (hpre : ∀ z ∈ closure D, radialInv W τ z ∉ D → z ∈ ball p d)
    (hmiss : ∀ u, d ≤ ‖radialTip (shiftW W τ) u - p‖) : ∀ t ≥ τ, radialTip W t ∈ D := by
  intro t ht
  by_contra hbad
  rw [N38_6Fin.tip_split hA ht] at hbad
  have hA' := N28_1Fin.allGen_shift hA τ
  have h := hpre _ (N23_1Fin.tip_mem_closure hA'.cont (hA'.gen0 _)) hbad
  rw [mem_ball, dist_eq_norm] at h
  exact absurd h (not_lt.2 (hmiss _))

theorem circleBound_of {r : Radial} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0)) {s : ℝ≥0} {a : ℝ}
    (hL : N38_3Fin.Live r.W a s) (ho : OnceW r.W) (hin : ∀ t ≥ s, r.tip t ∈ D) : r.circleBound 1 := by
  rintro z ⟨hz, hz0⟩
  have hz0' : z ≠ cis (r.W 0) := hz0
  have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hzz : z ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  by_contra h
  have h2 : ((2 : ℕ) : ℕ∞) ≤ r.path.visits (pt z) := by
    have := Order.add_one_le_of_lt (not_le.1 h)
    exact_mod_cast this
  obtain ⟨t, htm, ht⟩ := (N38_6Fin.le_visits_disk hA hl hzz 2).1 h2
  have hle : ∀ i, (t i : ℝ) ≤ s := fun i => by
    by_contra hh
    have h3 := hin (t i) (NNReal.coe_le_coe.1 (not_le.1 hh).le)
    rw [show r.tip (t i) = z from ht i] at h3
    have h4 := mem_ball_zero_iff.1 h3
    rw [hn] at h4
    exact lt_irrefl _ h4
  exact (htm (show (0 : Fin 2) < 1 by decide)).ne (ho a s hL _ _ (hle 0) (hle 1) z hz hz0' (ht 0) (ht 1))

/-- A small displacement in a short time leaves the point opposite to the start alive. -/
theorem live_opposite {W : Angle} (hW : Continuous W) {s : ℝ≥0} (hs : (s : ℝ) ≤ 1 / 20)
    (hmove : ∀ t ≤ s, |W t - W 0| ≤ 1 / 2) : N38_3Fin.Live W (π + W 0) s := by
  obtain ⟨θ, h0, h1, h2⟩ := short_arc_control hW hs hmove (x := π) (by norm_num)
  refine ⟨θ, h0, h1, fun r hr => (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'⟩
  · linarith [(h2 r hr).1, Real.pi_pos]
  · linarith [(h2 r hr).2, Real.pi_pos]

end IGBlueprint.Lib.N56_7Fin
