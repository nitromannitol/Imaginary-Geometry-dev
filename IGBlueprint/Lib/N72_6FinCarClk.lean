import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N57_2FinTai
import IGBlueprint.Lib.N66_1FinRSid

/-!
# Node 72.6, `CarryStep`: the clock between a walk and its image

`exists_clock`: if the image of a piece of the simple curve `R` is a piece of the simple curve `B`, there is a clock `κ` with `B (κ v) = f (R v)`.
`strict_clock`: it is strictly increasing if the image is locally injective.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Car

open IGBlueprint IGBlueprint.Lib

variable {R B : Curve} {f : SphereMap} {q w l r : ℝ}

/-- **The clock between a walk and its image.** -/
theorem exists_clock (hR : R.Simple) (hB : B.Simple) (hq : 0 ≤ q) (hqw : q ≤ w) (hw : w ≤ 1) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hf : ContinuousOn f (R.part q w).trace) (e : (R.part q w).map f = B.part l r) :
    q < w ∧ ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc q w) ∧ MonotoneOn κ (Icc q w) ∧ κ q = l ∧ κ w = r ∧ ∀ v ∈ Icc q w, B.run (κ v) = f (R.run v) := by
  have hlI : l ∈ Icc (0 : ℝ) 1 := ⟨hl, by linarith⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hr⟩
  have hne : B.run l ≠ B.run r := fun h => hlr.ne (hB hlI hrI h)
  have ht : f '' (R.part q w).trace = B.run '' Icc l r := by
    rw [← N67_1Fin.trace_map' hf, e, N15_1.trace_part B hl hlr.le hr]
  obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ : B.run l ∈ f '' (R.part q w).trace := by rw [ht]; exact ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩
  obtain ⟨_, ⟨t, ht', rfl⟩, h2⟩ : B.run r ∈ f '' (R.part q w).trace := by rw [ht]; exact ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩
  have hlt : q < w := by
    refine lt_of_le_of_ne hqw fun h => hne ?_
    have h3 : ∀ y ∈ (R.part q w).trace, y = R.run q := fun y hy => by
      rw [N15_1.trace_part R hq hqw hw, ← h, Icc_self, image_singleton] at hy; exact hy
    rw [← h1, ← h2, h3 _ ⟨s, hs, rfl⟩, h3 _ ⟨t, ht', rfl⟩]
  obtain ⟨φ, P⟩ := N67_1Fin.exists_pic hf hs ht' (by rw [h1, h2]; exact hne)
  have h01 : ∀ {c : Curve}, c.Simple → ∃ t ∈ Icc (0 : ℝ) 1, c.run t ≠ c.run 0 := fun hc =>
    ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => one_ne_zero (hc ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h)⟩
  obtain ⟨τ, T⟩ := N57_2Fin.exists_rest (h01 hR) (a := q) (b := w) ⟨hq, by linarith⟩ ⟨by linarith, hw⟩ hlt
  obtain ⟨τ', T'⟩ := N57_2Fin.exists_rest (h01 hB) hlI hrI hlr
  have hm : MapsTo τ (Icc q w) (Icc 0 1) := fun v hv =>
    ⟨T.zero ▸ T.mono.monotoneOn (left_mem_Icc.2 hqw) hv hv.1, T.one ▸ T.mono.monotoneOn hv (right_mem_Icc.2 hqw) hv.2⟩
  have him : τ' '' Icc l r = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨T'.zero ▸ T'.mono.monotoneOn (left_mem_Icc.2 hlr.le) hv hv.1, T'.one ▸ T'.mono.monotoneOn hv (right_mem_Icc.2 hlr.le) hv.2⟩
    · have := intermediate_value_Icc hlr.le T'.cont
      rwa [T'.zero, T'.one] at this
  set σ := Function.invFunOn τ' (Icc l r) with hσ
  have s1 : ∀ y ∈ Icc (0 : ℝ) 1, σ y ∈ Icc l r ∧ τ' (σ y) = y := fun y hy => by
    rw [← him] at hy; exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have s2 : ContinuousOn σ (Icc 0 1) := by rw [← him]; exact N66_1Fin.cont_inv isCompact_Icc T'.cont T'.mono.injOn
  have s3 : ∀ v ∈ Icc l r, σ (τ' v) = v := fun v hv => T'.mono.injOn.leftInvOn_invFunOn hv
  have s4 : MonotoneOn σ (Icc 0 1) := fun x hx y hy hxy => by
    rw [← T'.mono.le_iff_le (s1 x hx).1 (s1 y hy).1, (s1 x hx).2, (s1 y hy).2]; exact hxy
  have hφ : MapsTo φ (Icc 0 1) (Icc 0 1) := fun v hv => P.mem hv
  refine ⟨hlt, fun v => σ (φ (τ v)), s2.comp (P.cts.comp T.cont hm) fun v hv => hφ (hm hv),
    fun x hx y hy hxy => s4 (hφ (hm hx)) (hφ (hm hy)) (P.mono (hm hx) (hm hy) (T.mono.monotoneOn hx hy hxy)), ?_, ?_, fun v hv => ?_⟩
  · show σ (φ (τ q)) = l
    rw [T.zero, P.zero, ← T'.zero]; exact s3 l (left_mem_Icc.2 hlr.le)
  · show σ (φ (τ w)) = r
    rw [T.one, P.one, ← T'.one]; exact s3 r (right_mem_Icc.2 hlr.le)
  · obtain ⟨k1, k2⟩ := s1 _ (hφ (hm hv))
    have k3 := T'.run _ k1
    rw [k2, ← e, P.run _ (hm hv), T.run v hv] at k3
    exact k3.symm

/-- **The clock is strictly increasing** if the image is locally injective inside. -/
theorem strict_clock {κ : ℝ → ℝ} (hm : MonotoneOn κ (Icc q w)) (hi : ∀ v ∈ Ioo q w, ∃ δ > 0, InjOn κ (Ioo (v - δ) (v + δ) ∩ Icc q w)) :
    StrictMonoOn κ (Icc q w) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hm hx hy hxy.le) fun e => ?_
  have hc : ∀ v ∈ Icc x y, κ v = κ x := fun v hv => by
    have hv' : v ∈ Icc q w := ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩
    exact le_antisymm (e ▸ hm hv' hy hv.2) (hm hx hv' hv.1)
  set m := (x + y) / 2 with hmd
  obtain ⟨δ, hδ, h⟩ := hi m ⟨by linarith [hx.1], by linarith [hy.2]⟩
  set m' := m + min (δ / 2) ((y - x) / 4) with hm'
  have h0 : 0 < min (δ / 2) ((y - x) / 4) := lt_min (half_pos hδ) (by linarith)
  have h1 := min_le_left (δ / 2) ((y - x) / 4); have h2 := min_le_right (δ / 2) ((y - x) / 4)
  have a1 : m ∈ Icc x y := ⟨by linarith, by linarith⟩
  have a2 : m' ∈ Icc x y := ⟨by linarith, by linarith⟩
  have := h ⟨⟨by linarith, by linarith⟩, hx.1.trans a1.1, a1.2.trans hy.2⟩ ⟨⟨by linarith, by linarith⟩, hx.1.trans a2.1, a2.2.trans hy.2⟩
    ((hc m a1).trans (hc m' a2).symm)
  linarith

end IGBlueprint.Lib.N72_6Fin.Car
