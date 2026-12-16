import IGBlueprint.Lib.N6_1C9P
import IGBlueprint.Lib.N2_8

/-!
# Node 2.9, the deterministic part of the transfer

Both stage events of 2.9 are read through one geometric event `evG r`: before the lifetime the
trace visits a real point beyond `1 + r`, staying more than `r` from `1` up to then.

* A real point at or below a visited real point is not exposed at the visit
  (`not_exposed_of_eta`): exposure is the positive real flow, which is monotone in the
  starting point (`Alive.of_le`), and a generated trace never visits an exposed point.
* Hence at the first swallowing of `1`, where the trace is a real point `b ≥ 1`
  (`N2_8.visit_of_swallow`) with `b > 1 + r`, the point `1 + ε` is swallowed too
  (`swallows_of_swallows_le`).
* On generated stages the passive event lies in `evG r` (`evG_of_evP`), and `evG r` lies in the
  event of 2.9 for `0 < ε ≤ r` (`target_of_evG`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_1C

open IGBlueprint InteractingSLE.MartChar.RealFlow

/-- The geometric event: a real visit beyond `1 + r` before the lifetime, the trace staying more
than `r` from `1` up to that visit. -/
def evG (r : ℝ) : Set Stage :=
  {a | ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ ∃ y : ℝ, 1 + r < y ∧ a.η t = y ∧
    ∀ u, u ≤ t → r < ‖a.η u - 1‖}

/-- A visited real point dominates the exposed points: none at or below it is exposed. -/
theorem not_exposed_of_eta {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (he : a.η t = y) : ¬ a.toDrive.exposed x t := by
  intro hex
  have hx' : a.W 0 < x := by rw [hW0]; exact hx
  have hy' : a.W 0 < y := by rw [hW0]; linarith
  have hal := (N2_6.exposed_iff_alive a.toDrive hW hx' t).1 hex
  have hal' := Alive.of_le (hW.comp continuous_real_toNNReal) hal hxy t.2
  exact eta_ne_of_exposed hg hW hW0 ht ((N2_6.exposed_iff_alive a.toDrive hW hy' t).2 hal') he

/-- If the trace sits at a real point `b ≥ x'` when `x ≤ x'` is swallowed, `x'` is swallowed then. -/
theorem swallows_of_swallows_le {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {x x' : ℝ} (hx : 0 < x) (hxx : x ≤ x') {t : ℝ≥0}
    (hs : a.toDrive.swallows x t) (ht : (t : ℝ≥0∞) < a.life) {b : ℝ} (hb : x' ≤ b)
    (he : a.η t = b) : a.toDrive.swallows x' t := by
  obtain ⟨h0, hle, -, hbef⟩ := hs
  have hx' : a.W 0 < x := by rw [hW0]; exact hx
  have hx'' : a.W 0 < x' := by rw [hW0]; linarith
  refine ⟨h0, hle, not_exposed_of_eta hg hW hW0 ht (hx.trans_le hxx) hb he, fun v hv => ?_⟩
  exact (N2_6.exposed_iff_alive a.toDrive hW hx'' v).2
    (Alive.of_le (hW.comp continuous_real_toNNReal)
      ((N2_6.exposed_iff_alive a.toDrive hW hx' v).1 (hbef v hv)) hxx v.2)

theorem gt_of_norm {r b : ℝ} (hr : 0 < r) (hb : 1 ≤ b) (h : r < ‖(b : ℂ) - 1‖) : 1 + r < b := by
  have e : (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  rcases lt_abs.1 h with h | h <;> linarith

/-- The visit at the first swallowing of `1`. -/
theorem visit_one {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (hs : a.toDrive.swallows 1 t) : ∃ b : ℝ, 1 ≤ b ∧ a.η t = b :=
  N2_8.visit_of_swallow hg.1 hW hW0 one_pos hs.2.1 (N2_8.realSwallowAt_of_swallows hs)

/-- **Passive inclusion**: on generated stages the passive event lies in the geometric one. -/
theorem evG_of_evP {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {r : ℝ} (hr : 0 < r) (ha : a ∈ evP r) : a ∈ evG r := by
  obtain ⟨t, ht, hs, hav⟩ := ha
  obtain ⟨b, hb1, hbe⟩ := visit_one hg hW hW0 hs
  have h := hav t le_rfl
  rw [hbe] at h
  exact ⟨t, ht, b, gt_of_norm hr hb1 h, hbe, hav⟩

/-- **Target inclusion**: on generated stages the geometric event lies in the event of 2.9:
`1` and `1 + ε` are swallowed together before the lifetime, away from `B̄(1, r)`. -/
theorem target_of_evG {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hεr : ε ≤ r) (ha : a ∈ evG r) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < a.life ∧ a.toDrive.swallows 1 t ∧
      a.toDrive.swallows (1 + ε) t ∧ ∀ u, u ≤ t → r < ‖a.η u - 1‖ := by
  obtain ⟨t', ht', y, hy, he, hav⟩ := ha
  have hn : ¬ a.toDrive.exposed 1 t' :=
    not_exposed_of_eta hg hW hW0 ht' one_pos (by linarith) he
  obtain ⟨t, hs⟩ := N2_6.exists_swallows_of_not_exposed a.toDrive hW
    (by show a.W 0 < 1; rw [hW0]; exact one_pos) hn ht'.le
  have htt : t ≤ t' := by
    by_contra h
    push_neg at h
    exact hn (hs.2.2.2 t' h)
  have htl : (t : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 htt).trans_lt ht'
  obtain ⟨b, hb1, hbe⟩ := visit_one hg hW hW0 hs
  have h := hav t htt
  rw [hbe] at h
  have hbr := gt_of_norm hr hb1 h
  refine ⟨t, htl, hs, swallows_of_swallows_le hg hW hW0 one_pos (by linarith) hs htl
    (by linarith) hbe, fun u hu => hav u (hu.trans htt)⟩

/-- Positivity passes to a larger event up to a null set. -/
theorem positive_mono_ae {X : Type} [MeasurableSpace X] {μ : Measure X} {A A' : Set X}
    (hA : Positive μ A) (h : ∀ᵐ a ∂μ, a ∈ A → a ∈ A') : Positive μ A' := by
  obtain ⟨B, hB, hBA, hpos⟩ := hA
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨B \ N, hB.diff hNm, fun a ha => ?_, ?_⟩
  · by_contra hn
    exact ha.2 (hNsub fun h' => hn (h' (hBA ha.1)))
  · rwa [measure_diff_null hN0]

end IGBlueprint.Lib.N6_1C
