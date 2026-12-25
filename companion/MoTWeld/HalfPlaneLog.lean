import MoT.Pf.S01_M2
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N53_1FinETop
import IGBlueprint.Lib.N10_7FinWts
import IGBlueprint.Lib.N47_2FinLawFit

/-!
# Logarithms on the closed half-plane with both marked points

`exists_lift`: a continuous map of the closed half-plane (with `0` and `∞`) into `ℂ ∖ {0}` has a continuous logarithm there. `lift_eq`: two logarithms
along a ray which agree at the opening mark agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.PieceChart

/-- A continuous function without zeros on the closed unit disk has a continuous logarithm. -/
theorem disk_log {g : ℂ → ℂ} (hg : ContinuousOn g (Metric.closedBall 0 1)) (h0 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (Metric.closedBall 0 1) ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Complex.exp (L z) = g z := by
  refine MoT.Pf.S01_M2.log_on_compact (isCompact_closedBall 0 1) ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩) ?_ g hg h0
  have := MoT.Pf.S01_M2.isPreconnected_far (R := 1) zero_le_one
  convert this using 1
  ext z; simp

/-- The logarithm on the closed half-plane, with a given value at the opening mark. -/
theorem exists_lift {F : SphereMap} (hF : ContinuousOn F (closure half)) (hv : ∀ p ∈ closure half, F p ≠ pt 0 ∧ F p ≠ pole) {w : ℂ}
    (hw : F (pt 0) = pt (Complex.exp w)) :
    ∃ l : Sph → ℂ, ContinuousOn l (closure half) ∧ l (pt 0) = w ∧ ∀ p ∈ closure half, F p = pt (Complex.exp (l p)) := by
  have hval : ContinuousOn value ({pole}ᶜ : Set Sph) := fun x hx => by
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z =>
      have h1 : ContinuousAt value (OnePoint.some z) := OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) z from continuousAt_id)
      exact h1.continuousWithinAt
  have hpt : ∀ p : Sph, p ≠ pole → pt (value p) = p := fun p hp => by
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp; rfl
  have hm : MapsTo N7_4.cayley (Metric.closedBall (0 : ℂ) 1) (closure half) := fun z hz => N7_4.cayley_mapsTo_closure hz
  obtain ⟨L, h1, h2⟩ := disk_log (g := fun z => value (F (N7_4.cayley z)))
    (hval.comp (hF.comp N7_4.continuousOn_cayley hm) fun z hz => (hv _ (hm hz)).2)
    fun z hz h => (hv _ (hm hz)).1 (by rw [← hpt _ (hv _ (hm hz)).2, h])
  have h3 : ∀ p ∈ closure half, F p = pt (Complex.exp (L (N36_3.toDisk p))) := fun p hp => by
    rw [h2 _ (N36_3.toDisk_mem hp)]
    simp only [N36_3.cayley_toDisk hp]
    exact (hpt _ (hv p hp).2).symm
  have h00 : pt 0 ∈ closure half := by simpa [realPt] using N4_5J.realPt_mem_closure 0
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective (hw.symm.trans (h3 _ h00)))
  refine ⟨fun p => L (N36_3.toDisk p) + n * (2 * π * Complex.I),
    (h1.comp N36_3.continuousOn_toDisk fun p hp => N36_3.toDisk_mem hp).add continuousOn_const, hn.symm, fun p hp => ?_⟩
  rw [h3 p hp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Two logarithms along a ray with the same limit at the opening end agree. -/
theorem lift_eq {f g : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (h : ∀ x > 0, Complex.exp (f x) = Complex.exp (g x)) {w : ℂ} (hf0 : Tendsto f (𝓝[>] 0) (𝓝 w)) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 w)) :
    ∀ x > 0, f x = g x := by
  have key : ∀ x > 0, ∃ n : ℤ, f x = g x + n * (2 * π * Complex.I) := fun x hx => Complex.exp_eq_exp_iff_exists_int.1 (h x hx)
  let k : ℝ → ℝ := fun x => (f x - g x).im / (2 * π)
  have hk : ∀ x > 0, ∀ n : ℤ, f x = g x + n * (2 * π * Complex.I) → k x = n := fun x _ n e => by
    have : (f x - g x).im = n * (2 * π) := by rw [e]; simp
    simp only [k, this]; field_simp
  have hkc : ContinuousOn k (Ioi 0) := (Complex.continuous_im.comp_continuousOn (hf.sub hg)).div_const _
  have hk0 : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have := ((Complex.continuous_im.tendsto _).comp (hf0.sub hg0)).div_const (2 * π)
    simpa [k] using this
  intro x hx
  have hc : ∀ y ∈ Ioi (0 : ℝ), k y = k x := fun y hy =>
    MoT.Pf.S01_M2.int_const isPreconnected_Ioi hkc (fun z hz => (key z hz).imp fun n hn => hk z hz n hn) hy hx
  have h1 : k x = 0 := tendsto_nhds_unique
    ((tendsto_const_nhds (x := k x)).congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using (hc y hy).symm)) hk0
  obtain ⟨n, hn⟩ := key x hx
  have h2 : (n : ℝ) = 0 := (hk x hx n hn).symm.trans h1
  rw [hn, Int.cast_eq_zero.1 h2]; simp

/-- An increasing clock onto `(a,b)` starts at `a` and ends at `b`. -/
theorem clock_ends {u : ℝ → ℝ} {a b : ℝ} (hm : StrictMonoOn u (Ioi 0)) (hi : u '' Ioi 0 = Ioo a b) (hab : a < b) :
    Tendsto u (𝓝[>] 0) (𝓝 a) ∧ Tendsto u atTop (𝓝 b) := by
  have hmem : ∀ x > 0, u x ∈ Ioo a b := fun x hx => hi ▸ mem_image_of_mem u hx
  constructor
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx using hc.trans (hmem x hx).1
    · obtain ⟨y, hy, hyc⟩ := exists_between (lt_min hc hab)
      obtain ⟨x, hx, rfl⟩ : y ∈ u '' Ioi 0 := hi ▸ ⟨hy, hyc.trans_le (min_le_right _ _)⟩
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x from hx)] with z hz
      exact (hm hz.1 hx hz.2).trans (hyc.trans_le (min_le_left _ _))
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨y, hy, hyc⟩ := exists_between (max_lt hc hab)
      obtain ⟨x, hx, rfl⟩ : y ∈ u '' Ioi 0 := hi ▸ ⟨(le_max_right _ _).trans_lt hy, hyc⟩
      filter_upwards [Ioi_mem_atTop x] with z hz
      exact ((le_max_left _ _).trans_lt hy).trans (hm hx (lt_trans (show (0 : ℝ) < x from hx) hz) hz)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx using (hmem x hx).2.trans hc

end MoT.Weld.PieceChart
