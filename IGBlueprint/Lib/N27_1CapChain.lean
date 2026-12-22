import IGBlueprint.Lib.N27_1CapExit
import IGBlueprint.Lib.N27_1CapStepState

/-! # 27.1 board draft (igc-c2): the chain step at a cap stop, side conditions discharged

`CapStepState.chainState_succ` needs three per-cap side conditions of the map-back, `hne`, `hK`
and `hL`. Here they are proved from the stop data alone.

* The compact window `capBox R = pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R}`, with `R` bounding the closed
  inner cap. The bound depends only on the nest, not on the sample.
* `exists_capBox_code`: the measurable map-back code on `capBox R` (`MapBack.exists_mapBack_code`).
* `side_of_bound`: `hne` and `hK` (into `capBox R`), from `CapTrap.before_exit`.
* `chainState_succ_of_stop`: the chain identity at a cap stop. The remaining inputs are:
  * the opening is the lifted opening at the stop (`o.a = e.lifted ρ (τ n)`);
  * the opening point is off the closed inner cap;
  * the next stop is the exit;
  * the cap decoder reads the true edge curve (`hD`).

The side conditions are no longer hypotheses. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace CapChain

theorem isCompact_halfBox (R : ℝ) : IsCompact {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} := by
  have h : {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} = {w : ℂ | 0 ≤ w.im} ∩ Metric.closedBall 0 R := by
    ext w
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const Complex.continuous_im)

/-- **The measurable map-back code on the compact cap box.** -/
theorem exists_capBox_code (o : Opening) (hz : 0 < o.z.im) {R : ℝ} (hR0 : 0 ≤ R) :
    ∃ F : Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}, Sph), Measurable F ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R},
          F c x = e.inv s (pt (o.f (value (x : Sph)))) := by
  have hK : IsCompact (pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}) :=
    (isCompact_halfBox R).image OnePoint.continuous_coe
  have h0K : pt 0 ∈ pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} :=
    ⟨0, ⟨by simp, by simpa using hR0⟩, rfl⟩
  refine MapBack.exists_mapBack_code o hz hK ⟨pt 0, h0K⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, rfl, hw.1⟩

/-- **The side conditions `hne` and `hK` at a stop**, with a bound `R` for the closed inner cap
that depends only on the nest. -/
theorem side_of_bound (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid) {R : ℝ}
    (hR : ∀ x ∈ closure (points N.inner.inside), ‖x‖ ≤ R) {r : Radial} (hv : r.valid)
    (hl : r.life = ⊤) (h0 : r.tip 0 = cis o.a.w) :
    ∃ hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage,
      ∀ u, MapBack.edgeRaw o N r (CapTrap.continuous_tip hv hl) hne u ∈
        pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} := by
  have h0P : r.tip 0 ≠ o.poleImage := h0 ▸ CapTrap.cis_w_ne_poleImage o hz
  have h00 : o.inv (r.tip 0) ∈ closure (points N.inner.inside) := by
    rw [h0, CapTrap.inv_cis_w o hz]
    exact zero_mem_closure_points hN
  have hb := CapTrap.before_exit o hz N hN hv hl h0P h00
  refine ⟨fun t ht => (hb t ht).1, fun u => ?_⟩
  have hle := MapBack.toNNReal_mul_le (o.exitClock N r) u
  obtain ⟨hP, hm⟩ := hb _ hle
  exact ⟨o.inv (r.tip ((o.exitClock N r : ℝ) * (u : ℝ)).toNNReal),
    ⟨OpeningLift.im_inv_nonneg o hz (MapBack.tip_norm_le_one hv hl _) hP, hR _ hm⟩, rfl⟩

/-- **The chain identity at a cap stop, side conditions discharged.** -/
theorem chainState_succ_of_stop {U W : Window} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) {R : ℝ} {F : Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}, Sph)}
    (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    (hR : ∀ x ∈ closure (points N.inner.inside), ‖x‖ ≤ R)
    (hzN : o.z ∉ closure (points N.inner.inside))
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R},
          F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) (n : ℕ) (ρ : ℝ)
    (ho : o.a = e.lifted ρ (τ n))
    (hnext : τ (n + 1) = τ n + (o.exitClock N (e.inward (τ n)) : ℝ))
    (h : Fld U)
    (hD : D (pullAdd W (E (CapStepState.chainState e τ n)) (g (CapStepState.chainState e τ n)) h) =
      o.toEdge N (e.inward (τ n))) :
    CapStepState.chainState e τ (n + 1) =
      capStepDecoder (U := U) E g D F (h, CapStepState.chainState e τ n) := by
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg (τ n)
  have h0 : (e.inward (τ n)).tip 0 = cis o.a.w := by
    rw [ho]
    exact CapExit.inward_tip_zero hg (τ n) ρ
  obtain ⟨hne, hK⟩ := side_of_bound o hz N hN hR hv hl h0
  exact CapStepState.chainState_succ E g D o hz N hFe hg hτ n hnext hne hK
    (CapExit.edge_clock_pos o hz N hN hv hl hW h0 hzN hne) h hD

end CapChain

end IGBlueprint.Lib.N27_1
