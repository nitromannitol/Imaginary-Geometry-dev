import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N27_1CapTrap

/-! Node 27.1 (board draft, igc-c2): **the cap edge curve is measurable in its data.**

The edge curve of a cap step is `Curve.ofFun (t ↦ pt (ι (radialTip W (κ t))))`, the radial tip of
the driver `W` read through an opening inverse `ι` up to the clock `κ` (`Opening.toEdge`).

* `measurable_tip_at`: for a family `(W ω, κ ω)` with Lib's measurable tip `N20_1T.tipM` correct up
  to `κ ω` and the tip continuous on `[0, κ ω]`, the tip at the random time `κ ω · t` is measurable
  in `ω`. It is the limit of `tipM` at the countably valued times `⌊n κ t⌋ / n ≤ κ t`, so no joint
  measurability of the tip in time and driver is used.
* `measurable_edge`: when moreover `ι ω` is continuous at the tips, the edge curve
  is measurable in `ω` (as Lib `N22_1.measurable_prefixRead`: a raw curve with measurable
  evaluations, then `CurveBorel.continuous_ofRaw`, `N1_2.ofFun_eq_ofRaw`).
* `measurable_toEdge`: the cap edge curve `(o ω).toEdge N (r ω)` is measurable on a set where,
  up to the exit clock, the driver is continuous and generates, the tip is continuous, and the tip
  avoids the opening's pole image. Only the path up to the exit clock is used, as needed for exit
  rays frozen after their exit time.
* `edge_conditions_of_valid`: these conditions for a valid radial path of infinite life starting
  at the opening's tip angle (`CapTrap.bound_before_exit_of_start`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [local instance] N24_5.sph_borel'

namespace EdgeRead

variable {Ω : Type} [MeasurableSpace Ω]

/-- The countably valued approximating times. -/
def apx (u : ℝ) (n : ℕ) : ℝ≥0 := (((⌊u * n⌋₊ : ℕ) : ℝ) / n).toNNReal

theorem apx_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : (apx u n : ℝ) ≤ u := by
  unfold apx
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [hu]
  · rw [div_le_iff₀ (by exact_mod_cast hn)]
    exact Nat.floor_le (mul_nonneg hu (Nat.cast_nonneg n))

theorem tendsto_apx {u : ℝ} (hu : 0 ≤ u) : Tendsto (apx u) atTop (𝓝 u.toNNReal) := by
  have h : Tendsto (fun n : ℕ => ((⌊u * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop
  exact (continuous_real_toNNReal.tendsto u).comp h

set_option maxHeartbeats 4000000 in
/-- **The tip at a random time is measurable**, from the measurable tip at countably many times. -/
theorem measurable_tip_at {W : Ω → Angle} (hW : Measurable W) {κ : Ω → ℝ≥0}
    (hκ : Measurable κ)
    (htipM : ∀ ω, ∀ u ≤ κ ω, N20_1T.tipM u (W ω) = radialTip (W ω) u)
    (hcont : ∀ ω, ContinuousOn (radialTip (W ω)) (Iic (κ ω))) (t : unitInterval) :
    Measurable fun ω => radialTip (W ω) (((κ ω : ℝ) * t).toNNReal) := by
  have hu0 : ∀ ω : Ω, 0 ≤ (κ ω : ℝ) * t := fun ω => mul_nonneg (NNReal.coe_nonneg (κ ω)) t.2.1
  have hule : ∀ ω : Ω, ((κ ω : ℝ) * t).toNNReal ≤ κ ω := by
    intro ω
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hu0 ω)]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg (κ ω)) t.2.2
  have hapx : ∀ ω : Ω, ∀ n, apx ((κ ω : ℝ) * t) n ≤ κ ω := by
    intro ω n
    rw [← NNReal.coe_le_coe]
    exact (apx_le (hu0 ω) n).trans (by
      have := hule ω
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hu0 ω)] at this
      exact this)
  have hm : ∀ n : ℕ, Measurable fun ω => N20_1T.tipM (apx ((κ ω : ℝ) * t) n) (W ω) := by
    intro n
    have hf : Measurable fun p : ℕ × Ω => N20_1T.tipM (((p.1 : ℝ) / n).toNNReal) (W p.2) :=
      measurable_from_prod_countable_right fun k => by
        show Measurable fun ω => N20_1T.tipM (((k : ℝ) / n).toNNReal) (W ω)
        exact (N20_1T.measurable_tipM (((k : ℝ) / n).toNNReal)).comp hW
    have hk : Measurable fun ω : Ω => ⌊(κ ω : ℝ) * t * n⌋₊ :=
      Nat.measurable_floor.comp
        (((measurable_coe_nnreal_real.comp hκ).mul_const _).mul_const _)
    show Measurable fun ω : Ω =>
      N20_1T.tipM ((((⌊(κ ω : ℝ) * t * n⌋₊ : ℕ) : ℝ) / n).toNNReal) (W ω)
    have h2 := hf.fun_comp (hk.prodMk measurable_id)
    exact h2
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω => ?_)
  have hlim : Tendsto (fun n => radialTip (W ω) (apx ((κ ω : ℝ) * t) n)) atTop
      (𝓝 (radialTip (W ω) (((κ ω : ℝ) * t).toNNReal))) :=
    ((hcont ω) _ (hule ω)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_apx (hu0 ω), Eventually.of_forall fun n => hapx ω n⟩)
  refine hlim.congr fun n => ?_
  exact (htipM ω _ (hapx ω n)).symm

/-- The edge function of the data. -/
def edgeFun (W : Ω → Angle) (κ : Ω → ℝ≥0) (ι : Ω → ℂ → ℂ) (ω : Ω) (t : ℝ) : Sph :=
  pt (ι ω (radialTip (W ω) (((κ ω : ℝ) * t).toNNReal)))

theorem continuous_edgeFun {W : Ω → Angle} {κ : Ω → ℝ≥0} {ι : Ω → ℂ → ℂ} {ω : Ω}
    (hcont : ContinuousOn (radialTip (W ω)) (Iic (κ ω)))
    (hι : ∀ u ≤ κ ω, ContinuousAt (ι ω) (radialTip (W ω) u)) :
    Continuous fun t : unitInterval => edgeFun W κ ι ω t := by
  have hu0 : ∀ t : unitInterval, 0 ≤ (κ ω : ℝ) * t := fun t => mul_nonneg (NNReal.coe_nonneg (κ ω)) t.2.1
  have hule : ∀ t : unitInterval, ((κ ω : ℝ) * t).toNNReal ≤ κ ω := by
    intro t
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hu0 t)]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg (κ ω)) t.2.2
  have htime : Continuous fun t : unitInterval => ((κ ω : ℝ) * t).toNNReal :=
    continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : ContinuousAt (fun t : unitInterval => radialTip (W ω) (((κ ω : ℝ) * t).toNNReal)) t :=
    (hcont _ (hule t)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨htime.continuousAt.tendsto, Eventually.of_forall fun t' => hule t'⟩)
  have h2 := (hι _ (hule t)).comp_of_eq h1 rfl
  exact ContinuousAt.comp_of_eq OnePoint.continuous_coe.continuousAt h2 rfl

set_option maxHeartbeats 4000000 in
/-- **The edge curve is measurable.** -/
theorem measurable_edge {W : Ω → Angle} (hW : Measurable W) {κ : Ω → ℝ≥0}
    (hκ : Measurable κ) {ι : Ω → ℂ → ℂ} (hιm : Measurable fun p : Ω × ℂ => ι p.1 p.2)
    (htipM : ∀ ω, ∀ u ≤ κ ω, N20_1T.tipM u (W ω) = radialTip (W ω) u)
    (hcont : ∀ ω, ContinuousOn (radialTip (W ω)) (Iic (κ ω)))
    (hι : ∀ ω, ∀ u ≤ κ ω, ContinuousAt (ι ω) (radialTip (W ω) u)) :
    Measurable fun ω => Curve.ofFun (edgeFun W κ ι ω) := by
  let raw : Ω → RawCurve := fun ω =>
    ⟨fun t => edgeFun W κ ι ω t, continuous_edgeFun (hcont ω) (hι ω)⟩
  have hraw : Measurable raw := by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    show Measurable fun ω => pt (ι ω (radialTip (W ω) (((κ ω : ℝ) * t).toNNReal)))
    exact OnePoint.continuous_coe.measurable.comp
      (hιm.comp (measurable_id.prodMk (measurable_tip_at hW hκ htipM hcont t)))
  have heq : (fun ω => Curve.ofFun (edgeFun W κ ι ω)) = fun ω => Curve.ofRaw (raw ω) := by
    funext ω
    exact N1_2.ofFun_eq_ofRaw fun u => rfl
  rw [heq]
  exact CurveBorel.continuous_ofRaw.measurable.comp hraw

/-- **The cap edge curve is measurable** in the opening and the radial path, given measurable
driver, exit clock and opening inverse, and, up to the exit clock only, a generated continuous
tip avoiding the opening's pole image. -/
theorem measurable_toEdge {S : Set Ω} {o : Ω → Opening} {r : Ω → Radial} {N : Nest}
    (hW : Measurable fun ω : S => (r ω.1).W)
    (hκ : Measurable fun ω : S => (o ω.1).exitClock N (r ω.1))
    (hinv : Measurable fun q : S × ℂ => (o q.1.1).inv q.2)
    (hgood : ∀ ω ∈ S, Continuous (r ω).W ∧
      (∀ u ≤ (o ω).exitClock N (r ω), diskGenerated (r ω).W u) ∧
      ContinuousOn (r ω).tip (Iic ((o ω).exitClock N (r ω))) ∧
      ∀ u ≤ (o ω).exitClock N (r ω), (r ω).tip u ≠ (o ω).poleImage) :
    Measurable fun ω : S => (o ω.1).toEdge N (r ω.1) := by
  have htipM : ∀ ω : S, ∀ u ≤ (o ω.1).exitClock N (r ω.1),
      N20_1T.tipM u (r ω.1).W = radialTip (r ω.1).W u := fun ω u hu =>
    N20_1T.tipM_eq (hgood ω.1 ω.2).1 ((hgood ω.1 ω.2).2.1 u hu)
  have hcont : ∀ ω : S,
      ContinuousOn (radialTip (r ω.1).W) (Iic ((o ω.1).exitClock N (r ω.1))) := fun ω =>
    (hgood ω.1 ω.2).2.2.1
  have hι : ∀ ω : S, ∀ u ≤ (o ω.1).exitClock N (r ω.1),
      ContinuousAt (o ω.1).inv (radialTip (r ω.1).W u) := fun ω u hu =>
    OpeningLift.continuousAt_inv (o ω.1) ((hgood ω.1 ω.2).2.2.2 u hu)
  exact measurable_edge (Ω := S) (W := fun ω : S => (r ω.1).W)
    (κ := fun ω : S => (o ω.1).exitClock N (r ω.1)) (ι := fun ω : S => (o ω.1).inv)
    hW hκ hinv htipM hcont hι

/-- The side conditions of `measurable_toEdge` for a valid radial path of infinite life starting
at the opening's tip angle (`CapTrap.bound_before_exit_of_start`). -/
theorem edge_conditions_of_valid {o : Opening} {r : Radial} {N : Nest} (hN : N.inner.valid)
    (hz : 0 < o.z.im) (hv : r.valid) (hl : r.life = ⊤) (hc : Continuous r.W)
    (h0 : r.tip 0 = cis o.a.w) :
    Continuous r.W ∧ (∀ u ≤ o.exitClock N r, diskGenerated r.W u) ∧
      ContinuousOn r.tip (Iic (o.exitClock N r)) ∧ ∀ u ≤ o.exitClock N r, r.tip u ≠ o.poleImage := by
  obtain ⟨R, hR⟩ := CapTrap.bound_before_exit_of_start o hz N hN hv hl h0
  exact ⟨hc, fun u _ => hv.2 u (by rw [hl]; exact ENNReal.coe_lt_top),
    (CapTrap.continuous_tip hv hl).continuousOn, fun u hu => (hR u hu).1⟩

end EdgeRead

end IGBlueprint.Lib.N27_1
