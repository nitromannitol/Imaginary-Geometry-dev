import IGBlueprint.Lib.N24_1FinLaw

/-!
# Node 24.1: the opened path is a measurable function of the radial path

On the measurable set of a `GSet` the opened path `o.cut` agrees with a Borel map (`exists_cutM`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N20_1T

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

variable {o : Opening} {q μ : ℝ} {J : Measure DiskPair}

/-- The exit time on the good set. -/
def exT (A : GSet q μ o J) (r : Radial) : ℝ≥0 := if r ∈ A.G then o.time r else 0

theorem measurable_exT (A : GSet q μ o J) (g : Geo o) : Measurable (exT A) := by
  refine measurable_of_Ioi fun t => ?_
  have e : exT A ⁻¹' Ioi t = A.G ∩ (fun r : Radial => r.W) ⁻¹' Esc o t := by
    ext r
    by_cases hr : r ∈ A.G
    · simp only [mem_preimage, mem_Ioi, exT, hr, if_true, mem_inter_iff, true_and]
      exact ((A.good r hr).reg.mem_Esc g t).symm
    · simp only [mem_preimage, mem_Ioi, exT, hr, if_false, mem_inter_iff, false_and, iff_false,
        not_lt]
      exact zero_le
  rw [e]
  exact A.meas.inter (measurable_W (measurableSet_Esc t))

/-- The dyadic time below. -/
def flr (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℝ≥0) / 2 ^ n

theorem tendsto_flr (t : ℝ≥0) : Tendsto (fun n => flr n t) atTop (𝓝 t) := by
  have h2 : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => pow_pos two_pos n
  have hlim : Tendsto (fun n : ℕ => t - (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 t) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 0) := by
      simp only [one_div, ← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun n => ?_) fun n => ?_
  · show t - 1 / 2 ^ n ≤ flr n t
    rw [tsub_le_iff_right, flr, ← add_div, le_div_iff₀ (h2 n), mul_comm]
    exact (Nat.lt_floor_add_one _).le
  · show flr n t ≤ t
    rw [flr, div_le_iff₀ (h2 n), mul_comm]
    exact Nat.floor_le (by positivity)

theorem measurable_dy {F : ℝ≥0 → Radial → ℂ} (hF : ∀ t, Measurable (F t)) {T : Radial → ℝ≥0}
    (hT : Measurable T) (n : ℕ) : Measurable fun r => F (flr n (T r)) r := by
  have hG : Measurable fun p : Radial × ℕ => F ((p.2 : ℝ≥0) / 2 ^ n) p.1 :=
    measurable_from_prod_countable_left fun k => hF ((k : ℝ≥0) / 2 ^ n)
  exact hG.comp (measurable_id.prodMk (Nat.measurable_floor.comp (hT.const_mul _)))

theorem measurable_tipW (t : ℝ≥0) : Measurable fun r : Radial => tipM t r.W :=
  (measurable_tipM t).comp measurable_W

/-- The opened point at a fraction of the exit time. -/
def ptC (A : GSet q μ o J) (u : I) (r : Radial) : Sph :=
  if r ∈ A.G then pt (o.inv (radialTip r.W ((o.time r : ℝ) * u).toNNReal)) else pt 0

theorem measurable_ptC (A : GSet q μ o J) (g : Geo o) (u : I) : Measurable (ptC A u) := by
  have hT : Measurable fun r => (exT A r) * (u : ℝ).toNNReal := (measurable_exT A g).mul_const _
  have h1 : Measurable fun r => if r ∈ A.G then
      radialTip r.W ((o.time r : ℝ) * u).toNNReal else 0 := by
    refine measurable_of_tendsto_metrizable (f := fun n r => if r ∈ A.G then
      tipM (flr n (exT A r * (u : ℝ).toNNReal)) r.W else 0) (fun n => ?_) ?_
    · exact Measurable.ite A.meas (measurable_dy measurable_tipW hT n) measurable_const
    · rw [tendsto_pi_nhds]
      intro r
      by_cases hr : r ∈ A.G
      · have h := (A.good r hr).reg
        simp only [hr, if_true, exT, h.tipM_eq']
        have e : ((o.time r : ℝ) * u).toNNReal = o.time r * (u : ℝ).toNNReal := by
          rw [Real.toNNReal_mul (o.time r).coe_nonneg, Real.toNNReal_coe]
        rw [e]
        exact (h.tip_cont.tendsto _).comp (tendsto_flr _)
      · simp only [hr, if_false]
        exact tendsto_const_nhds
  have h2 : ptC A u = fun r => if r ∈ A.G then pt (o.inv (if r ∈ A.G then
      radialTip r.W ((o.time r : ℝ) * u).toNNReal else 0)) else pt 0 := by
    funext r
    by_cases hr : r ∈ A.G <;> simp [ptC, hr]
  rw [h2]
  exact Measurable.ite A.meas (PathMeasurable.measurable_pt.comp (measurable_inv.comp h1))
    measurable_const

theorem continuous_open {r : Radial} (h : Reg o r) (g : Geo o) : Continuous fun u : I =>
    pt (o.inv (radialTip r.W ((o.time r : ℝ) * u).toNNReal)) := by
  refine (OnePoint.continuous_coe (X := ℂ)).comp (continuous_iff_continuousAt.2 fun u => ?_)
  have hc : Continuous fun u : I => ((o.time r : ℝ) * u).toNNReal :=
    continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)
  have hle : ((o.time r : ℝ) * u).toNNReal ≤ o.time r :=
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right (o.time r).coe_nonneg u.2.2)
  have hne := (h.exit_spec g.z_big g.R_pos).2.2.2 _ hle
  have h1 : ContinuousAt (fun s => o.inv (radialTip r.W s)) ((o.time r : ℝ) * u).toNNReal := by
    unfold Opening.inv
    exact ((h.tip_cont.continuousAt.mul continuousAt_const).sub continuousAt_const).div
      (h.tip_cont.continuousAt.sub continuousAt_const) (sub_ne_zero.2 hne)
  exact ContinuousAt.comp (f := fun u : I => ((o.time r : ℝ) * u).toNNReal) h1 hc.continuousAt

/-- **The opened path as a Borel map.** -/
theorem exists_cutM (A : GSet q μ o J) (g : Geo o) :
    ∃ c : Radial → Curve, Measurable c ∧ ∀ r ∈ A.G, c r = o.cut r := by
  set R : Radial → RawCurve := fun r => if h : r ∈ A.G then
    ⟨_, continuous_open (A.good r h).reg g⟩ else ⟨fun _ => pt 0, continuous_const⟩ with hR
  have hRe : ∀ r u, R r u = ptC A u r := fun r u => by
    by_cases hr : r ∈ A.G
    · simp only [hR, ptC, hr, dif_pos, if_true]; rfl
    · simp only [hR, ptC, hr, dif_neg, if_false, not_false_eq_true]; rfl
  have hRm : Measurable R := ContinuousMap.measurable_iff_eval.2 fun u => by
    simp only [hRe]; exact measurable_ptC A g u
  refine ⟨fun r => Curve.ofRaw (R r), continuous_ofRaw.measurable.comp hRm, fun r hr => ?_⟩
  refine (N1_2.ofFun_eq_ofRaw fun u => ?_).symm
  rw [hRe, ptC, if_pos hr]
  rfl

end IGBlueprint.Lib.N24_1Fin
