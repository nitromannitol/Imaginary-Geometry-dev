import IGBlueprint.Lib.N36_3CutPhi

/-!
# Node 36.3: the chart at a restart

A branch is restarted at a time `τ` where the gap of its force mark is `b`. The bare branch to
`u'` which is the rest of the driver turned is carried back by one map of the half plane. The map
is continuous on the closed half plane, injective inside, and it sends the point at infinity, the
force point of the new branch, to the force point of the old branch, which is the birth point of
the excursion running at `τ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_3

/-- The chart at the time `τ` of a branch with target `u0`, onto the branch with target `u'`. -/
def chartAt (W : Angle) (τ : ℝ≥0) (b : ℝ) (u0 u' : ℂ) (y : Sph) : Sph :=
  diskToHalf u0 (pt (radialInv W τ (cis (W τ - b) * backDisk u' y)))

/-- The point at infinity is sent to the point at the angle `W τ - b` of the boundary. -/
theorem chartAt_pole (W : Angle) (τ : ℝ≥0) (b : ℝ) (u0 u' : ℂ) :
    chartAt W τ b u0 u' pole = diskToHalf u0 (pt (radialInv W τ (cis (W τ - b)))) := by
  have h : backDisk u' pole = 1 := rfl
  rw [chartAt, h, mul_one]

/-- With `b` the gap of mark `j`, that angle is the angle of the mark. -/
theorem chartAt_pole_mark (r : Radial) (τ : ℝ≥0) (j : ℕ) (u0 u' : ℂ) :
    chartAt r.W τ (gapAt r j τ) u0 u' pole =
      diskToHalf u0 (pt (radialInv r.W τ (cis (r.V j τ)))) := by
  have h : cis (r.W τ - gapAt r j τ) = cis (r.V j τ) := by
    unfold cis gapAt fullTurn
    have e : ((r.W τ - (r.W τ + 2 * π - r.V j τ) : ℝ) : ℂ) * Complex.I =
        (r.V j τ : ℂ) * Complex.I - 2 * π * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [chartAt_pole, h]

/-- The properties of the chart and the curve after the restart. -/
theorem chart_follow {u0 u' : ℂ} (hu0 : u0 ∈ H) (hu' : u' ∈ H) {r rb : Radial} {τ : ℝ≥0} {b : ℝ}
    (hr : r.resume τ) (hW : Continuous r.W) (hg : diskGenerated r.W τ) (hl : r.life = ⊤)
    (hrbl : rb.life = ⊤) (hrbv : rb.valid) (hrbW : ∀ t, rb.W t = r.W (τ + t) - r.W τ + b) :
    let Φ := chartAt r.W τ b u0 u'
    ContinuousOn Φ (closure half) ∧ MapsTo Φ (closure half) (closure half) ∧ InjOn Φ half ∧
      (∀ x ∈ closure half \ half, Φ x ∉ Φ '' half) ∧
      ∀ t, diskToHalf u0 (pt (r.tip (τ + t))) = Φ (diskToHalf u' (pt (rb.tip t))) := by
  intro Φ
  obtain ⟨p1, p2, p3, p4⟩ := cutMap_props hu0 hu' hg (r.W τ - b)
  refine ⟨p1, p2, p3, p4, fun t => ?_⟩
  have hc : Continuous rb.W := by
    have e : rb.W = fun s => r.W (τ + s) - r.W τ + b := funext hrbW
    rw [e]
    exact ((hW.comp (continuous_const.add continuous_id)).sub continuous_const).add
      continuous_const
  have htg : diskGenerated rb.W t := hrbv.2 t (by rw [hrbl]; exact ENNReal.coe_lt_top)
  have e : (r.rest τ).W = fun s => rb.W s + (r.W τ - b) := by
    funext s
    show r.W (τ + s) = rb.W s + (r.W τ - b)
    rw [hrbW s]
    ring
  have h1 : (r.rest τ).tip t = cis (r.W τ - b) * rb.tip t := by
    show radialTip (r.rest τ).W t = cis (r.W τ - b) * radialTip rb.W t
    rw [e]
    exact tip_turn hc htg _
  have h2 := (hr t (by rw [hl]; exact ENNReal.coe_lt_top)).1
  show diskToHalf u0 (pt (r.tip (τ + t))) = diskToHalf u0 (pt (radialInv r.W τ
    (cis (r.W τ - b) * backDisk u' (diskToHalf u' (pt (rb.tip t))))))
  rw [backDisk_diskToHalf hu' (norm_tip_le hrbl hrbv t), ← h1, h2]
  rfl

end IGBlueprint.Lib.N36_3
