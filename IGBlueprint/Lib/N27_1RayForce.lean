import IGBlueprint.Lib.N23_1StationaryLawLift
import IGBlueprint.Lib.N20_0GapRestart
import IGBlueprint.Lib.N20_0GapShifts
import IGBlueprint.Lib.ChartRad
import IGBlueprint.Lib.GapContraction

/-! Node 27.1 (board draft, igc-c2): **the force point of the original ray law is in integral
form from every time.**

`ae_forceFrom_rayLaw`: for a good seed, almost surely under `p.rayLaw`, for every real `s` the
following hold (`ForceFrom e s`):
* the separator `X (s + ·)` is continuous and has `noCollisionTime` on every horizon;
* `V (s + t) − V s = cotInt (X (s + ·)) t` for all `t ≥ 0`.

This is the input of `ForceUniqueAE`/`ForceReader` at every chain stop, random stops included.

The proof:
* `forceFrom_of_goodGap` (pathwise algebra). In Lib's entrance construction the driver is
  `U = θ + 2/(ρ+2) (√q B + qμ t) − ρ/(ρ+2) X` (`N20_0.phaseDriver`, normalized by a constant). If
  the separator is a gap solution from `s` (`OneRad.GoodGap`), then `V = U + X` has increment
  exactly `cotInt X`.
* `forceFrom_of_le`: the integral form from `r` gives it from every later `s`, via
  `N20_0.noCollisionTime_shift` and `ChartRad.cotInt_split`.
* `ae_forceFrom_raw`: `N20_0.ae_entranceGap_goodFrom` at all rational starts.
* `ae_forceFrom_rayLaw`: `p.rayLaw` is the law of the measurable entrance version
  (`N20_0.planeLaw_unique`), and the event transfers through its measurable left inverse
  (`RadTransfer.ae_map_of_leftInverse`), exactly as in Lib `N23_1.ae_inward_frontiers_rayLaw`.

No hypothesis beyond `p.good`; nothing from the 22.1 lane is needed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib N20_0 RadTransfer QuantumZipper.RS

namespace RayForce

/-- The force point is in integral form from the time `s`. -/
def ForceFrom (e : PlaneRay) (s : ℝ) : Prop :=
  Continuous (fun u : ℝ≥0 => e.X (s + u)) ∧ (∀ T : ℝ≥0, noCollisionTime (fun u => e.X (s + u)) T) ∧
    ∀ t : ℝ≥0, e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t

/-- **Pathwise: a gap solution from `s` puts the entrance force point in integral form.** -/
theorem forceFrom_of_goodGap {q ρ μ θ : ℝ} (hρ : -2 < ρ) {B X : ℝ → ℝ} {η : ℝ → ℂ} {s : ℝ}
    (hG : OneRad.GoodGap q ρ μ (X s) (fun u => B (s + u) - B s) (fun u : ℝ≥0 => X (s + u))) :
    ForceFrom ⟨normalizedPhaseDriver q ρ μ θ B X, X, η⟩ s := by
  obtain ⟨hc, -, hn, heq⟩ := hG
  refine ⟨hc, hn, fun t => ?_⟩
  have h : X (s + t) = X s - Real.sqrt q * (B (s + t) - B s) - q * μ * t +
      (ρ + 2) / 2 * cotInt (fun u : ℝ≥0 => X (s + u)) t := heq t
  have hk : (ρ + 2) * (ρ + 2)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  show (normalizedPhaseDriver q ρ μ θ B X (s + t) + X (s + t)) -
      (normalizedPhaseDriver q ρ μ θ B X s + X s) = cotInt (fun u : ℝ≥0 => X (s + u)) t
  unfold normalizedPhaseDriver phaseDriver
  linear_combination (2 / (ρ + 2)) * h +
    (cotInt (fun u : ℝ≥0 => X (s + u)) t - (X (s + t) - X s)) * hk

/-- **The integral form passes to later starts.** -/
theorem forceFrom_of_le {e : PlaneRay} {r s : ℝ} (hrs : r ≤ s) (h : ForceFrom e r) :
    ForceFrom e s := by
  obtain ⟨G, hG⟩ : ∃ G : Angle, G = fun v : ℝ≥0 => e.X (r + v) := ⟨_, rfl⟩
  obtain ⟨hc, hn, hF⟩ := h
  rw [← hG] at hc hn hF
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, d = (s - r).toNNReal := ⟨_, rfl⟩
  have hdr : r + (d : ℝ) = s := by
    rw [hd, Real.coe_toNNReal _ (sub_nonneg.2 hrs)]
    ring
  have hshift : ∀ u : ℝ≥0, G (d + u) = e.X (s + u) := fun u => by
    rw [hG]
    show e.X (r + ((d + u : ℝ≥0) : ℝ)) = e.X (s + u)
    rw [NNReal.coe_add, ← add_assoc, hdr]
  have hfun : (fun u : ℝ≥0 => e.X (s + u)) = fun u => G (d + u) :=
    funext fun u => (hshift u).symm
  refine ⟨?_, fun T => ?_, fun t => ?_⟩
  · rw [hfun]
    exact hc.comp (continuous_const.add continuous_id)
  · rw [hfun]
    exact noCollisionTime_shift hn d T
  · have hci : ∀ t : ℝ≥0,
        IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 t := fun t => by
      have hi := GapContraction.intervalIntegrable_cot hc (hn t)
      exact hi
    have hsplit := ChartRad.cotInt_split hci d (r := (t : ℝ)) (NNReal.coe_nonneg t)
    rw [Real.toNNReal_coe] at hsplit
    have h1 := hF (d + t)
    have h2 := hF d
    have h1' : e.V (s + t) - e.V r = cotInt G (d + t) := by
      rw [← hdr, add_assoc, ← NNReal.coe_add]
      exact h1
    have h2' : e.V s - e.V r = cotInt G d := by
      rw [← hdr]
      exact h2
    have h3 : cotInt (fun u : ℝ≥0 => e.X (s + u)) t =
        ∫ v in (0 : ℝ)..t, Real.cot (G (d + v.toNNReal) / 2) := by
      unfold cotInt
      congr 1
      funext v
      rw [hshift]
    linarith [h1', h2', hsplit, h3]

/-- **Almost surely, the raw entrance ray is in integral form from every time.** -/
theorem ae_forceFrom_raw {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {W : Measure CPath}
    [IsProbabilityMeasure W] (hB : IsBrownianReal canonBM0 W) :
    ∀ᵐ p ∂((W.prod W).prod circleAngleLaw), ∀ s : ℝ, ForceFrom (rawEntranceRay q ρ μ p) s := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hG : ∀ᵐ ω ∂(W.prod W), ∀ r : ℚ,
      OneRad.GoodGap q ρ μ (entranceGap q ρ μ bilateralNoise ω r)
        (fun u => entranceFuture bilateralNoise r u ω)
        (fun u : ℝ≥0 => entranceGap q ρ μ bilateralNoise ω (r + u)) :=
    ae_all_iff.2 fun r =>
      ae_entranceGap_goodFrom hq hρ measurable_bilateralNoise continuous_bilateralNoise hBr r
  have hfst : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath)
      ((W.prod W).prod circleAngleLaw) (W.prod W) := measurePreserving_fst
  filter_upwards [ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hG)] with p hp
  intro s
  obtain ⟨r, hr⟩ := exists_rat_lt s
  refine forceFrom_of_le hr.le ?_
  exact forceFrom_of_goodGap (θ := phaseAngle p.2) (B := fun t => bilateralNoise t p.1)
    (X := entranceGap q ρ μ bilateralNoise p.1) hρ (hp r)

/-- **The original ray law: the force point is in integral form from every time, a.s.** -/
theorem ae_forceFrom_rayLaw {p : Seed} (hp : p.good) : ∀ᵐ e ∂p.rayLaw, ∀ s : ℝ, ForceFrom e s := by
  obtain ⟨W, hWp, hB, hW₀⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWp
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let P := (W.prod W).prod circleAngleLaw
  obtain ⟨R, hm, hc, he, hLeft, hg⟩ := exists_entranceRay_version (μ := p.μ) hp.1 hp.2 hB hW₀
  have hL := entranceRay_planeLaw hp.1 hp.2 hB hW₀ hm hc he hg
  have hEq : p.rayLaw = P.map R := planeLaw_unique hp.1 hp.2 (N24_5.planeLaw_rayLaw hp) hL
  have hraw := ae_forceFrom_raw (q := p.q) (ρ := p.ρ) (μ := p.μ) hp.1 hp.2 hB
  have hread := measurable_readEntranceSample p.q p.ρ p.μ
  let E := {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X ∧
    R (readEntranceSample p.q p.ρ p.μ a) = a}
  have hEm : MeasurableSet E := measurableSet_plane_fixed (hm.comp hread) (fun a => hc _)
  rw [hEq]
  apply ae_map_of_leftInverse hm hread hEm (fun _ h => h.2.2) ?_ ?_
  · filter_upwards [hLeft] with ω hω
    exact ⟨⟨(hc ω).1, (hc ω).2, by rw [hω]⟩, hω⟩
  · filter_upwards [hraw, he] with ω hω hh
    rwa [hh]

end RayForce

end IGBlueprint.Lib.N27_1
