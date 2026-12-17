import IGBlueprint.Lib.N20_1ForceEvent
import IGBlueprint.Lib.N20_1Rotate

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1ForceEvent

open OneLaw OneUnique OneRad N20_1 N20_1Z

/-- The two starting angles can be coupled by using the same Brownian path and the
same angular gap. -/
theorem measure_le_of_rotate {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) {E F : Set Radial}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hrot : ∀ r s : Radial, r.life = ⊤ → r.valid → Continuous r.W →
      s.life = ⊤ → s.valid → Continuous s.W → s.W = (fun t => w + r.W t) → r ∈ E → s ∈ F) :
    OneRadial q ρ μ 0 x E ≤ OneRadial q ρ μ w x F := by
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := exists_goodBM
  let R := radProc q ρ μ 0 x B
  let S := radProc q ρ μ w x B
  have hRm : Measurable R := measurable_radProc hBm hBc hρ
  have hSm : Measurable S := measurable_radProc hBm hBc hρ
  have hmapR : OneRadial q ρ μ 0 x = P.map R := radial_eq_map hρ hx hB hBm hBc hB0
  have hmapS : OneRadial q ρ μ w x = P.map S := radial_eq_map hρ hx hB hBm hBc hB0
  have hgoodR := N20_1G.good hq (μ := μ) (w := 0) hρ hx
  have hgoodS := N20_1G.good hq (μ := μ) (w := w) hρ hx
  rw [hmapR] at hgoodR
  rw [hmapS] at hgoodS
  rw [hmapR, hmapS, Measure.map_apply hRm hE, Measure.map_apply hSm hF]
  apply measure_mono_ae
  filter_upwards [ae_of_ae_map hRm.aemeasurable hgoodR, ae_of_ae_map hSm.aemeasurable hgoodS,
     ae_fin_eq (q := q) (μ := μ) hB hBm hBc hρ hx] with ω hr hs hf he
  have hangle : (S ω).W = fun t => w + (R ω).W t := by
    funext t
    unfold S R radProc
    rw [if_pos hf.1, if_pos hf.1]
    simp only [build, zero_add]
    ring
  exact hrot _ _ hr.1 hr.2.1 hr.2.2.1 hs.1 hs.2.1 hs.2.2.1 hangle he

private theorem tipAvoid_rotate {r s : Radial} {w : ℝ} {ε : ℝ}
    (hrl : r.life = ⊤) (hrv : r.valid) (hrc : Continuous r.W)
    (hsl : s.life = ⊤) (hsv : s.valid) (hsc : Continuous s.W)
    (hw : s.W = fun t => w + r.W t) (hr : r ∈ tipAvoid (cis π) ε) :
    s ∈ tipAvoid (cis (w + π)) ε := by
  apply tipAvoid_of_eventually hsc hsv hsl
  filter_upwards [eventually_tip_avoid hrc hrv hrl hr] with t ht
  have hgenR := hrv.2 t (by rw [hrl]; exact ENNReal.coe_lt_top)
  have hgenS := hsv.2 t (by rw [hsl]; exact ENNReal.coe_lt_top)
  change ε ≤ ‖radialTip s.W t - cis (w + π)‖
  rw [hw] at hgenS ⊢
  rw [radialTip_rotate hrc hgenR w hgenS, ← cis_mul_cis, ← mul_sub, norm_mul, norm_cis, one_mul]
  exact ht

private theorem domainAvoid_rotate {r s : Radial} {w : ℝ} {ε : ℝ}
    (hrc : Continuous r.W) (hsc : Continuous s.W) (hw : s.W = fun t => w + r.W t)
    (hr : r ∈ domainAvoid (cis π) ε) :
    s ∈ domainAvoid (cis (w + π)) ε := by
  obtain ⟨t, ht⟩ := disjoint_of_domainAvoid hrc hr
  refine domainAvoid_of_disjoint hsc (t := (t : ℝ≥0)) (Set.disjoint_left.2 fun z hz hs => ?_)
  change z ∈ closure (radialDomain s.W t) at hs
  rw [hw, closure_radialDomain_rotate] at hs
  obtain ⟨u, hu, rfl⟩ := hs
  refine Set.disjoint_left.1 ht ?_ hu
  simpa only [Metric.mem_ball, dist_eq_norm, ← cis_mul_cis, ← mul_sub, norm_mul, norm_cis, one_mul]
    using hz

/-- The deterministic radius and positive probability in the antipodal screening event
are independent of the starting driver. -/
theorem exists_uniform_pos_tipAvoid {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∃ n : ℕ, ∃ p : ℝ≥0∞, 0 < p ∧ ∀ w : ℝ,
      p ≤ OneRadial q ρ μ w π (tipAvoid (cis (w + π)) (1 / ((n : ℝ) + 1))) := by
  obtain ⟨n, hn⟩ := exists_pos_tipAvoid (w := 0) (μ := μ) hq hρ
  simp only [zero_add] at hn
  refine ⟨n, _, hn, fun w => ?_⟩
  exact measure_le_of_rotate hq hρ ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    (measurableSet_tipAvoid _ _) (measurableSet_tipAvoid _ _)
    (fun _ _ => tipAvoid_rotate)

/-- Below the avoidance threshold the joint tip and target-domain event likewise has
a common radius and a uniform positive probability over all starting drivers. -/
theorem exists_uniform_pos_jointAvoid {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) :
    ∃ n : ℕ, ∃ p : ℝ≥0∞, 0 < p ∧ ∀ w : ℝ, let ε := 1 / ((n : ℝ) + 1); let z := cis (w + π)
      p ≤ OneRadial q ρ μ w π (tipAvoid z ε ∩ domainAvoid z ε) := by
  obtain ⟨n, hn⟩ := exists_pos_jointAvoid (w := 0) (μ := μ) hq hρ hρa
  simp only [zero_add] at hn
  refine ⟨n, _, hn, fun w => ?_⟩
  exact measure_le_of_rotate hq hρ ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    ((measurableSet_tipAvoid _ _).inter (measurableSet_domainAvoid _ _))
    ((measurableSet_tipAvoid _ _).inter (measurableSet_domainAvoid _ _))
    (fun _ _ hrl hrv hrc hsl hsv hsc hw hr =>
      ⟨tipAvoid_rotate hrl hrv hrc hsl hsv hsc hw hr.1, domainAvoid_rotate hrc hsc hw hr.2⟩)

end IGBlueprint.Lib.N20_1ForceEvent
