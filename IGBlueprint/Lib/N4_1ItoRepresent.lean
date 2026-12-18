import IGBlueprint.Lib.N4_1ItoStoppedChart
import IGBlueprint.Lib.N4_1ItoBrownian

/-! Read the normalized moving chart on the image capacity clock.
The clock bounds only require the spatial derivative along the driver. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.ZhanGT4

theorem live_clock_speeds {r : ℝ≥0} {D I : ℝ≥0 → ℝ} {c K : ℝ}
    (hd : Continuous D)
    (hi : ∀ t ≤ r, I t = ∫ u in (0 : ℝ)..t, D u.toNNReal ^ 2)
    (hb : ∀ t ≤ r, c ≤ D t ^ 2 ∧ D t ^ 2 ≤ K)
    (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ r) :
    c * ((t : ℝ) - s) ≤ I t - I s ∧ I t - I s ≤ K * ((t : ℝ) - s) := by
  have hc : Continuous (fun u : ℝ => D u.toNNReal ^ 2) :=
    (hd.comp continuous_real_toNNReal).pow 2
  rw [hi t ht,hi s (hst.trans ht),intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable (μ := volume) _ _) (hc.intervalIntegrable (μ := volume) _ _)]
  have hst' : (s : ℝ) ≤ t := hst
  have h (u : ℝ) (hu : u ∈ Icc (s : ℝ) t) : u.toNNReal ≤ r :=
    (Real.toNNReal_le_toNNReal hu.2).trans (by simpa using ht)
  constructor
  · have h' := intervalIntegral.integral_mono_on hst'
      (intervalIntegrable_const (c := c)) (hc.intervalIntegrable (μ := volume) _ _)
      (fun u hu => (hb _ (h u hu)).1)
    simpa [intervalIntegral.integral_const,mul_comm] using h'
  · have h' := intervalIntegral.integral_mono_on hst'
      (hc.intervalIntegrable (μ := volume) _ _) (intervalIntegrable_const (c := K))
      (fun u hu => (hb _ (h u hu)).2)
    simpa [intervalIntegral.integral_const,mul_comm] using h'

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B G D H I : ℝ≥0 → Ω → ℝ} {K C c : ℝ} {σ : Ω → ℝ≥0}

theorem moving_chart_representation (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hk : 1 ≤ K) (hc : 0 ≤ C) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
    (hb : ∀ t ω, |B (min t (σ ω)) ω| ≤ K)
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hg : StronglyAdapted 𝓕 G) (hi : StronglyAdapted 𝓕 I)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hgK : ∀ t ω, |G t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hgc : ∀ ω, Continuous (G · ω)) (hdc : ∀ ω, Continuous (D · ω))
    (hgσ : ∀ t ω, G (min t (σ ω)) ω = G t ω)
    (hdσ : ∀ t ω, D (min t (σ ω)) ω = D t ω)
    (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hI : ∀ ω, ∀ t ≤ σ ω, I t ω = ∫ u in (0 : ℝ)..t, D u.toNNReal ω ^ 2)
    (hp : ∀ᵐ ω ∂P, Nonempty (ChartPathData (fun t => B (min t (σ ω)) ω)
       (fun t => B (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω))) (G · ω) (D · ω) (H · ω) K C))
    (hg0 : ∀ ω, G 0 ω = 0) (hic : ∀ ω, Continuous (I · ω))
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hs : ∀ ω, ∀ t ≤ σ ω, c ≤ D t ω ^ 2 ∧ D t ω ^ 2 ≤ K) :
    let C := fun ω (t : ℝ≥0) => I t ω + ((t : ℝ) - ↑(min t (σ ω)))
    ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock C u))
      (hmono : ∀ u v, u ≤ v → ∀ ω, invClock C u ω ≤ invClock C v ω)
      (W : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) W P ∧
      (∀ ω, Continuous (W · ω)) ∧ (∀ ω, ∀ t ≤ σ ω, W (I t ω).toNNReal ω = G t ω) := by
  have hm := stopped_chart_pair hB hBc hσ hk hc hσK hb hd hh hg hi hdK hhK hgK hiK
    hgc hdc hgσ hdσ hiσ hI hp
  have hspeed (ω : Ω) := live_clock_speeds (hdc ω) (hI ω) (hs ω)
  have hi0 (ω : Ω) : I 0 ω = 0 := by rw [hI ω 0 (bot_le)];simp
  exact stopped_chart_brownian hB hBc hσ hm.1 hm.2 hgc hic hi hgσ hiσ hgK hiK hb hσK
    hg0 hi0 hc0 hc1 (zero_le_one.trans hk)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).1)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).2)

end IGBlueprint.Lib.N4_1
