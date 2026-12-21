import IGBlueprint.Lib.N4_1ItoRepresent
import IGBlueprint.Lib.N4_1LocalChartMartingales

/-! The image driver is Brownian after the chart capacity change
when finite local pathwise Taylor estimates hold. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.ZhanGT4

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B G D H I : ℝ≥0 → Ω → ℝ} {K c : ℝ} {σ : Ω → ℝ≥0}

theorem moving_local_chart_representation (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hk : 1 ≤ K) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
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
    (hp : ∀ᵐ ω ∂P, ∃ C J, 0 ≤ C ∧ 0 ≤ J ∧
      ControlledTrades (fun t ω => B (min t (σ ω)) ω)
        (fun t ω => B (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω)))
        (fun t ω => D t ω - 2*H t ω*B (min t (σ ω)) ω) H G C J ω)
    (hg0 : ∀ ω, G 0 ω = 0) (hic : ∀ ω, Continuous (I · ω))
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hs : ∀ ω, ∀ t ≤ σ ω, c ≤ D t ω ^ 2 ∧ D t ω ^ 2 ≤ K) :
    let C := fun ω (t : ℝ≥0) => I t ω + ((t : ℝ) - ↑(min t (σ ω)))
    ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock C u))
      (hmono : ∀ u v, u ≤ v → ∀ ω, invClock C u ω ≤ invClock C v ω)
      (W : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) W P ∧
      (∀ ω, Continuous (W · ω)) ∧ (∀ ω, ∀ t ≤ σ ω, W (I t ω).toNNReal ω = G t ω) := by
  have hm := stopped_local_chart_pair hB hBc hσ hk hσK hb hd hh hg hi hdK hhK hgK hiK
    hgc hdc hgσ hdσ hiσ hI hp
  have hspeed (ω : Ω) := live_clock_speeds (hdc ω) (hI ω) (hs ω)
  have hi0 (ω : Ω) : I 0 ω = 0 := by rw [hI ω 0 (bot_le)];simp
  exact stopped_chart_brownian hB hBc hσ hm.1 hm.2 hgc hic hi hgσ hiσ hgK hiK hb hσK
    hg0 hi0 hc0 hc1 (zero_le_one.trans hk)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).1)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).2)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.moving_local_chart_representation
