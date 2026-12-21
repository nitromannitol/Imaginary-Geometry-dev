import IGBlueprint.Lib.N4_1SlabAdapted
import IGBlueprint.Lib.N4_1SlabRegular
import IGBlueprint.Lib.N4_1SlabMotion
import IGBlueprint.Lib.N4_1SlabTilt

/-! Local covariance of the shared Loewner system on the stopped collar.
The new experiment lives on the original sample space with an equivalent
probability, and the new filtration is the actual inverse-clock filtration. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
open InteractingSLE.ZhanGT4

variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {P : Measure Ω}
    {q K C c : ℝ} {b : ι → ℝ} {R : Ω → ℝ → ℝ}
    {p : ∀ ω, SharedSlab ι (σ ω)} {β : ℝ≥0 → Ω → ℝ}

theorem local_system (hq : 0 < q) (hK : 1 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (ha : Observed 𝓕 p R) (h : ∀ ω, (p ω).Bounds q b (R ω) K C c)
    (hR : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ)))
    {L A : ℝ} (hl : 0 ≤ L) (he : ∀ ω, ∀ u ∈ Icc 0 (σ ω : ℝ), |(p ω).correction q b (R ω) u| ≤ L)
    (hb : ∀ t ω, |β (min t (σ ω)) ω| ≤ A) (hcap : ∀ ω, A + L*(σ ω : ℝ) ≤ K)
    (hw : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, (p ω).w t = Real.sqrt q * β t ω +
      ∫ u in (0 : ℝ)..t, (∑ i, b i / ((p ω).w u - (p ω).v u i)) + R ω u) :
    let J := fun ω (t : ℝ≥0) => (p ω).s (cut (σ ω) t) + ((t : ℝ) - cut (σ ω) t)
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock J u))
        (hmono : ∀ u v, u ≤ v → ∀ ω, invClock J u ω ≤ invClock J v ω)
        (B : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) B Q ∧
      (∀ ω, Continuous (B · ω)) ∧
      (∀ ω, ∀ u ∈ Icc 0 ((p ω).s (σ ω)), (p ω).W u =
        (p ω).W 0 + Real.sqrt q * B u.toNNReal ω +
          ∫ v in (0 : ℝ)..u, ∑ i, b i / ((p ω).W v - (p ω).V v i)) ∧
      ∀ ω i, let s := (p ω).s (σ ω)
             let V := fun u => (p ω).V u i
             let W := (p ω).W
             IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 s ∧
             (∀ u ∈ Icc 0 s, V u = V 0 + ∫ y in (0 : ℝ)..u, 2/(V y-W y)) ∧
             ∀ᵐ u : ℝ, u ∈ Icc 0 s → W u ≠ V u := by
  have hd (ω : Ω) := (p ω).correction_cont q b (hR ω)
  obtain ⟨Q,hQ,M,hM,hMc,hMK,heq⟩ := tilt hβ hβc h (ha.drift q b) hd hl he hb hcap
  have hp : ∀ᵐ ω ∂Q, Nonempty (ChartPathData (fun t => M (min t (σ ω)) ω)
      (fun t => M (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω))) ((p ω).innovation q b)
      (fun t => (p ω).a (cut (σ ω) t)) (fun t => (p ω).curvature q (cut (σ ω) t)) K C) := by
    apply hQ.ac.ae_le
    filter_upwards [hw] with ω hw
    exact (h ω).to_data hq ((hR ω).intervalIntegrable_of_Icc (σ ω).coe_nonneg) (hd ω) (hMc ω) hw (heq ω)
  obtain ⟨hτ,hmono,B,hB,hBc,hW⟩ := image_motion hq hK hC hc hc1 (ha.chart q b) h hM hMc hMK hp
  exact ⟨Q,hQ,hτ,hmono,B,hB,hBc,hW,fun ω i => (p ω).image_force i⟩

end IGBlueprint.Lib.N4_1.SharedSlab
