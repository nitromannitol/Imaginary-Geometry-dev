import IGBlueprint.Lib.N4_1SlabLaw
import IGBlueprint.Lib.N4_1AmbientChartCross
import IGBlueprint.Lib.N4_1LocalChartRepresentation

/-! Retain the tilted original innovation, its mixed bracket with the
stopped image innovation, and the exact image-clock Brownian read from
the actual reflected slab construction. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
open InteractingSLE.ZhanGT4 Semimart

variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {P : Measure Ω}
    {q K C c : ℝ} {b : ι → ℝ} {R : Ω → ℝ → ℝ}
    {p : ∀ ω, SharedSlab ι (σ ω)} {β : ℝ≥0 → Ω → ℝ}

theorem local_system_innovations (hq : 0 < q) (hK : 1 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (hβ : IsFilteredBrownianReal 𝓕 β P) (hβc : ∀ ω, Continuous (β · ω))
    (ha : Observed 𝓕 p R) (h : ∀ ω, (p ω).Bounds q b (R ω) K C c)
    (hR : ∀ ω, ContinuousOn (R ω) (Icc 0 (σ ω : ℝ)))
    {L A : ℝ} (hl : 0 ≤ L) (he : ∀ ω, ∀ u ∈ Icc 0 (σ ω : ℝ), |(p ω).correction q b (R ω) u| ≤ L)
    (hb : ∀ t ω, |β (min t (σ ω)) ω| ≤ A) (hcap : ∀ ω, A + L*(σ ω : ℝ) ≤ K)
    (hw : ∀ᵐ ω ∂P, ∀ t ≤ σ ω, (p ω).w t = Real.sqrt q * β t ω +
      ∫ u in (0 : ℝ)..t, (∑ i, b i / ((p ω).w u - (p ω).v u i)) + R ω u) :
    let J := fun ω (t : ℝ≥0) => (p ω).s (cut (σ ω) t) + ((t : ℝ) - cut (σ ω) t)
    ∃ Q : Measure Ω, MathFin.IsEquivProbMeasure P Q ∧
      ∃ M : ℝ≥0 → Ω → ℝ, IsFilteredBrownianReal 𝓕 M Q ∧ (∀ ω, Continuous (M · ω)) ∧
        (∀ t ω, |M (min t (σ ω)) ω| ≤ K) ∧
        (∀ ω, ∀ t ≤ σ ω, M t ω = β t ω + ∫ u in (0:ℝ)..t,(p ω).correction q b (R ω) u) ∧
        Martingale (fun t ω => (p ω).innovation q b t) 𝓕 Q ∧
        Martingale (fun t ω => (p ω).innovation q b t^2-(p ω).s (cut (σ ω) t)) 𝓕 Q ∧
        Martingale (fun t ω => (p ω).innovation q b t * M (min t (σ ω)) ω-
          ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),(p ω).a (cut (σ ω) u.toNNReal)) 𝓕 Q ∧
        ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock J u))
          (hmono : ∀ u v, u ≤ v → ∀ ω, invClock J u ω ≤ invClock J v ω)
          (B : ℝ≥0 → Ω → ℝ),
          IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) B Q ∧
          (∀ ω, Continuous (B · ω)) ∧
          (∀ ω, ∀ t ≤ σ ω, B ((p ω).s t).toNNReal ω = (p ω).innovation q b t) ∧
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
  let G := fun t ω => (p ω).innovation q b t
  let D := fun (t : ℝ≥0) ω => (p ω).a (cut (σ ω) t)
  let H := fun (t : ℝ≥0) ω => (p ω).curvature q (cut (σ ω) t)
  let I := fun (t : ℝ≥0) ω => (p ω).s (cut (σ ω) t)
  have hObs := ha.chart q b
  have hDK (t ω) : |D t ω| ≤ K := (h ω).slope_bound hK t
  have hHK (t ω) : |H t ω| ≤ K := (h ω).curvature _ (cut_mem _ t)
  have hGK (t ω) : |G t ω| ≤ K := (h ω).innovation_bound t
  have hIK (t ω) : |I t ω| ≤ K := (h ω).capacity_bound t
  have hGc (ω : Ω) : Continuous (G · ω) := (p ω).cont_innovation q b (p ω).image_cont
  have hDc (ω : Ω) : Continuous (D · ω) := (p ω).cont_slope
  have hGσ (t ω) : G (min t (σ ω)) ω = G t ω := by simp only [G,innovation,cut_cut]
  have hDσ (t ω) : D (min t (σ ω)) ω = D t ω := by simp only [D,cut_cut]
  have hIσ (t ω) : I (min t (σ ω)) ω = I t ω := by simp only [I,cut_cut]
  have hI (ω : Ω) (t : ℝ≥0) (ht : t ≤ σ ω) : I t ω = ∫ u in (0:ℝ)..t,D u.toNNReal ω^2 :=
    (p ω).clock_integral ht
  have htime : ∀ ω, (σ ω:ℝ) ≤ K := fun ω => (h ω).time
  haveI := hM.isProbabilityMeasure'
  have htr : ∀ᵐ ω ∂Q, ∃ C' J, 0 ≤ C' ∧ 0 ≤ J ∧
      ControlledTrades (fun t ω => M (min t (σ ω)) ω)
        (fun t ω => M (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω)))
        (fun t ω => D t ω-2*H t ω*M (min t (σ ω)) ω) H G C' J ω := by
    filter_upwards [hp] with ω hω
    obtain ⟨pc⟩ := hω
    refine ⟨4*(2*C),4*(2*C)*(K+K)^2+(K+K)*((K+K)+(K+K))+(K+K),by positivity,by positivity,?_⟩
    exact pc.trades (M := fun t ω => M (min t (σ ω)) ω)
      (Q := fun t ω => M (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω)))
      (G := G) (D := D) (H := H) (ω := ω) (zero_le_one.trans hK) hC
      (fun t => hMK t ω) (fun t => hDK t ω) (fun t => hHK t ω)
  obtain ⟨hG,hG2⟩ := stopped_local_chart_pair hM hMc hObs.stop hK htime hMK
    hObs.slope hObs.curvature hObs.innovation hObs.capacity hDK hHK hGK hIK hGc hDc hGσ hDσ hIσ hI htr
  have hCross := stopped_local_chart_cross hM hMc hObs.stop hK htime hMK hObs.slope hObs.curvature
    hObs.innovation hObs.capacity hDK hHK hGK hIK hGc hDc hGσ hDσ hIσ hI htr
  obtain ⟨hτ,hmono,B,hB,hBc,hread⟩ := moving_local_chart_representation hM hMc hObs.stop hK htime hMK
    hObs.slope hObs.curvature hObs.innovation hObs.capacity hDK hHK hGK hIK hGc hDc hGσ hDσ hIσ hI htr
    (fun ω => (p ω).innovation_zero q b) (fun ω => (p ω).clock.comp_continuous (cut_cont _) (cut_mem _))
    hc hc1 (fun ω t _ => (h ω).speed _ (cut_mem _ t))
  refine ⟨Q,hQ,M,hM,hMc,hMK,heq,hG,hG2,hCross,hτ,hmono,B,hB,hBc,?_,?_,fun ω i => (p ω).image_force i⟩
  · intro ω t ht
    simpa only [I,cut_eq ht] using hread ω t ht
  · intro ω u hu
    obtain ⟨t,ht,rfl⟩ := (p ω).read_clock hu
    apply (p ω).image_equation hq b (B := (B · ω)) _ ht
    intro v hv
    simpa only [I,cut_eq hv] using hread ω v hv

end IGBlueprint.Lib.N4_1.SharedSlab
