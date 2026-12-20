import IGBlueprint.Lib.N4_1SlabBounds
import IGBlueprint.Lib.N4_1ItoRepresent

/-! On the equivalent measure the transformed driver solves the
force equation driven by a genuine Brownian motion in the inverse
clock filtration, up to the full image of the stopping interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
open InteractingSLE.ZhanGT4

variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {Q : Measure Ω}
    {q K C c : ℝ} {b : ι → ℝ} {R : Ω → ℝ → ℝ}
    {p : ∀ ω, SharedSlab ι (σ ω)}

structure AdaptedChart (𝓕 : Filtration ℝ≥0 mΩ) (p : ∀ ω, SharedSlab ι (σ ω))
    (q : ℝ) (b : ι → ℝ) : Prop where
  stop : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)
  slope : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t)
  curvature : StronglyAdapted 𝓕 fun t ω => (p ω).curvature q (cut (σ ω) t)
  innovation : StronglyAdapted 𝓕 fun t ω => (p ω).innovation q b t
  capacity : StronglyAdapted 𝓕 fun t ω => (p ω).s (cut (σ ω) t)

theorem image_motion (hq : 0 < q) (hK : 1 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : AdaptedChart 𝓕 p q b) (h : ∀ ω, (p ω).Bounds q b (R ω) K C c)
    {M : ℝ≥0 → Ω → ℝ} (hm : IsFilteredBrownianReal 𝓕 M Q)
    (hmc : ∀ ω, Continuous (M · ω)) (hmK : ∀ t ω, |M (min t (σ ω)) ω| ≤ K)
    (hp : ∀ᵐ ω ∂Q, Nonempty (ChartPathData (fun t => M (min t (σ ω)) ω)
      (fun t => M (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω))) ((p ω).innovation q b)
      (fun t => (p ω).a (cut (σ ω) t)) (fun t => (p ω).curvature q (cut (σ ω) t)) K C)) :
    let L := fun ω (t : ℝ≥0) => (p ω).s (cut (σ ω) t) + ((t : ℝ) - cut (σ ω) t)
    ∃ (hτ : ∀ u, IsStoppingTime 𝓕 (invClock L u))
      (hmono : ∀ u v, u ≤ v → ∀ ω, invClock L u ω ≤ invClock L v ω)
      (B : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓕 hτ hmono) B Q ∧
      (∀ ω, Continuous (B · ω)) ∧
      ∀ ω, ∀ u ∈ Icc 0 ((p ω).s (σ ω)), (p ω).W u =
        (p ω).W 0 + Real.sqrt q * B u.toNNReal ω +
          ∫ v in (0 : ℝ)..u, ∑ i, b i / ((p ω).W v - (p ω).V v i) := by
  have hm' := moving_chart_representation hm hmc ha.stop hK hC (fun ω => (h ω).time) hmK
    ha.slope ha.curvature ha.innovation ha.capacity
    (fun t ω => (h ω).slope_bound hK t)
    (fun t ω => (h ω).curvature _ (cut_mem _ t))
    (fun t ω => (h ω).innovation_bound t) (fun t ω => (h ω).capacity_bound t)
    (fun ω => (p ω).cont_innovation q b (p ω).image_cont)
    (fun ω => (p ω).cont_slope)
    (fun t ω => by simp only [innovation,cut_cut])
    (fun t ω => by rw [cut_cut]) (fun t ω => by rw [cut_cut])
    (fun ω _ ht => (p ω).clock_integral ht) hp
    (fun ω => (p ω).innovation_zero q b)
    (fun ω => (p ω).clock.comp_continuous (cut_cont _) (cut_mem _)) hc hc1
    (fun ω t _ => (h ω).speed _ (cut_mem _ t))
  obtain ⟨hτ,hmono,B,hB,hBc,hread⟩ := hm'
  refine ⟨hτ,hmono,B,hB,hBc,?_⟩
  intro ω u hu
  obtain ⟨t,ht,rfl⟩ := (p ω).read_clock hu
  apply (p ω).image_equation hq b (B := (B · ω)) _ ht
  intro v hv
  simpa only [cut_eq hv] using hread ω v hv

end IGBlueprint.Lib.N4_1.SharedSlab
