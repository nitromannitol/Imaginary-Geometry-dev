import IGBlueprint.Lib.N27_5CoverTransport
import IGBlueprint.Lib.N27_5CoverExtend
import IGBlueprint.Lib.N27_5AreaClass

/-! The local positive covering probability is transported by the
actual stopped-kernel equality. Enlargement from the image of the
smaller compact exit to a larger listed target exit preserves the
first-hit success. The assertion is simultaneous in every directed
target piece satisfying the deterministic clearance conditions. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5CoverKernelTransport
open N27_5CoverEvent N27_5CoverTransport N27_5CoverExtend

/-- Pull a positive measurable event through an actual image law
when its original event implies the target event almost surely. -/
theorem positive_map_event {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {F : X→Y} (hF : AEMeasurable F μ)
    {A : Set X} {B : Set Y} (hB : MeasurableSet B)
    (h : ∀ᵐ x∂μ,x∈A→F x∈B) (hPos : 0<μ A) : 0<(μ.map F) B := by
  by_contra! hn
  have hzero : (μ.map F) B=0 := nonpos_iff_eq_zero.1 hn
  have hNot : ∀ᵐ x∂μ,F x∉B := ae_of_ae_map hF (ae_iff.2 (by simpa using hzero))
  have hNo : ∀ᵐ x∂μ,x∉A := by
    filter_upwards [h,hNot] with x hx hn
    exact fun ha=>hn (hx ha)
  exact hPos.ne' (ae_iff.1 hNo)

/-- Preserve positive coverage when pushing the compact stopped
observation through a fixed injective conformal chart, then
enlarging to the larger target compact exit through its actual
prefix read. -/
theorem positive_cover_of_kernel_transport {μ ν : Measure Curve}
    {K : Set Sph} (hK : IsCompact K) {f : SphereMap}
    (hf : ContinuousOn f K) (hi : InjOn f K)
    {F clip : Curve→Curve}
    (hFm : AEMeasurable F μ) (hClip : AEMeasurable clip ν)
    (hLaw : μ.map F=ν.map clip)
    (hRead : ∀ᵐ c∂μ,c.trace⊆K ∧ F c=c.map f)
    (hPrefix : ∀ᵐ c∂ν,∃ τ∈unitInterval,0<τ∧clip c=c.part 0 τ)
    {J : Curve} (hJK : J.trace⊆K)
    (hEnd : ∀ᵐ c∂μ,c.finish≠J.finish)
    (hPos : 0<μ {c | Covers (c,J)}) :
    0<ν {c | Covers (c,J.map f)} := by
  let B : Set Curve := {d | Covers (d,J.map f)}
  have hB : MeasurableSet B :=
    (measurable_id.prodMk measurable_const) measurableSet_covers
  have hMap : ∀ᵐ c∂μ,Covers (c,J)→F c∈B := by
    filter_upwards [hRead,hEnd] with c hc hEnd'
    intro h
    change Covers (F c,J.map f)
    rw [hc.2]
    exact covers_map_of_distinct_finish h hK hf hi hc.1 hJK hEnd'
  have hSmall : 0<(ν.map clip) B := hLaw ▸ positive_map_event hFm hB hMap hPos
  have hBig : ∀ᵐ c∂ν,clip c∈B→c∈B := by
    filter_upwards [hPrefix] with c ⟨τ,hτ,hτ₀,hEq⟩
    intro h
    change Covers (clip c,J.map f) at h
    rw [hEq] at h
    exact covers_of_prefix hτ hτ₀ h
  have hmeas := Measure.map_apply_of_aemeasurable hClip hB
  rw [hmeas] at hSmall
  have hid : AEMeasurable (id : Curve→Curve) ν := measurable_id.aemeasurable
  simpa using positive_map_event hid hB hBig hSmall

end IGBlueprint.Lib.N27_5CoverKernelTransport

#print axioms IGBlueprint.Lib.N27_5CoverKernelTransport.positive_map_event
#print axioms IGBlueprint.Lib.N27_5CoverKernelTransport.positive_cover_of_kernel_transport
