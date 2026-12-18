import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1InitialCoupling

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The two actual pocket-chart fields at four agree upon transfer through
the common normalized cap as soon as the original physical fields agree
on the buffered physical neighborhood containing that cap. The conformal
coordinate correction vanishes at four. -/
theorem pocket_field_agreement_at_four {c d : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord d) {V M : Window} (hM : M ≤ hWin)
    (hVH : points V ⊆ H) (himage : MapsTo (localCoord p.chart) (points V) (points M))
    {F : SphereMap} (hFd : DifferentiableOn ℂ (localCoord F) (points V))
    (hFi : InjOn F (pt '' points V)) (hFm : MapsTo F (pt '' points V) half)
    (hF : EqOn (q.chart ∘ F) p.chart (pt '' points V))
    (a : ℂ → ℝ) {h h' : HField} (he : restrictField M h = restrictField M h') :
    coordField V (fun z => z) (fun _ => 0) (chi 4) (p.inPocket 4 h) =
      coordField V (localCoord F) a (chi 4) (q.inPocket 4 h') := by
  have hc4 : chi 4 = 0 := by norm_num [QuantumZipper.chiC]
  have hFh (z : ℂ) (hz : z ∈ points V) : pt (localCoord F z) = F (pt z) ∧ localCoord F z ∈ H := by
    obtain ⟨u,hu,hue⟩ := hFm (show pt z ∈ pt '' points V from ⟨z,hz,rfl⟩)
    have heq : localCoord F z = u := by change value (F (pt z)) = u; rw [← hue]; rfl
    rw [heq]
    exact ⟨hue,hu⟩
  have hFi' : InjOn (localCoord F) (points V) := by
    intro z hz y hy heq
    apply OnePoint.coe_injective
    apply hFi ⟨z,hz,rfl⟩ ⟨y,hy,rfl⟩
    rw [← (hFh z hz).1,← (hFh y hy).1,heq]
  have hFm' : MapsTo (localCoord F) (points V) H := fun z hz => (hFh z hz).2
  have hcomp : EqOn (localCoord q.chart ∘ localCoord F) (localCoord p.chart) (points V) := by
    intro z hz
    change value (q.chart (pt (localCoord F z))) = value (p.chart (pt z))
    rw [(hFh z hz).1,show q.chart (F (pt z)) = p.chart (pt z) from hF ⟨z,hz,rfl⟩]
  obtain ⟨hpd,hpm,hpi,hpim,hpa⟩ := N4_5J.pocket_facts hp
  obtain ⟨hqd,hqm,hqi,hqim,hqa⟩ := N4_5J.pocket_facts hq
  have ha0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) H := continuousOn_const
  have hb0 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points V) := continuousOn_const
  have hqcomp := coordField_comp_on (U := hWin) (V := hWin) (W := V) (j := localCoord p.chart) (c := fun _ => 0) 0
    hqd hqi hqm ha0 hFd hFi' hFm' hb0 hcomp (fun z hz => zero_add (0 : ℝ)) h'
  have hpcomp := coordField_comp_on (U := hWin) (V := hWin) (W := V) (j := localCoord p.chart) (c := fun _ => 0) 0
    hpd hpi hpm ha0 (g := fun z : ℂ => z) differentiableOn_id (fun _ _ _ _ he => he)
    hVH hb0 (fun z hz => rfl) (fun z hz => zero_add (0 : ℝ)) h
  have hl := coordField_eq_of_local_agreement hM 0 (hpd.mono hVH) (hpi.mono hVH) himage hb0 he
  unfold Pocket.inPocket coordField at *
  rw [hc4]
  simp only [neg_zero,zero_mul] at *
  rw [hpcomp,hqcomp,hl]

end IGBlueprint.Lib.N14_1
