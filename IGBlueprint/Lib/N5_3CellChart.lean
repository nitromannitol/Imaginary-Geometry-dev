import IGBlueprint.Lib.N5_3PairWindows
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1PocketShift

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

theorem pocket_coord_pt {c : Curve} {p : Pocket} (hp : p.ofChord c) {z : ℂ} (hz : z ∈ H) :
    pt (localCoord p.chart z) = p.chart (pt z) := by
  obtain ⟨u,hu,he⟩ := hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo (N4_5.pt_mem_half hz)
  change pt (value (p.chart (pt z))) = p.chart (pt z)
  rw [←he]
  rfl

def nestedCoord (p q : Pocket) : ℂ → ℂ := localCoord p.chart ∘ localCoord q.chart

def nestedArg (p q : Pocket) : ℂ → ℝ := fun z => p.arg (localCoord q.chart z)+q.arg z

theorem nested_coord_facts {c y : Curve} {p q : Pocket} (hp : p.ofChord c)
    (hq : q.ofChord (p.branch y)) :
    DifferentiableOn ℂ (nestedCoord p q) H ∧ MapsTo (nestedCoord p q) H H ∧
    InjOn (nestedCoord p q) H ∧ ContinuousOn (nestedArg p q) H ∧
    pt '' (nestedCoord p q '' H) = p.chart '' onSphere q.dom := by
  obtain ⟨hpd,hpm,hpi,hpi',hpa⟩ := N4_5J.pocket_facts hp
  obtain ⟨hqd,hqm,hqi,hqi',hqa⟩ := N4_5J.pocket_facts hq
  refine ⟨hpd.comp hqd hqm,hpm.comp hqm,hpi.comp hqi hqm,(hpa.comp hqd.continuousOn hqm).add hqa,?_⟩
  have he : localCoord q.chart '' H = points q.dom := hqi'
  rw [nestedCoord,image_comp,he,←image_comp pt,show onSphere q.dom = pt '' points q.dom from rfl,←image_comp p.chart]
  apply image_congr
  intro z hz
  exact pocket_coord_pt hp (N9_8.dom_subset hq hz).1

theorem nested_coord_image {c y : Curve} {p q : Pocket} (hp : p.ofChord c)
    (hq : q.ofChord (p.branch y)) {U : Window} (hU : onSphere U = p.chart '' onSphere q.dom) :
    nestedCoord p q '' H = points U := by
  apply Set.image_injective.mpr OnePoint.coe_injective
  change pt '' (nestedCoord p q '' H) = pt '' points U
  rw [(nested_coord_facts hp hq).2.2.2.2,←hU]
  rfl

/-- The field of a nested cell is the actual original field read through
the composed physical chart, with the sum of the two calibrated lifts. -/
theorem nested_field_eq {c y : Curve} {p q : Pocket} (hp : p.ofChord c)
    (hq : q.ofChord (p.branch y)) (k : ℝ) (H : HField) :
    q.inPocket k (p.inPocket k H) =
      coordField hWin (nestedCoord p q) (nestedArg p q) (chi k) H := by
  obtain ⟨hpd,hpm,hpi,_,hpa⟩ := N4_5J.pocket_facts hp
  obtain ⟨hqd,hqm,hqi,_,hqa⟩ := N4_5J.pocket_facts hq
  exact N14_1.coordField_comp_on (chi k) hpd hpi hpm hpa hqd hqi hqm hqa
    (fun _ _ => rfl) (fun _ _ => rfl) H

theorem nested_shifted_field_eq {c y : Curve} {p q : Pocket} (hp : p.ofChord c)
    (hq : q.ofChord (p.branch y)) (k d : ℝ) (H : HField) :
    shift (q.inPocket k (p.inPocket k (shift H (-d)))) d =
      coordField hWin (nestedCoord p q) (nestedArg p q) (chi k) H := by
  rw [N14_1.inPocket_shift hp,N14_1.inPocket_shift hq,N25_2Pin.shift_shift,neg_add_cancel,N25_2Pin.shift_zero]
  exact nested_field_eq hp hq k H

end IGBlueprint.Lib.N5_3
