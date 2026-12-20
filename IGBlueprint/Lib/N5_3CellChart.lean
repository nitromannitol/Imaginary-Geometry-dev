import IGBlueprint.Lib.N5_3PairWindows
import IGBlueprint.Lib.N4_6FieldRead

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

/-- Composition of actual half-plane coordinate reads uses the sum of the
two derivative lifts. Its proof depends only on distribution pullback. -/
theorem coordField_comp_H {f g j : ℂ → ℂ} {a b c : ℂ → ℝ}
    (σ : ℝ) (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H)
    (hfm : MapsTo f H H) (ha : ContinuousOn a H)
    (hg : DifferentiableOn ℂ g H) (hgi : InjOn g H)
    (hgm : MapsTo g H H) (hb : ContinuousOn b H)
    (hj : EqOn (f ∘ g) j H) (hc : EqOn (fun z => a (g z)+b z) c H)
    (h : HField) : coordField hWin g b σ (coordField hWin f a σ h) = coordField hWin j c σ h := by
  have ha' : ContinuousOn (fun z => -σ*a z) (points hWin) := continuousOn_const.mul ha
  have hb' : ContinuousOn (fun z => -σ*b z) (points hWin) := continuousOn_const.mul hb
  unfold coordField
  rw [N4_6FieldCompose.pullAdd_comp hf hfi hfm ha' hg hgi hgm hb']
  exact N4_6FieldRead.pullAdd_congr_on h hj (fun z hz => by rw [←hc hz]; ring)

/-- The field of a nested cell is the actual original field read through
the composed physical chart, with the sum of the two calibrated lifts. -/
theorem nested_field_eq {c y : Curve} {p q : Pocket} (hp : p.ofChord c)
    (hq : q.ofChord (p.branch y)) (k : ℝ) (H : HField) :
    q.inPocket k (p.inPocket k H) =
      coordField hWin (nestedCoord p q) (nestedArg p q) (chi k) H := by
  obtain ⟨hpd,hpm,hpi,_,hpa⟩ := N4_5J.pocket_facts hp
  obtain ⟨hqd,hqm,hqi,_,hqa⟩ := N4_5J.pocket_facts hq
  exact coordField_comp_H (chi k) hpd hpi hpm hpa hqd hqi hqm hqa
    (fun _ _ => rfl) (fun _ _ => rfl) H

theorem nested_shifted_field_eq {c y : Curve} {p q : Pocket} (hp : p.ofChord c)
    (hq : q.ofChord (p.branch y)) (k d : ℝ) (H : HField) :
    shift (q.inPocket k (p.inPocket k (shift H (-d)))) d =
      coordField hWin (nestedCoord p q) (nestedArg p q) (chi k) H := by
  rw [pocket_read_shift hp,pocket_read_shift hq,N25_2Pin.shift_shift,neg_add_cancel,N25_2Pin.shift_zero]
  exact nested_field_eq hp hq k H

end IGBlueprint.Lib.N5_3
