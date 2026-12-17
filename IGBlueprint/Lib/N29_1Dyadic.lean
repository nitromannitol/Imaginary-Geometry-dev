import IGBlueprint.S28Graph
import IGBlueprint.Lib.N25_2Pin

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

private theorem pullAdd_scale_shift {a : ℂ} (ha : a ≠ 0) (c d : ℝ) (g : PlaneField) :
    pullAdd ⊤ (fun z => a * z) (fun _ => c) (shift g d) =
      shift (pullAdd ⊤ (fun z => a * z) (fun _ => c) g) d := by
  refine N21_2.field_ext fun φ => ?_
  rw [N24_5.pullAdd_scale_apply ha, N21_2.shift_apply, N24_5.mass_push ha,
    N21_2.shift_apply, N24_5.pullAdd_scale_apply ha]
  ring

private theorem inChart_scale_reduce {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : a ≠ 0)
    (c : ℝ) (g : PlaneField) :
    (reduceField r g).inChart ⊤ (fun z => a * z) (fun _ => c) =
      reduceField r (pullAdd ⊤ (fun z => a * z) (fun _ => c) g) := by
  unfold ModField.inChart
  rw [N21_2.rep_reduce hr]
  unfold N21_2.canon
  rw [pullAdd_scale_shift ha]
  exact (Quot.sound ⟨_, rfl⟩).symm

private theorem raise_reduce {r : ℝ} (hr : 0 < r) (d : ℝ) (g : PlaneField) :
    (reduceField r g).raise d = reduceField r (shift g d) := by
  unfold ModField.raise
  rw [N21_2.rep_reduce hr]
  unfold N21_2.canon
  symm
  apply Quot.sound
  refine ⟨-⌊g (unitTest ⊤) / r⌋, ?_⟩
  rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift]
  congr 1
  ring

/-- The dyadic chart change commutes with adding an angle constant to the reduced field. -/
theorem dyadicField_raise {p : Seed} (hp : p.good) (d : ℝ) (h : WPField p.r) :
    dyadicField p (h.raise d) = (dyadicField p h).raise d := by
  have hr := N21_2.seed_r_pos hp
  unfold dyadicField ModField.raise
  rw [inChart_scale_reduce hr two_ne_zero, pullAdd_scale_shift two_ne_zero]
  exact (raise_reduce hr d _).symm

/-- The normalized pair is the graph of its measurable recovery map over the field law. -/
theorem entrance_eq_map {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) : entrance p = (wpField p.r).map fun y => (F y, y) := by
  have hm : Measurable fun y : WPField p.r => (F y, y) := hF.1.prodMk measurable_id
  rw [← N24_5.map_snd_entrance hp, Measure.map_map hm measurable_snd]
  conv_lhs => rw [← Measure.map_id (μ := entrance p)]
  refine Measure.map_congr ?_
  filter_upwards [hF.2] with x hx
  show x = (F x.2, x.2)
  rw [hx]

/-- A measurable version of the normalized ray intertwines the dyadic field and ray shifts. -/
theorem ae_planeVersion_dyadic {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) :
    ∀ᵐ y ∂wpField p.r, F (dyadicField p y) = dyadicRay (F y) := by
  have hafter : ∀ᵐ x ∂(entrance p).map (dyadicJoint p), F x.2 = x.1 := by
    rw [hInv.2]
    exact hF.2
  have hafter' := ae_of_ae_map hInv.1 hafter
  rw [entrance_eq_map hp hF] at hafter'
  exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable hafter'

end IGBlueprint.Lib.N29_1
