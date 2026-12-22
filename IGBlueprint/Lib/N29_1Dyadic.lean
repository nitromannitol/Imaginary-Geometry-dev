import IGBlueprint.S28GraphData
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_2Unique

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

theorem modField_raise_reduce {r : ℝ} (hr : 0 < r) (d : ℝ) (g : PlaneField) :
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
  exact (modField_raise_reduce hr d _).symm

/-- The dyadic correction to a common representative is the same integer for every angle
added after taking that representative. -/
theorem dyadic_rep_angle_shift {p : Seed} (hp : p.good) (h : WPField p.r) (d : ℝ) :
    let g := pullAdd ⊤ (fun z : ℂ => 2 * z) (fun _ => -p.b * Real.log 2) h.rep
    shift (dyadicField p h).rep d =
      shift (pullAdd ⊤ (fun z : ℂ => 2 * z) (fun _ => -p.b * Real.log 2) (shift h.rep d))
        ((-⌊g (unitTest ⊤) / p.r⌋ : ℤ) * p.r) := by
  intro g
  have hrep : (dyadicField p h).rep = N21_2.canon p.r g := by
    change (reduceField p.r g).rep = _
    exact N21_2.rep_reduce (N21_2.seed_r_pos hp) g
  rw [hrep, N21_2.canon, pullAdd_scale_shift two_ne_zero, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
  congr 1
  ring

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

/-- Constant shifts are Borel on the space of plane fields modulo the period. -/
theorem measurable_modField_raise {r : ℝ} (hr : 0 < r) (d : ℝ) :
    Measurable (fun h : WPField r => h.raise d) := by
  have hs : Measurable fun h : PlaneField => shift h d := N25_2.measurable_add_fld _
  exact (N21_2.measurable_reduce r).comp (hs.comp (N21_2.measurable_rep hr))

/-- A constant angle shift preserves the plane field law modulo its period. -/
theorem wpField_map_raise {p : Seed} (hp : p.good) (d : ℝ) :
    (wpField p.r).map (fun h => h.raise d) = wpField p.r := by
  have hr := N21_2.seed_r_pos hp
  have hW : IsWPField (wpField p.r) := Classical.epsilon_spec (N21_2.existsUnique_isWPField_seed hp).exists
  haveI := hW.1
  have hm := measurable_modField_raise hr d
  refine N21_2.isWPField_unique hr ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance,
    fun φ hφ => ?_⟩ hW
  rw [integral_map hm.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  have hchar (h : WPField p.r) : (h.raise d).character φ = h.character φ * cis (d * mass φ) := by
    unfold ModField.raise
    rw [N21_2.character_reduce hr hφ, N21_2.shift_apply, N21_2.cis_add]
    rfl
  simp_rw [hchar]
  rw [integral_mul_const, hW.2 φ hφ]
  split_ifs with h0
  · simp [h0, cis]
  · simp

/-- Projecting the invariant entrance law onto the field gives the invariant field law. -/
theorem wpField_map_dyadic {p : Seed} (hp : p.good)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) :
    (wpField p.r).map (dyadicField p) = wpField p.r := by
  have hD : Measurable (dyadicField p) :=
    N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) two_ne_zero _
  calc
    (wpField p.r).map (dyadicField p) = ((entrance p).map Prod.snd).map (dyadicField p) :=
      by rw [N24_5.map_snd_entrance hp]
    _ = (entrance p).map (dyadicField p ∘ Prod.snd) := Measure.map_map hD measurable_snd
    _ = ((entrance p).map (dyadicJoint p)).map Prod.snd :=
      (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hInv.1).symm
    _ = wpField p.r := by rw [hInv.2, N24_5.map_snd_entrance hp]

/-- Dyadic invariance holds jointly for the normalized rays recovered at two angles from the
same reduced field. -/
theorem hasLawOn_dyadic_ray_pair {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p)) (d : ℝ) :
    HasLawOn (wpField p.r) (fun h => (dyadicRay (F h), dyadicRay (F (h.raise d))))
      ((wpField p.r).map (fun h => (F h, F (h.raise d)))) := by
  have hr := N21_2.seed_r_pos hp
  have hraise := measurable_modField_raise hr d
  have hd : Measurable (dyadicRay) := N24_5.measurable_viewedAt _
  have hD : Measurable (dyadicField p) := N24_5.measurable_inChart_scale hr two_ne_zero _
  have hm : Measurable fun h : WPField p.r => (F h, F (h.raise d)) := hF.1.prodMk (hF.1.comp hraise)
  have hbase := ae_planeVersion_dyadic hp hF hInv
  have hraised : ∀ᵐ h ∂wpField p.r, F (dyadicField p (h.raise d)) = dyadicRay (F (h.raise d)) := by
    refine ae_of_ae_map (p := fun h : WPField p.r => F (dyadicField p h) = dyadicRay (F h))
      hraise.aemeasurable ?_
    rw [wpField_map_raise hp d]
    exact hbase
  have he : (fun h : WPField p.r => (F (dyadicField p h), F ((dyadicField p h).raise d))) =ᵐ[wpField p.r]
      fun h => (dyadicRay (F h), dyadicRay (F (h.raise d))) := by
    filter_upwards [hbase, hraised] with h hh hhr
    simp only [← dyadicField_raise hp, hh, hhr]
  refine ⟨((hd.comp hF.1).prodMk (hd.comp (hF.1.comp hraise))).aemeasurable, ?_⟩
  rw [← Measure.map_congr he]
  change (wpField p.r).map ((fun h => (F h, F (h.raise d))) ∘ dyadicField p) = _
  rw [← Measure.map_map hm hD, wpField_map_dyadic hp hInv]

end IGBlueprint.Lib.N29_1
