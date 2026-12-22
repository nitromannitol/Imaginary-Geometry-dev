import IGBlueprint.Lib.N28_4FinWin
import IGBlueprint.Lib.N28_4FinIso
import IGBlueprint.Lib.PlaneTurn

/-!
# Node 28.4: the field seen from two seeds

`nf_nf`: moving the plane field in two steps. `field_match`: a helper field whose moved restriction
is the plane field has the same local reduction as the plane field moved to the helper seed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

theorem reduce_shift_int {U : Window} (r : ℝ) (H : Fld U) (m : ℤ) :
    reduceField r (shift H (m * r)) = reduceField r H :=
  Quot.sound ⟨-m, by
    rw [N25_2Pin.shift_shift]; push_cast
    rw [show (m : ℝ) * r + -m * r = 0 by ring, N25_2Pin.shift_zero]⟩

theorem rep_nf {r : ℝ} (hr : 0 < r) (z : ℂ) (c : ℝ) (h : PlaneField) :
    ∃ m : ℤ, (nf r z c h).rep = shift (moveField ⊤ z c h) (m * r) := by
  refine ⟨-⌊moveField (⊤ : Window) z c h (unitTest ⊤) / r⌋, ?_⟩
  change (reduceField r (moveField ⊤ z c h)).rep = _
  rw [N21_2.rep_reduce hr, N21_2.canon]

theorem part_nf {r : ℝ} (hr : 0 < r) (z : ℂ) (c : ℝ) (h : PlaneField) (W : Window) :
    (nf r z c h).part W = reduceField r (restrictField W (moveField ⊤ z c h)) := by
  obtain ⟨m, hm⟩ := rep_nf hr z c h
  show reduceField r (restrictField W (nf r z c h).rep) = _
  rw [hm, N25_2.restrictField_shift, reduce_shift_int]

theorem nf_nf {r : ℝ} (hr : 0 < r) (z q : ℂ) (c : ℝ) (h : PlaneField) :
    nf r q c (nf r z 0 h).rep = nf r (q + z) c h := by
  obtain ⟨m, hm⟩ := rep_nf hr z 0 h
  rw [hm]
  have h1 : moveField (⊤ : Window) q c (shift (moveField ⊤ z 0 h) (m * r)) =
      shift (moveField ⊤ (q + z) c h) (m * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top q), moveField_apply (maps_top (q + z)),
      N25_2Pin.shift_apply, moveField_apply (maps_top z), mass_bk]
    have : bk z (maps_top z) (bk q (maps_top q) φ) = bk (q + z) (maps_top (q + z)) φ := by
      ext w
      rw [bk_apply, bk_apply, bk_apply]
      congr 1; ring
    rw [this]; ring
  show reduceField r _ = reduceField r _
  rw [h1, reduce_shift_int]

theorem law_rep_nf {p : Seed} (hp : p.good) (z : ℂ) (c : ℝ) :
    (plaw p).map (fun h => (nf p.r z c h).rep) = plaw p := by
  have hr := N21_2.seed_r_pos hp
  have h1 : (plaw p).map (fun h => (nf p.r z c h).rep) =
      ((plaw p).map (nf p.r z c)).map ModField.rep := by
    rw [Measure.map_map (N21_2.measurable_rep hr) (measurable_nf _ _ _)]; rfl
  rw [h1, law_nf hp, plaw, N28_3.plane_background_law hp]

/-- A helper field matches the plane field near its seed. -/
theorem field_match {V O W : Window} {w : ℂ} {c r : ℝ} (hr : 0 < r) {h : PlaneField}
    {H : Fld (around V w)} (hOV : O ≤ V) (hf : moveField O (-w) (-c) H = restrictField O h)
    (hW : ∀ v ∈ points W, v + w ∈ points O) :
    reduceField r (restrictField W H) = (nf r w c h).part W := by
  rw [part_nf hr]
  congr 1
  have hWV : W ≤ around V w := fun v hv => N25_1Fin.mem_around.2 (hOV (hW v hv))
  have hO' : ∀ v ∈ points O, v + -w ∈ points (around V w) := fun v hv => maps_around v (hOV hv)
  refine N25_2.fld_ext fun φ => ?_
  have h1 := congrArg (fun T : Fld O => T (bk w hW φ)) hf
  simp only [moveField_apply hO', mass_bk, N25_2.restrictField_eq le_top,
    InteractingSLE.GFF.restrictDist_apply] at h1
  rw [N25_2.restrictField_eq hWV, N25_2.restrictField_eq le_top,
    InteractingSLE.GFF.restrictDist_apply, InteractingSLE.GFF.restrictDist_apply,
    moveField_apply (maps_top w)]
  have e1 : bk (-w) hO' (bk w hW φ) = InteractingSLE.GFF.testIncl W (around V w) φ := by
    ext v
    rw [bk_apply, bk_apply, sub_neg_eq_add, add_sub_cancel_right]
    exact (congrFun (InteractingSLE.GFF.coe_testIncl hWV φ) v).symm
  have e2 : InteractingSLE.GFF.testIncl O ⊤ (bk w hW φ) =
      bk w (maps_top w) (InteractingSLE.GFF.testIncl W ⊤ φ) := by
    ext v
    rw [bk_apply]
    refine (congrFun (InteractingSLE.GFF.coe_testIncl le_top (bk w hW φ)) v).trans ?_
    exact (congrFun (InteractingSLE.GFF.coe_testIncl (U := W) (D := ⊤) le_top φ) (v - w)).symm
  have e3 : mass (InteractingSLE.GFF.testIncl W ⊤ φ) = mass φ := by
    unfold mass
    exact integral_congr_ae (ae_of_all _ fun v =>
      congrFun (InteractingSLE.GFF.coe_testIncl (U := W) (D := ⊤) le_top φ) v)
  rw [e1] at h1
  rw [e2] at h1
  rw [e3]
  linarith

end IGBlueprint.Lib.N28_4Fin
