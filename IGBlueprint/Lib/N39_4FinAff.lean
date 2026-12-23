import IGBlueprint.Lib.N39_4FinDefs
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N29_12FinTest
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.PlaneFieldChart
import IGBlueprint.Lib.N39_3FinShift

/-!
# Node 39.4: affine changes of the coordinate

`aff x r w = r w + x`. `pull_restrict`: the pulled field in a window reads the field in the image of the window. `pull_shift`: periods.
`pull_top`: the pulled plane field and the plane field `trP` of the library agree up to a period. `pull_gff`: the law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N39_2Fin (fl2)

variable {U W : Window} {x : ℂ} {r : ℝ}

/-- The change of the coordinate. -/
def aff (x : ℂ) (r : ℝ) (w : ℂ) : ℂ := (r : ℂ) * w + x

theorem aff_diff (S : Set ℂ) : DifferentiableOn ℂ (aff x r) S := by unfold aff; fun_prop

theorem aff_inj (hr : 0 < r) (S : Set ℂ) : InjOn (aff x r) S := fun a _ b _ h => by
  have h1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact mul_left_cancel₀ h1 (add_right_cancel h)

theorem mem_zoom {w : ℂ} : w ∈ points (zoom x r W) ↔ aff x r w ∈ points W := by
  have ho : IsOpen {w : ℂ | (r : ℂ) * w + x ∈ points W} := W.isOpen.preimage (by fun_prop)
  show w ∈ points (win _) ↔ _
  rw [show points (win _) = _ from ho.interior_eq]; rfl

theorem aff_maps : MapsTo (aff x r) (points (zoom x r W)) (points W) := fun _ h => mem_zoom.1 h

theorem zoom_le (h : W ≤ U) : zoom x r W ≤ zoom x r U := fun _ hw => mem_zoom.2 (h (mem_zoom.1 hw))

/-- The pulled field on a window. -/
def pw (W : Window) (x : ℂ) (r c : ℝ) (h : Fld W) : Fld (zoom x r W) := pullAdd (zoom x r W) (aff x r) (fun _ => c) h

theorem pull_eq (n : ℤ) (h : Fld U) : pull (zoom x r U) x r n h = pw U x r (n * (sd 2).r) h := rfl

/-- The pulled field reads the field in the image of the window. -/
theorem pw_res (hr : 0 < r) (hW : W ≤ U) (c : ℝ) (h : Fld U) :
    pw W x r c (restrictField W h) = pullAdd (zoom x r W) (aff x r) (fun _ => c) h := by
  unfold pw
  rw [← N21_2.pullAdd_id_restrict hW,
    N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _) hW continuousOn_const (aff_diff _) (aff_inj hr _) aff_maps
      continuousOn_const]
  simp only [zero_add]
  rfl

theorem pull_restrict (hr : 0 < r) (hW : W ≤ U) (c : ℝ) (h : Fld U) :
    restrictField (zoom x r W) (pw U x r c h) = pw W x r c (restrictField W h) := by
  rw [pw_res hr hW]
  exact N21_2.restrictField_pullAdd (zoom_le hW) (aff_diff _) (aff_inj hr _) aff_maps continuousOn_const h

theorem pull_shift (hr : 0 < r) (c d : ℝ) (h : Fld W) : pw W x r c (shift h d) = shift (pw W x r c h) d :=
  N21_2.pullAdd_shift_window (aff_diff _) (aff_inj hr _) aff_maps continuousOn_const h d

theorem pull_const (hr : 0 < r) (c d : ℝ) (h : Fld W) : pw W x r (c + d) h = shift (pw W x r c h) d := by
  have h1 := PlaneTurn.pullAdd_shift (f := aff x r) (V := zoom x r W) (aff_diff _) (aff_inj hr _) aff_maps (g := fun _ => c) (g' := fun _ => c + d)
    continuousOn_const 0 (-d) (fun z _ => by ring) h
  rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h1
  exact h1

/-- The plane field in the other coordinate. -/
def trP (x : ℂ) (d : ℝ) (g : PlaneField) : PlaneField := dilP 2 d (nf (sd 2).r x 0 g).rep

theorem trP_law (x : ℂ) (d : ℝ) : MeasurePreserving (trP x d) (plaw (sd 2)) (plaw (sd 2)) := by
  have hr := N21_2.seed_r_pos (good fl2)
  exact (dilP_law fl2 d).comp ⟨(N21_2.measurable_rep hr).comp (measurable_nf _ _ _), law_rep_nf (good fl2) x 0⟩

theorem dilP_eq (d : ℝ) (h : PlaneField) : ∃ m : ℤ, dilP 2 d h =
    shift (pullAdd ⊤ (fun z => (Real.exp d : ℂ) * z) (fun _ => 0) h) (m * (sd 2).r) := by
  have hr := N21_2.seed_r_pos (good fl2)
  have ha := exp_ne d
  obtain ⟨m₁, h1⟩ := rep_reduce_ex hr h
  obtain ⟨m₂, h2⟩ := rep_reduce_ex hr (pullAdd ⊤ (fun z => (Real.exp d : ℂ) * z) (fun _ => -(sd 2).b * d) (reduceField (sd 2).r h).rep)
  refine ⟨m₁ + m₂, ?_⟩
  show (reduceField (sd 2).r (pullAdd ⊤ (fun z => (Real.exp d : ℂ) * z) (fun _ => -(sd 2).b * d) (reduceField (sd 2).r h).rep)).rep = _
  rw [h2, h1]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N24_5.pullAdd_scale_apply ha, N25_2Pin.shift_apply, N25_2Pin.shift_apply, N24_5.pullAdd_scale_apply ha,
    N24_5.mass_push ha]
  show _ + -(0 : ℝ) * d * _ + _ = _
  push_cast; ring

/-- **The two ways to change the coordinate of a plane field.** -/
theorem trP_eq (x : ℂ) (d : ℝ) (g : PlaneField) (V : Window) : ∃ m : ℤ, restrictField V (trP x d g) =
    shift (pullAdd V (aff x (Real.exp d)) (fun _ => 0) g) (m * (sd 2).r) := by
  have hr := N21_2.seed_r_pos (good fl2)
  have ha := exp_ne d
  obtain ⟨m₁, h1⟩ := rep_nf hr x 0 g
  obtain ⟨m₂, h2⟩ := dilP_eq d (nf (sd 2).r x 0 g).rep
  have k1 : DifferentiableOn ℂ (fun z : ℂ => (Real.exp d : ℂ) * z) (points (⊤ : Window)) := by fun_prop
  have k2 : InjOn (fun z : ℂ => (Real.exp d : ℂ) * z) (points (⊤ : Window)) := fun a _ b _ h => mul_left_cancel₀ ha h
  have k3 : MapsTo (fun z : ℂ => (Real.exp d : ℂ) * z) (points (⊤ : Window)) (points (⊤ : Window)) := fun _ _ => trivial
  have k4 : DifferentiableOn ℂ (fun z : ℂ => z + x) (points (⊤ : Window)) := by fun_prop
  have k5 : InjOn (fun z : ℂ => z + x) (points (⊤ : Window)) := fun a _ b _ h => add_right_cancel h
  have k6 : MapsTo (fun z : ℂ => z + x) (points (⊤ : Window)) (points (⊤ : Window)) := fun _ _ => trivial
  have e : pullAdd V (aff x (Real.exp d)) (fun _ => 0) g =
      restrictField V (pullAdd ⊤ (fun z => (Real.exp d : ℂ) * z) (fun _ => 0) (moveField ⊤ x 0 g)) := by
    unfold moveField
    rw [N4_6FieldCompose.pullAdd_comp k4 k5 k6 continuousOn_const k1 k2 k3 continuousOn_const,
      N21_2.restrictField_pullAdd le_top (k4.comp k1 k3) (k5.comp k2 k3) (k6.comp k3) (by fun_prop)]
    simp only [zero_add]
    rfl
  refine ⟨m₁ + m₂, ?_⟩
  unfold trP
  rw [h2, h1, N21_2.pullAdd_shift_window k1 k2 k3 continuousOn_const, e]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N2_3R.restrictField_apply le_top, N2_3R.restrictField_apply le_top, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  have hm : mass (asTest ⊤ φ) = mass φ := by unfold mass; exact integral_congr_ae (.of_forall fun z => N21_2.asTest_apply_of_le le_top φ z)
  rw [hm]
  push_cast; ring

theorem aff_inv (hr : 0 < r) (v : ℂ) : aff x r ((v - x) / r) = v := by
  have h1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold aff; field_simp; ring

theorem zoom_image (hr : 0 < r) : points (zoom x r U) = (fun v => (v - x) / r) '' points U := by
  have h1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext w
  rw [mem_zoom]
  constructor
  · exact fun h => ⟨_, h, by unfold aff; field_simp; ring⟩
  · rintro ⟨v, hv, rfl⟩
    rw [aff_inv hr]; exact hv

theorem zoom_bdd (hb : Bornology.IsBounded (points U)) (hr : 0 < r) : Bornology.IsBounded (points (zoom x r U)) := by
  rw [zoom_image hr]
  have h1 : IsCompact ((fun v => (v - x) / r) '' closure (points U)) := hb.isCompact_closure.image (by fun_prop)
  exact h1.isBounded.subset (image_mono subset_closure)

/-- The domain in the other coordinate, with a constant mean. -/
theorem zoom_proper (hb : Bornology.IsBounded (points U)) (hU : properMean U 0) (hr : 0 < r) (c : ℝ) : properMean (zoom x r U) fun _ => c := by
  have h1 := zoom_bdd (x := x) hb hr
  have hc : IsConnected (points (zoom x r U)) := by rw [zoom_image hr]; exact hU.2.2.1.image _ (by fun_prop)
  refine ⟨⟨hc.nonempty, N39_3Fin.adm_bdd h1⟩, ?_, hc, fun _ _ => InnerProductSpace.harmonicAt_const c⟩
  rintro h
  rw [h] at h1
  exact NormedSpace.unbounded_univ ℝ ℂ h1

/-- **The law of the pulled field.** -/
theorem pull_gff (hb : Bornology.IsBounded (points U)) (hr : 0 < r) (c : ℝ) :
    Measurable (pw U x r c) ∧ (gffLaw U 0).map (pw U x r c) = gffLaw (zoom x r U) fun _ => c := by
  have hF : SupercriticalConformalCovariance.IsConformalBijection (aff x r) (zoom x r U : Set ℂ) (U : Set ℂ) :=
    ⟨aff_diff _, aff_maps, aff_inj hr _, fun v hv => ⟨(v - x) / r, mem_zoom.2 (by rw [aff_inv hr]; exact hv), aff_inv hr v⟩⟩
  refine ⟨N9_5Fin.meas_pull hF continuousOn_const, ?_⟩
  have := N9_5Fin.pull_law (m := (0 : ℂ → ℝ)) (N39_3Fin.adm_bdd hb) (N39_3Fin.adm_bdd (zoom_bdd (x := x) hb hr)) hF continuousOn_const
    (continuousOn_const (c := c))
  refine this.trans ?_
  simp

end IGBlueprint.Lib.N39_4Fin
