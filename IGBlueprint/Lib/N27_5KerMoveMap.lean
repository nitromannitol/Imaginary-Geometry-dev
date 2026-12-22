import IGBlueprint.Lib.N27_5KerMoveJoint
import IGBlueprint.Lib.N27_1Q9

/-!
# Node 27.5: fields and curves of a window, moved by a conformal chart

`mvF`, `bkF`: the field of a window moved to the image window and back. `mvC`: the action of the chart on the
curves of the closed window. `rdC_push`: a conformal chart moves the reading `rdC` by `mvF` and `mvC`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_5KerMove

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N27_5Fin
open IGBlueprint.Lib.N28_2Fin (around_maps maps_around measurable_moveField move_back_self move_forth)
open IGBlueprint.Lib.N43_1Fin (Pair Conf imW exit_around inside_around restrict_move contOn_atInfinity
  field_at ch_at imW_around read_back ae_local)
open IGBlueprint.Lib.N27_5FinLR (mapOn measurable_mapOn mapOn_eq trace_exitCurve isCompact_pt)
open IGBlueprint.Lib.N24_3Fin (Ctx push imgM path_img imgM_eq fldI starts_adm adm_ray push_meas law_img
  exists_setup img_data img_exit flat_flow)

variable {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

theorem im_le (C : Conf D V F G A) {O : Window} (hO : points O ⊆ points D) : points (imW F O) ⊆ points V := by
  rw [C.homeo.points_imW hO]; rintro _ ⟨u, hu, rfl⟩; exact C.bij.mapsTo (hO hu)

theorem im_back (C : Conf D V F G A) {O : Window} (hO : points O ⊆ points D) :
    MapsTo G (points (imW F O)) (points O) := fun v hv => by
  rw [C.homeo.points_imW hO] at hv; obtain ⟨u, hu, rfl⟩ := hv; rw [C.inv.1 (hO hu)]; exact hu

theorem turn_cont (C : Conf D V F G A) (σ : ℝ) : ContinuousOn (fun v => σ * A (G v)) (points V) :=
  continuousOn_const.mul (C.acont.comp C.gd.continuousOn C.gmaps)

/-- The field of a window, moved to the image window. -/
def mvF (F G : ℂ → ℂ) (A : ℂ → ℝ) (σ : ℝ) (O : Window) : Fld O → Fld (imW F O) :=
  pullAdd (imW F O) G fun v => σ * A (G v)

/-- The field of the image window, moved back. -/
def bkF (F : ℂ → ℂ) (A : ℂ → ℝ) (σ : ℝ) (O : Window) : Fld (imW F O) → Fld O :=
  pullAdd O F fun v => -σ * A v

section Field

variable (C : Conf D V F G A) (σ : ℝ) {O : Window} (hO : points O ⊆ points D)
include C hO

theorem meas_mvF : Measurable (mvF F G A σ O) :=
  N27_1Q9.meas_pull (C.gd.mono (im_le C hO)) (C.gi.mono (im_le C hO)) (im_back C hO)
    ((turn_cont C σ).mono (im_le C hO))

theorem im_maps : MapsTo F (points O) (points (imW F O)) := by
  rw [C.homeo.points_imW hO]; exact mapsTo_image _ _

theorem meas_bkF : Measurable (bkF F A σ O) :=
  N27_1Q9.meas_pull (C.fd.mono hO) (C.bij.injOn.mono hO) (im_maps C hO)
    (continuousOn_const.mul (C.acont.mono hO))

theorem bk_mv (y : Fld O) : bkF F A σ O (mvF F G A σ O y) = y := by
  refine (N4_6FieldCompose.pullAdd_comp (C.gd.mono (im_le C hO)) (C.gi.mono (im_le C hO)) (im_back C hO)
    ((turn_cont C σ).mono (im_le C hO)) (C.fd.mono hO) (C.bij.injOn.mono hO) (im_maps C hO)
    (continuousOn_const.mul (C.acont.mono hO)) y).trans (Eq.trans ?_ (N27_1Q9.pull_id y))
  refine N14_1.pullAdd_congrOn (fun u hu => C.inv.1 (hO hu)) (fun u hu => ?_) y
  show σ * A (G (F u)) + -σ * A u = 0
  rw [C.inv.1 (hO hu)]; ring

theorem mv_bk (y : Fld (imW F O)) : mvF F G A σ O (bkF F A σ O y) = y := by
  refine (N4_6FieldCompose.pullAdd_comp (C.fd.mono hO) (C.bij.injOn.mono hO) (im_maps C hO)
    (continuousOn_const.mul (C.acont.mono hO)) (C.gd.mono (im_le C hO)) (C.gi.mono (im_le C hO)) (im_back C hO)
    ((turn_cont C σ).mono (im_le C hO)) y).trans (Eq.trans ?_ (N27_1Q9.pull_id y))
  refine N14_1.pullAdd_congrOn (fun v hv => C.inv.2 (im_le C hO hv)) (fun v _ => ?_) y
  show -σ * A (G v) + σ * A (G v) = 0
  ring

theorem mv_restrict (g : Fld D) : restrictField (imW F O) (pullAdd V G (fun v => σ * A (G v)) g) =
    mvF F G A σ O (restrictField O g) := by
  have hs := im_le C hO
  have q1 := N4_6FieldCompose.pullAdd_comp (U := D) (V := V) (W := imW F O) (f := G)
    (g := fun v => v) (a := fun v => σ * A (G v)) (b := fun _ => 0) C.gd C.gi C.gmaps (turn_cont C σ)
    differentiableOn_id (injOn_id _) (fun v hv => hs hv) continuousOn_const g
  have q2 := N4_6FieldCompose.pullAdd_comp (U := D) (V := O) (W := imW F O) (f := fun v => v)
    (g := G) (a := fun _ => 0) (b := fun v => σ * A (G v)) differentiableOn_id (injOn_id _)
    (fun v hv => hO hv) continuousOn_const (C.gd.mono hs) (C.gi.mono hs) (im_back C hO) ((turn_cont C σ).mono hs) g
  unfold mvF
  rw [← N27_3Fin.pullAdd_self hs, ← N27_3Fin.pullAdd_self hO, q1, q2]
  refine N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => ?_) g
  show σ * A (G v) + 0 = 0 + σ * A (G v)
  ring

end Field

/-! ### Curves in a compact set -/

section Curves

variable (C : Conf D V F G A) {W : Window} (hW : IsCompact (closure (points W)))
  (hWD : closure (points W) ⊆ points D)

/-- The action of a chart on the curves of the closed window. -/
def mvC (F : ℂ → ℂ) (W : Window) : Curve → Curve := mapOn (atInfinity F) (pt '' closure (points W))

theorem im_closure (C : Conf D V F G A) (hW : IsCompact (closure (points W)))
    (hWD : closure (points W) ⊆ points D) : closure (points (imW F W)) = F '' closure (points W) := by
  rw [C.homeo.points_imW (subset_closure.trans hWD), C.homeo.closure_image hW hWD]

include C hW hWD

theorem meas_mvC : Measurable (mvC F W) :=
  measurable_mapOn (isCompact_pt hW) ((contOn_atInfinity D.isOpen C.fd.continuousOn).mono (image_mono hWD))

theorem meas_mvC' : Measurable (mvC G (imW F W)) := by
  have h := im_closure C hW hWD
  refine measurable_mapOn (isCompact_pt ?_) ((contOn_atInfinity V.isOpen C.gd.continuousOn).mono (image_mono ?_))
  · rw [h]; exact hW.image_of_continuousOn (C.fd.continuousOn.mono hWD)
  · rw [h]; exact (image_mono hWD).trans C.bij.image_eq.subset

theorem mapsTo_im : MapsTo (atInfinity F) (pt '' closure (points W)) (pt '' closure (points (imW F W))) := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨F u, by rw [im_closure C hW hWD]; exact mem_image_of_mem _ hu, rfl⟩

theorem im_compact : IsCompact (closure (points (imW F W))) := by
  rw [im_closure C hW hWD]; exact hW.image_of_continuousOn (C.fd.continuousOn.mono hWD)

theorem trace_mvC {e : Curve} (he : e.trace ⊆ pt '' closure (points W)) :
    (mvC F W e).trace ⊆ pt '' closure (points (imW F W)) := by
  rw [mvC, mapOn_eq he]
  exact N17_2Comp.trace_map_subset (isCompact_pt hW) he
    ((contOn_atInfinity D.isOpen C.fd.continuousOn).mono (image_mono hWD)) (mapsTo_im C hW hWD)
    (isCompact_pt (im_compact C hW hWD)).isClosed

theorem mvC_back {e : Curve} (he : e.trace ⊆ pt '' closure (points W)) :
    mvC G (imW F W) (mvC F W e) = e := by
  have h1 := trace_mvC C hW hWD he
  have h2 := im_closure C hW hWD
  rw [mvC, mapOn_eq h1, mvC, mapOn_eq he, N17_2Chart.map_map (isCompact_pt hW)
    (isCompact_pt (im_compact C hW hWD)) he
    ((contOn_atInfinity D.isOpen C.fd.continuousOn).mono (image_mono hWD)) (mapsTo_im C hW hWD)
    ((contOn_atInfinity V.isOpen C.gd.continuousOn).mono (image_mono (by
      rw [h2]; exact (image_mono hWD).trans C.bij.image_eq.subset)))]
  refine (N17_2Chart.map_congr he (g := id) ?_).trans (N61_1.map_id_curve e)
  rintro _ ⟨u, hu, rfl⟩
  show pt (G (F u)) = pt u
  rw [C.inv.1 (hWD hu)]

end Curves

/-! ### The reading of the image -/

section Push

variable {c1 c2 : Set ℂ} {c3 : ℝ} {c4 c5 : Set ℂ} {c6 : ℝ} {z : ℂ} {w : Window × Window}

theorem rdC_push (C : Conf D V F G A) (hw : Pair (points D) w) (hz : z ∈ points w.1) (c σ : ℝ)
    (X : Ctx (around D z) (around V (F z)) (fun u => F (u + z) - F z) (fun u => G (u + F z) - z)
      (fun u => -A (G (u + F z))) c1 c2 c3 c4 c5 c6 (around w.1 z)) {p : Seed} {x : ExitPair (around D z)}
    (hx : Adm p (around w.1 z) x.1) :
    rdC (D := V) (F z) c (imW F w.1, imW F w.2) (push X σ x) =
      Prod.map (mvF F G A σ w.2) (mvC F w.1) (rdC z c w x) := by
  have hO2 : points w.2 ⊆ points D := subset_closure.trans hw.sub
  have hWO : closure (points w.1) ⊆ points D := hw.ins.2.trans hO2
  have hW2 : points w.1 ⊆ points D := subset_closure.trans hWO
  have hBe := (Pair.exits hw hz).1
  refine Prod.ext ?_ ?_
  · show moveField (imW F w.2) (-F z) (-c) (restrictField (around (imW F w.2) (F z))
        (fldI (around V (F z)) (fun u => G (u + F z) - z) (fun u => -A (G (u + F z))) σ x.2)) =
      mvF F G A σ w.2 (moveField w.2 (-z) (-c) (restrictField (around w.2 z) x.2))
    rw [← move_forth (U := D) (z := z) (c := c) x.2, field_at C c σ, restrict_move (im_le C hO2),
      restrict_move hO2, move_back_self, move_back_self, mv_restrict C σ hO2]
  · have hpts : win ((fun u => F (u + z) - F z) '' points (around w.1 z)) = around (imW F w.1) (F z) :=
      imW_around C hW2
    have e1 : exitCurve (around (imW F w.1) (F z)) (imgM X x.1) =
        (exitCurve (around w.1 z) x.1).map (atInfinity fun u => F (u + z) - F z) := by
      rw [imgM_eq X hx, ← hpts, exitCurve_eq _ (starts_adm (adm_ray X hx)), path_img X hx,
        exitCurve_eq _ (starts_adm hx)]
    have htr0 := trace_exitCurve hx hBe.1
    have hKc := hBe.2.2.1
    have hKs := hBe.2.2.2
    show (exitCurve (around (imW F w.1) (F z)) (imgM X x.1)).map (translate (F z)) =
      mvC F w.1 ((exitCurve (around w.1 z) x.1).map (translate z))
    have htr1 : ((exitCurve (around w.1 z) x.1).map (translate z)).trace ⊆ pt '' closure (points w.1) :=
      trace_rdC (D := D) (c := c) hKc hz hx
    rw [mvC, mapOn_eq htr1, e1]
    set E := exitCurve (around w.1 z) x.1
    set K : Set ℂ := closure (points (around w.1 z)) with hK
    have hf0 : ContinuousOn (fun u => F (u + z) - F z) (points (around D z)) :=
      (C.fd.continuousOn.comp (continuous_id.add continuous_const).continuousOn fun u hu =>
        mem_around.1 hu).sub continuousOn_const
    have hK2 : IsCompact (pt '' ((fun u => u + z) '' K)) :=
      isCompact_pt (hKc.image (continuous_id.add continuous_const))
    have hK3 : IsCompact (pt '' ((fun u => F (u + z) - F z) '' K)) :=
      isCompact_pt (hKc.image_of_continuousOn (hf0.mono hKs))
    have hsub : (fun u => u + z) '' K ⊆ points D := by
      rintro _ ⟨u, hu, rfl⟩; exact mem_around.1 (hKs hu)
    rw [N17_2Chart.map_map (isCompact_pt hKc) hK2 htr0 (N5_2.continuous_translate z).continuousOn
        (N43_1Fin.translate_maps z K) ((contOn_atInfinity D.isOpen C.fd.continuousOn).mono (image_mono hsub)),
      N17_2Chart.map_map (isCompact_pt hKc) hK3 htr0 ((contOn_atInfinity (around D z).isOpen hf0).mono
        (image_mono hKs)) (by rintro _ ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
        (N5_2.continuous_translate (F z)).continuousOn]
    congr 1
    funext s
    induction s using OnePoint.rec with
    | infty => rfl
    | coe u =>
      show pt (F (u + z) - F z + F z) = pt (F (u + z))
      rw [sub_add_cancel]

end Push

end IGBlueprint.Lib.N27_5KerMove
