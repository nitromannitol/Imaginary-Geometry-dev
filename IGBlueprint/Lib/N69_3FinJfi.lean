import IGBlueprint.Lib.N69_3FinJmi
import IGBlueprint.Lib.N69_3FinDat
import IGBlueprint.Lib.N62_6FinQRe
import IGBlueprint.Lib.N62_6FinQCCht
import IGBlueprint.Lib.N69_2FinCht
import IGBlueprint.Lib.N40_3FinPerSlf

/-!
# Node 69.3, `JunctStep`: the fields of two successive copies at their joint

`s` is the side of the joint: the closing of the copy `i` is the port of `s.opp`, the source of the copy `i+1` is the port of `s`. For `s = left` all is reflected.
**`end_field`**, **`start_field`**: in the charts `chF` at the closing of a copy and `chG` or `chI` at the source, the field of the copy, with an angle, is the
viewed field, moved to the joint.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N43_3Fin (flip sigma_H)
open IGBlueprint.Lib.N62_6Fin.QC (chF chG chI cap_H)
open IGBlueprint.Lib.N69_2Fin (gapV clsV turnV ofV alp Rm_coord Rm_mob mob_conf alp_lift)

/-- The field, seen from the side `s`. -/
def sgF (s : Side) (h : HField) : HField := s.select (flip h) h
/-- The map, seen from the side `s`. -/
def sgR (s : Side) (f : ℂ → ℂ) : ℂ → ℂ := s.select (mrF f) f
/-- The argument, seen from the side `s`. -/
def sgA (s : Side) (θ : ℂ → ℝ) : ℂ → ℝ := s.select (mrA θ) θ

variable {s : Side} {R : ℂ → ℂ} {α : ℂ → ℝ} {k : ℝ}

theorem mrF_conf (h : Conf R) : Conf (mrF R) :=
  ⟨mrF_hol h.hol, fun a ha b hb e => by
    have h1 : R (-star a) = R (-star b) := by simpa only [mrF, sg_sg] using congrArg (fun w => -star w) e
    simpa only [sg_sg] using congrArg (fun w => -star w) (h.inj (sigma_H ha) (sigma_H hb) h1), fun z hz => sigma_H (h.maps (sigma_H hz))⟩

theorem mrA_cont (h : ContinuousOn α H) : ContinuousOn (mrA α) H := (h.comp sg_cont.continuousOn fun _ hz => sigma_H hz).neg

theorem sgR_conf (s : Side) (h : Conf R) : Conf (sgR s R) := by cases s; exacts [mrF_conf h, h]

theorem sgA_cont (s : Side) (h : ContinuousOn α H) : ContinuousOn (sgA s α) H := by cases s; exacts [mrA_cont h, h]

/-- The field in a chart, seen from a side. -/
theorem sg_coord (s : Side) (hR : Conf R) (hα : ContinuousOn α H) (h : HField) :
    sgF s (coordField hWin R α (chi k) h) = coordField hWin (sgR s R) (sgA s α) (chi k) (sgF s h) := by
  cases s
  · exact (N62_6Fin.flip_pull hR (mrF_conf hR) (continuousOn_const.mul hα) (continuousOn_const.mul (mrA_cont hα)) (fun _ _ => rfl)
      (fun z _ => by show -chi k * -α (-star z) = -(-chi k * α (-star z)); ring) h).symm
  · rfl

theorem sg_shift (s : Side) (h : HField) (c : ℝ) : sgF s (shift h c) = shift (sgF s h) (s.sign * c) := by
  cases s
  · show flip (shift h c) = shift (flip h) (-1 * c); rw [N63_6Fin.flip_shift]; congr 1; ring
  · show shift h c = shift h (1 * c); rw [one_mul]

theorem shift_add' (h : HField) (x y : ℝ) : shift (shift h x) y = shift h (x + y) := by
  refine N25_2Pin.fld_ext fun ψ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

/-- **A field in two charts one after the other**, which together are a translation. -/
theorem chart_field {U : HField} (hR : Conf R) (hα : ContinuousOn α H) {r : ℝ} {E : EndChart} (hd : DifferentiableOn ℂ E.coord H) (hi : InjOn E.coord H)
    (hm : MapsTo E.coord H H) (hβ : ContinuousOn E.arg H) {c T : ℝ} (h1 : ∀ z ∈ H, R (E.coord z) = z + (c : ℂ)) (h2 : ∀ z ∈ H, α (E.coord z) + E.arg z = T)
    (m : ℝ) : E.pull k r (shift (coordField hWin R α (chi k) U) m) = shift (moveField (hCap r) (c : ℂ) 0 U) (m - chi k * T) := by
  have hs := cap_H r
  rw [← N40_3Fin.coord_shift hR.hol hR.inj hR.maps hα]
  refine (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap r) (chi k) hR.hol hR.inj hR.maps hα (hd.mono hs) (hi.mono hs) (hm.mono_left hs)
    (hβ.mono hs) (j := fun z => z + (c:ℂ)) (c := fun _ => T) (fun z hz => h1 z (hs hz)) (fun z hz => h2 z (hs hz)) _).trans ?_
  have hc : ∀ z ∈ points (hCap r), z + (c:ℂ) ∈ H := fun z hz => (N27_3K4.add_mem c).2 (hs hz)
  exact N21_2Fin.pullAdd_shift (U := hWin) (V := hCap r) (f := fun z => z + (c:ℂ)) (g := fun _ => 0) (g' := fun _ => -chi k * T) (by fun_prop)
    (fun _ _ _ _ e => add_right_cancel e) hc continuousOn_const m (chi k * T) (fun _ _ => by show -chi k * T = 0 - chi k * T; ring) U

variable {a : Arrival} {i : ℕ}

theorem viewed_eq (a : Arrival) (s : Side) : N62_7Fin.viewed flip a s = moveField hWin ((s.sign * a.port s : ℝ) : ℂ) 0 (sgF s a.unzipped) := by
  cases s
  · show flip (moveField hWin ((a.port .left : ℝ) : ℂ) 0 a.unzipped) = moveField hWin ((-1 * a.port .left : ℝ) : ℂ) 0 (flip a.unzipped)
    rw [neg_one_mul]; exact (N62_6Fin.move_flip _ _).symm
  · show moveField hWin ((a.port .right : ℝ) : ℂ) 0 a.unzipped = moveField hWin ((1 * a.port .right : ℝ) : ℂ) 0 a.unzipped
    rw [one_mul]

/-- The field of a copy with an angle, seen from a side. -/
theorem copy_field (hg : gapV a i ≠ 0) (s : Side) (c : ℝ) : sgF s (shift (ofV a i) c) =
    shift (coordField hWin (sgR s (localCoord (Rm a i))) (sgA s (alp a i)) (chi a.k) (sgF s a.unzipped)) (s.sign * (c - a.θ * chi a.k)) := by
  show sgF s (shift (shift (coordField hWin (localCoord (Rm a i)) (alp a i) (chi a.k) a.unzipped) (-(a.θ * chi a.k))) c) = _
  rw [shift_add', sg_shift, sg_coord s (mob_conf (Rm_mob hg)) (alp_lift hg).1]
  congr 1; ring

/-- Two translations and a height. -/
theorem move_move (r x y c : ℝ) (U : HField) : moveField (hCap r) (y : ℂ) 0 (shift (moveField hWin (x : ℂ) 0 U) c) = shift (moveField (hCap r) ((x + y : ℝ) : ℂ) 0 U) c := by
  have hs := cap_H r
  have hc : ∀ (z : ℂ) (t : ℝ), z ∈ H → z + (t:ℂ) ∈ H := fun z t hz => (N27_3K4.add_mem t).2 hz
  have h1 := N21_2Fin.pullAdd_shift (U := hWin) (V := hCap r) (f := fun z => z + (y:ℂ)) (g := fun _ => 0) (g' := fun _ => 0) (by fun_prop)
    (fun _ _ _ _ e => add_right_cancel e) (fun z hz => hc z y (hs hz)) continuousOn_const c 0 (fun _ _ => (sub_zero _).symm) (moveField hWin (x : ℂ) 0 U)
  rw [sub_zero] at h1
  refine h1.trans ?_
  congr 1
  have h2 := N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap r) (f := fun z => z + (x:ℂ)) (g := fun z => z + (y:ℂ)) (j := fun z => z + ((x + y : ℝ):ℂ))
    (a := fun _ => 0) (b := fun _ => 0) (c := fun _ => 0) 0 (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) (fun z hz => hc z x hz) continuousOn_const
    (by fun_prop) (fun _ _ _ _ e => add_right_cancel e) (fun z hz => hc z y (hs hz)) continuousOn_const (fun z _ => by
      show z + (y:ℂ) + (x:ℂ) = z + ((x + y : ℝ) : ℂ); push_cast; ring) (fun _ _ => add_zero _) U
  simpa [coordField, moveField] using h2

end IGBlueprint.Lib.N69_3Fin
