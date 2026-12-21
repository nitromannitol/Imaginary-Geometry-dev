import IGBlueprint.Lib.N28_2HelperSample
import IGBlueprint.Lib.N28_2FieldTransport

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- An actual recruited ordinary helper, whose full amplitude and
ray were retained, reads the original marked conic sheet on every
smaller common observation window. -/
theorem recruited_field_on_subwindow {p : Seed} (hk : flowing p.q)
    {U V O W Q : Window} (hV : V≠⊤) (hOU : O≤U) (hQ : Q≤U) (hWQ : W≤Q)
    (hWO : W≤O) (hOV : O≤V) {l j L : Sheet}
    (hl : l.«over» O) (hj : j.«over» Q) (he : EqOn l.log j.log (points W))
    {z : ℂ} {β : ℝ} {g : Fld (around V z)} {h : Fld U}
    (hEq : moveField O (-z) (-β*chi p.q) g=l.field O p h) :
    L.field W (.flow p.q 0 0) (moveField V (-z) (-β*chi p.q) g) = restrictField W (j.field Q p h) := by
  rw [ordinary_sheet_field hk L W]
  have hR : restrictField O (moveField V (-z) (-β*chi p.q) g)=l.field O p h := by
    rw [restrict_helper_move hV hOV z (β*chi p.q)]
    simpa only [neg_mul] using hEq
  calc
    restrictField W (moveField V (-z) (-β*chi p.q) g) =
        restrictField W (restrictField O (moveField V (-z) (-β*chi p.q) g)) :=
      (N5_4.restrict_restrict hWO hOV _).symm
    _ = restrictField W (l.field O p h) := congrArg (restrictField W) hR
    _ = l.field W p h := restrict_sheet_field hOU hWO hl h
    _ = j.field W p h := sheet_field_eq hl hj hWO hWQ he
    _ = restrictField W (j.field Q p h) := (restrict_sheet_field hQ hWQ hj h).symm

end IGBlueprint.Lib.N28_2
