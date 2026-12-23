import IGBlueprint.Lib.N11_3RmuOld
import IGBlueprint.Lib.N11_4CrlLift
import IGBlueprint.Lib.N11_4Wch
import IGBlueprint.Lib.N11_4PokFin
import IGBlueprint.Lib.N11_4RdnFinal
import IGBlueprint.Lib.N11_3RmuOne
import IGBlueprint.Lib.S2_N11_4ProtectedArrPiece
import IGBlueprint.Lib.S2_N11_4FrWFront
import IGBlueprint.Lib.S2_N11_4FrJoinDep
import IGBlueprint.Lib.S2_N11_4ArrivalDesign
import IGBlueprint.Lib.S2_N11_4MiddleDesign

/-! # Node 11.4: the join of what is proved, for the protected chord and for the redrawn record

Every hypothesis which has a proof in the library is put in: 11.1 (`n11_1W`), 11.3 (`n11_3WR`, `singleW_closed`),
`PastOkStmt` (`pastOk`), `WallChangeStmt` (`wallChange`), `Pieces` (`pieces_ok`), `ReadingsDown` (`readingsDown`),
`FrontRoomStep` (`frontRoom`), and the crossing lift inside `redraw_record_of_walls`.

* `redraw_record_left`: left are `DepartureStmt`, `ArrivalLocalStmt`, `MiddleStmt`, `RedrawPieces`, `ReadingsUp`.
* `protected_longer_left`: left are `DepartureStmt`, `ArrivalLocalStmt`, `MiddleStmt`, `ReadingsUp`.
* `redraw_record_designs`, `protected_longer_designs`: the same from the designs. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Jn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Protected
open IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Gate
open IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rec IGBlueprint.R11w.Wall IGBlueprint.Root11_4Redraw

/-- Both readings, from the first one. -/
theorem readings_left {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none)
    (hU : ReadingsUp k p) : Readings k p :=
  readings_of_up_down hU (N11_4Rdn.readingsDown hk hp hw)

/-- `ReadPieces0`, from the first reading. -/
theorem readPieces0_left {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (hw : p.one = none)
    (hU : ReadingsUp k p) : ReadPieces0 k p := fun c => by
  filter_upwards [readPieces_all (readings_left hk hp hw hU) c] with L h A _
  exact h A

/-- **The record of the redrawn chord**, with all proved parts put in. -/
theorem redraw_record_left (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (hP : RedrawPieces k p) (hU : ReadingsUp k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 :=
  Crl.redraw_record_of_walls hdep harr hmid N11_3Rmu.n11_1W N11_3Rmu.n11_3WR k hk p hp hw hP
    (pastOk hk hp hw (pieces_ok hp hk)) (readPieces0_left hk hp hw hU) wallChange

/-- The single transition in the words of `N11_4Protected`. -/
theorem singleW_left : N11_4Protected.SingleW := N11_3Rmu.singleW_closed

/-- **The comparison with the longer tubes**, with all proved parts put in. -/
theorem protected_longer_left (hdep : DepartureStmt) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) (hU : ReadingsUp k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Protected.Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
              ENNReal.ofReal M * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S) :=
  protected_longer singleW_left k hk p
    (protected_stroke hk p hdep harr hmid (pieces_ok hp hk) (readPieces_of (readings_left hk hp hw hU)))

/-! ### From the designs -/

/-- `DepartureStmt` from what is left of it. -/
theorem departure_left (P6 : N11_4Fre.RearRoomStep) (hR : N11_4Fre.RedrawDesign) (hW : N11_4Fre.WalkDesign) :
    DepartureStmt :=
  N11_4Fre.departureStmt_of_shapes N11_4FrW.frontRoom P6 hR hW

theorem redraw_record_designs (P6 : N11_4Fre.RearRoomStep) (hR : N11_4Fre.RedrawDesign) (hW : N11_4Fre.WalkDesign)
    (harr : N11_4F.ArrivalDesign) (hmid : MiddleDesign)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (hP : RedrawPieces k p) (hU : ReadingsUp k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Admissible0 p L A →
      ∃ D₀ : ℝ, 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ w ∈ C.wTest p L D, ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 →
            p.redraw k (shields w) (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) = 0 :=
  redraw_record_left (departure_left P6 hR hW) (N11_4F.arrivalStmt_of_design harr) (middleStmt_of_design hmid)
    k hk p hp hw hP hU

theorem protected_longer_designs (P6 : N11_4Fre.RearRoomStep) (hR : N11_4Fre.RedrawDesign)
    (hW : N11_4Fre.WalkDesign) (harr : N11_4F.ArrivalDesign) (hmid : MiddleDesign)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) (hU : ReadingsUp k p) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Protected.Admissible p L A →
      ∃ M D₀ : ℝ, 0 < M ∧ 40*L < D₀ ∧
        ∀ C : Copy A, C.compatible → ∀ D : ℝ, D₀ ≤ D → p.clearEnds (D-40*L) → ∀ out,
          ∀ S : Set Curve, MeasurableSet S →
            p.reference k (C.mTest L D out false ∩ C.middle L D out ⁻¹' S) ≤
              ENNReal.ofReal M * p.reference k (C.mTest L D out true ∩ C.middle L D out ⁻¹' S) :=
  protected_longer_left (departure_left P6 hR hW) (N11_4F.arrivalStmt_of_design harr) (middleStmt_of_design hmid)
    k hk p hp hw hU

end IGBlueprint.R11w.Jn
