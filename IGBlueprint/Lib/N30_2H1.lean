import IGBlueprint.Lib.N30_2Around
import IGBlueprint.Lib.N30_2Cpl

/-!
# Cards 022 and 06 without hypothesis H1

The proper-data hypothesis `hprop` of `recovery_clauses`, `nest_of_samples`,
`cont_all_of_samples` and `recovers_complement` follows from `d.samples`
(`Lib.N30_2Around.hprop_of_samples`). This file stays below `S30Marked`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_2H1

open IGBlueprint IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_2Around

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- Clauses 1, 3 and 4 of `marked` (card 022), with H1 discharged. -/
theorem recovery_clauses' [NeZero n] (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ)
    (ha : Schedule.adapted d.b.U d.z P γ s .geometric ∨ Schedule.adapted d.b.U d.z P γ s .all)
    (hc : ∀ᵐ x ∂P, Schedule.noFull (s x)) :
    let Z := fun x => Schedule.record d.b.U d.z (γ x) (s x) .geometric
    let R := fun x => Schedule.record d.b.U d.z (γ x) (s x) .all
    let J := fun x => Jv d.b.U d.z (γ x) (s x)
    AEMeasurable Z P ∧ Recovers P R (fun x => (Z x, J x)) ∧ Recovers P (fun x => (Z x, J x)) R :=
  recovery_clauses d hf ha hc (hprop_of_samples d hf)

/-- A.s. nesting of all labels, with H1 discharged. -/
theorem nest_of_samples' (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} (hf : d.samples P h γ) :
    ∀ᵐ x ∂P, ∀ l, N30_2Cpl.Nest (around d.b.U (d.z l)) (γ x l) :=
  N30_2Cpl.nest_of_samples d hf (hprop_of_samples d hf)

/-- A.s. continuity at all levels, with H1 discharged. -/
theorem cont_all_of_samples' (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} (hf : d.samples P h γ) :
    ∀ᵐ x ∂P, ∀ l k, Cont (γ x l k) :=
  N30_2Cpl.cont_all_of_samples d hf (hprop_of_samples d hf)

/-- K3 (clause 2 of `marked`, card 06), with H1 discharged. -/
theorem recovers_complement' [NeZero n] (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ)
    (ha : Schedule.adapted d.b.U d.z P γ s .geometric ∨ Schedule.adapted d.b.U d.z P γ s .all)
    (hc : ∀ᵐ x ∂P, Schedule.noFull (s x)) :
    Recovers P (fun x => Schedule.record d.b.U d.z (γ x) (s x) .geometric)
      (fun x => Schedule.outside d.b.U d.z (γ x) (s x)) :=
  N30_2Cpl.recovers_complement d hf ha hc (hprop_of_samples d hf)

end IGBlueprint.Lib.N30_2H1
