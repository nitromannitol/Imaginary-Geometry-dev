import IGBlueprint.Lib.N72_6FinText

/-!
# Node 72.7: the statement in the wording of the shared main

`Statement` is `n72_7` of `S72Collision` of the shared main. Names of `N72_3FinText` (`banks`, `markedLaw`, `oriented`, `record`), of `N72_5FinDefs` (`WalkTests`, `Full`, `Passes`,
`OldLap`) and of `N72_6FinText` (`glued`). Written again here, word for word after `S72ConeData`: `Visit`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Lib.N72_3Fin (markedWord markedLaw shape banks ConeCollision oriented)
export IGBlueprint.Lib.N72_5Fin (WalkTests Full Passes OldLap)
export IGBlueprint.Lib.N72_6Fin (glued)

/-- Their `ConeProfile.Visit`: the bank of side `s` passes its own point at `t`. -/
def Visit (p : ConeProfile) (T : WalkTests) (x : DiskPair) (s : Side) (B : Curve) (t : ℝ) :=
  ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Passes p T x (s.θ+π) B l r

/-- **72.7** in the wording of the shared main. -/
def Statement : Prop := ∀ (p : ConeProfile) (_hp : p.good) (_hr : p.a₀ ≤ p.r)
    (_hc : p.c < avoid p.K) (T : WalkTests) (_hT : Full (dual p.K) T),
    ∀ᵐ x ∂markedLaw p, oriented p x fun p x =>
      ∃ d : ConeCollision, d.record p x ∧ OldLap d T p x ∧ glued d p x ∧
      let Z := banks p x
      let F := coneProjection
      let q := d.embed (realPt d.foot)
      (∃ t ∈ Ioo (0 : ℝ) 1, (Z .right).run t = q ∧ Visit p T x .right (Z .right) t) ∧
      (crit p.K < p.c → ∃ s t, t ∈ Ioo (0 : ℝ) 1 ∧ (Z s).run t = d.lap.start ∧
        F d.lap.start ∈ disc ∧ Visit p T x s (Z s) t) ∧
      (p.c = crit p.K →
        ∃ t ∈ Ioo (0 : ℝ) 1, (Z .left).run t = d.lap.start ∧
          Visit p T x .left (Z .left) t ∧
          ∃ v ∈ Ioo (0 : ℝ) t, (Z .left).run v = d.embed (realPt (1+d.foot)) ∧
            ((Z .left).part v t).map F = (d.lap.between q d.lap.finish).map F)

end IGBlueprint.Lib.N72_7Fin
