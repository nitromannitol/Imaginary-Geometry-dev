import IGBlueprint.Lib.N59_2FinCross
import IGBlueprint.Lib.N59_2FinJoin

/-!
# Node 59.2: uniqueness of the calibrated deck

The three parts are `lift_cover`; `shift_read`, `calibrated_unique` and `landing`; and `joined_read`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N59_2Fin

open IGBlueprint

/-- **59.2.** -/
theorem n59_2 (k φ : ℝ) (u : ℂ) (h : HField) (A : Curve)
    (hk : flowing k) (hu : u ∈ H) (ha : A.liftedStem u) :
    Lift H (localCoord (coverOut u)) coverArgument ∧
    (A.openTrace ⊆ half →
      (∀ n : ℤ, ∀ b, A.coverRead k u h b →
        (A.map (coverShift n)).coverRead k u h (fun s => b s-n*period k)) ∧
      {n : ℤ | (A.map (coverShift n)).calibratedAt k φ u h}.Subsingleton ∧
      (A.calibratedAt k φ u h → firstLandingDirection A)) ∧
    ∀ (n : ℤ) (B Y : Curve), (A.map (coverShift n)).joinedWord B Y u →
      B.trueRead k h (flankHeights k φ) →
        (A.map (coverShift n)).calibratedAt k φ u h :=
  ⟨lift_cover hu, fun ho =>
    ⟨fun n _ hr => shift_read (Stem.of ha ho) n hu hr, calibrated_unique (Stem.of ha ho) hk hu h,
      fun _ => landing ha.2.1⟩,
    fun _ _ _ hj hB => joined_read hu hj hB⟩

/-- The type is that of the frozen statement. -/
example : type_of% @IGBlueprint.n59_2 := @n59_2

end IGBlueprint.Lib.N59_2Fin
