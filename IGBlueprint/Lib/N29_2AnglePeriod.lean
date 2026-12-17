import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N24_5Ray

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- One angular period preserves the reduced field and increases the selected lift by one.
The statement uses the actual regular field before either angle shift. -/
theorem aligned_next_angle {p : Seed} (hσ : p.σ ≠ 0) (F : WPField p.r → PlaneRay)
    (θ : ℝ) (H : PlaneField) (i : ℤ)
    (hgen : (F (reduceField p.r (shift H (θ * p.σ)))).generated)
    (ha : ((F (reduceField p.r (shift H (θ * p.σ)))).addIndex i).aligned p (shift H (θ * p.σ))) :
    let H' := shift H ((θ + p.r / p.σ) * p.σ)
    F (reduceField p.r H') = F (reduceField p.r (shift H (θ * p.σ))) ∧
      ((F (reduceField p.r H')).addIndex (i + 1)).aligned p H' := by
  let K := shift H (θ * p.σ)
  let H' := shift H ((θ + p.r / p.σ) * p.σ)
  have hs : H' = shift K p.r := by
    change shift H ((θ + p.r / p.σ) * p.σ) = shift (shift H (θ * p.σ)) p.r
    rw [N25_2Pin.shift_shift, add_mul, div_mul_cancel₀ _ hσ]
  have hr : reduceField p.r K = reduceField p.r H' :=
    N21_2.reduce_eq_iff.2 ⟨1, by simpa only [Int.cast_one, one_mul] using hs⟩
  have hf := (N24_5Ray.atTip_of_generated hgen 0).1
  have hal := N29_1.aligned_add_int hf ha 1
  change F (reduceField p.r H') = F (reduceField p.r K) ∧
    ((F (reduceField p.r H')).addIndex (i + 1)).aligned p H'
  rw [← hr, hs]
  exact ⟨rfl, by simpa only [Int.cast_one, one_mul] using hal⟩

end IGBlueprint.Lib.N29_2
