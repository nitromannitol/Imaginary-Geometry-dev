import IGBlueprint.Lib.N69_3FinJjn
import IGBlueprint.Lib.N69_3FinCpy

/-!
# Node 69.3: `JunctStep`

**`junctStep`**: `JunctStep` for every alphabet, from 42.2 (through `copyStep`) and the first clause of 62.6 for `dual K`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (cpyN Reg)
open IGBlueprint.Lib.N47_2Fin (Open42_2)

variable {A : Set ℝ}

/-- What is used of 62.6: its first clause, for the forces `dual K`. -/
def Rule62_6 : Prop := ∀ K, narrow K → N62_6Fin.continuationRule N43_3Fin.flip (dual K)

/-- The weight of the joint for a fixed side. -/
def bS (k : ℝ) (s : Side) (i : ℕ) (ψ : ℝ) : ℝ :=
  if s = .right then ((i+1 : ℕ) : ℝ) * period k - (ψ + π/2) * chi k else (i : ℝ) * period k + (ψ + π/2) * chi k

/-- **The junctions.** -/
theorem junctStep (h62 : Rule62_6) (h42 : Open42_2) (hA : Alphabet A) : JunctStep A := by
  intro D K w u hK hw hu hD
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, ∀ x : ℚ, ∃ m, v m = x := by
    obtain ⟨e, he⟩ := exists_surjective_nat ℚ
    exact ⟨fun m => (e m : ℝ), fun x => (he x).imp fun m h => by show ((e m : ℚ) : ℝ) = x; rw [h]⟩
  have hct := progs_countable hA.count
  have h1 := (ae_ball_iff hct).2 fun q hq => (ae_ball_iff hct).2 fun q' hq' => ae_all_iff.2 fun i : ℕ => ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun j : ℕ =>
    ((ae_all_iff (ι := Side)).2 fun s => pair_rule (w := w) (h62 K hK) hK hw hu D (progs_able hA hq) (progs_able hA hq') i m j (q'.first - π) (bS (dual K) s i (q'.first - π)) s
      (fun m => s.sign * v m) (pr := fun C m => prb s (v m) C) (measurable_pi_iff.2 fun m => meas_prb s (v m)))
  filter_upwards [h1, copyStep h42 hA D K w u hK hw hu hD, land_off (w := w) hK hu D] with g a1 a2 a3 l hS i hi q hq q' hq' hlast hne
  have hc : cpyN (low K w u g) i = i := min_eq_left hi.le
  have hc' : cpyN (low K w u g) (i+1) = i+1 := min_eq_left hi
  refine junct_of hK hu rfl hS.slit (N47_2Fin.outerSteps_valid K w) hS.hit hS.jump (by show Side.right.θ + π - π = _; ring) hi (progs_able hA hq) (progs_able hA hq')
    (a2 l hS i hi.le q hq) (a2 l hS (i+1) hi q' hq') hlast hne ?_ hv fun m j => ?_
  · intro h
    have e : toD u (low K w u g) (i+1) (pt 0) = roundOut u (realPt (low K w u g).x) := congrArg (roundOut u) (toO_zero hS.slit (Nat.succ_ne_zero i))
    rw [e] at h
    unfold HitProgram.aim at h
    split at h
    · exact h
    · exact a3 hS.hit ⟨_, h⟩
  · have h2 := a1 q hq q' hq' i m j (jS (low K w u g)) hS.hit
    simp only [hc, hc'] at h2
    exact h2

end IGBlueprint.Lib.N69_3Fin
