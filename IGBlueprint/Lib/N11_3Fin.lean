import IGBlueprint.Lib.N11_3FinAsm
import IGBlueprint.Lib.N11_3FinMkvB
import IGBlueprint.Lib.N11_3FinRevB

/-! # Node 11.3: cutting an active terminal arc in either direction

The statement in the blueprint (`IGBlueprint.n11_3`) allows the auxiliary point `F.fixed.launch` to lie on `F.box.w`; then
the half on the departures fails. Here

* `n11_3_arrivals` is the half on the arrivals, exactly as typed there;
* `n11_3_departures` is the half on the departures under the one further hypothesis `F.fixed.launch ∉ F.box.w`;
* `n11_3_both` has both with the same constants, and `n11_3_corrected` has the conclusion of `IGBlueprint.n11_3` word for
  word under the further hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint

theorem n11_3_both (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (_hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧ F.arrivals k r N B δ H p M ∧
      (F.fixed.launch ∉ F.box.w → F.departures k r N B δ H p M) :=
  both_of markov reverse k δ B H hk hd hB N r hr F hf

/-- The arrivals, as typed in the blueprint. -/
theorem n11_3_arrivals (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧ F.arrivals k r N B δ H p M := by
  obtain ⟨p, M, hp, hM, h, -⟩ := n11_3_both k δ B H hk hd hB hH N r hr F hf
  exact ⟨p, M, hp, hM, h⟩

/-- The departures, if the auxiliary point is not on `w`. -/
theorem n11_3_departures (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) (hq : F.fixed.launch ∉ F.box.w) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧ F.departures k r N B δ H p M := by
  obtain ⟨p, M, hp, hM, -, h⟩ := n11_3_both k δ B H hk hd hB hH N r hr F hf
  exact ⟨p, M, hp, hM, h hq⟩

/-- **Node 11.3**, with the auxiliary point not on `w`. -/
theorem n11_3_corrected (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (hH : 0 < H)
    (N : ℕ) (r : Side → ℝ) (hr : ∀ s, -2 < r s) (F : BoxData) (hf : F.valid N H) (hq : F.fixed.launch ∉ F.box.w) :
    ∃ p M : ℝ, 0 < p ∧ 0 < M ∧
      F.arrivals k r N B δ H p M ∧ F.departures k r N B δ H p M := by
  obtain ⟨p, M, hp, hM, h1, h2⟩ := n11_3_both k δ B H hk hd hB hH N r hr F hf
  exact ⟨p, M, hp, hM, h1, h2 hq⟩

end IGBlueprint.Lib.N11_3Fin
