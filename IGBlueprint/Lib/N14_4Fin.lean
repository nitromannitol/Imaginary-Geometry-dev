import IGBlueprint.Lib.N14_4FinUn
import IGBlueprint.Lib.N14_4FinStk
import IGBlueprint.Lib.N14_1FinEnd

/-!
# Node 14.4 from 14.1

`n14_4_of`: the text of `n14_4` from the text of `n14_1`. `n14_4_of_four`: the same from the existence of a pair at `k = 4` alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N14_4Fin
open IGBlueprint

/-- **14.4 from 14.1.** -/
theorem n14_4_of
    (H : ∀ (k : ℝ) (_ : ordinary k) (w : Word) (_ : w.legal) (U : Region) (a b : Sph) (f : SphereMap) (_ : StripChart f U a b),
      (∃! μ, BichordIn f k w μ) ∧
      ∀ μ, BichordIn f k w μ →
        μ.map Prod.fst = chordIn f k (w.more 0 2) ∧
        μ.map Prod.snd = chordIn f k (w.more 2 0))
    (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal)
    (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b)
    (n : ℕ) (hn : 2 ≤ n) :
    (∃! μ : Measure (Fin n → Curve), OrderedIn f k w μ) ∧
    (k < 4 → ∀ μ : Measure (Fin n → Curve), OrderedIn f k w μ →
      let P := (w.more 0 (2*(n-1 : ℕ))).field k
      HasLawOn P (fun h i => (stackGraph k w h i).map f) μ ∧
      ∀ i : Fin n, PathOf k (w.stack i) P (fun h => shift h (-2*i.val*lam k))
        (fun h => stackGraph k w h i)) := by
  have h := N14_4FinEx.n14_4_i H k hk w hw U a b f hf n hn
  exact ⟨h, N14_4FinStk.clause_two hk hw hf hn h⟩

/-- **14.4 from the existence of a pair at `k = 4`.** -/
theorem n14_4_of_four
    (h4 : ∀ w : Word, w.legal → ∃ ν, Bichord 4 w ν ∧ ν.map Prod.fst = chordal 4 (w.more 0 2) ∧ ν.map Prod.snd = chordal 4 (w.more 2 0))
    (k : ℝ) (hk : ordinary k) (w : Word) (hw : w.legal)
    (U : Region) (a b : Sph) (f : SphereMap) (hf : StripChart f U a b)
    (n : ℕ) (hn : 2 ≤ n) :
    (∃! μ : Measure (Fin n → Curve), OrderedIn f k w μ) ∧
    (k < 4 → ∀ μ : Measure (Fin n → Curve), OrderedIn f k w μ →
      let P := (w.more 0 (2*(n-1 : ℕ))).field k
      HasLawOn P (fun h i => (stackGraph k w h i).map f) μ ∧
      ∀ i : Fin n, PathOf k (w.stack i) P (fun h => shift h (-2*i.val*lam k))
        (fun h => stackGraph k w h i)) :=
  n14_4_of (fun k hk w hw U a b f hf => N14_1FinEnd.n14_1_of_four h4 k hk w hw U a b f hf) k hk w hw U a b f hf n hn

end IGBlueprint.Lib.N14_4Fin
