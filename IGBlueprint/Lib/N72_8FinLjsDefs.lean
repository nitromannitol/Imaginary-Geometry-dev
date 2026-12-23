import IGBlueprint.Lib.N72_8FinTsnRep
import IGBlueprint.Lib.N72_8FinLjnEnd

/-!
# Node 72.8, `LandJoinR`: the parts

The repaired stage (`N72_8FinTsnRep`) asks for more on the cut and on the stage. Two of the four parts of `LandJoin` change: `CutPickR` (the walk of a cut covers the lap between two
given points on both sides of the landing, and one step of the walk draws this piece) and `CutRunR` (the path of the stage stays in a smaller half disc). No part on restart points
is needed: a strand of the last turn which dies is followed by a piece of the line, and the lap has no piece on the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T used72 markedLaw markedWord Good shape banks)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N72_4Fin (gap fut rad rcd TestFamily Merge excursionRecord)
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open IGBlueprint.Lib.N69_3Fin (heldS)
open Lst (wgt wrd pfl Prs Tok)
open Ljn (Near)

/-- The times of the lap between the points `a` and `b` of the line. -/
def lapT (d : IGBlueprint.ConeCollision) (a b : ℝ) : Set ℝ := {o | o ∈ Ioo (0 : ℝ) 1 ∧ ∃ y ∈ Ioo a b, (d.old .right).run o = d.embed (realPt y)}

/-- **The cuts**: as `CutPick`, and the walk of the cut covers the lap between `a` and `b` and draws it from the cut on by one step. -/
def CutPickR : Prop := ∀ p, Fit p → ∃ Z : ℕ → N72_3Fin.Rec → ℝ, (∀ n, Measurable (Z n)) ∧
  ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ a b y₀ y₁ : ℝ, -1 < a → a ≤ y₀ → y₀ < y₁ → y₁ ≤ b → b < 0 → ∃ n, Z n (rcd p x) ∈ Ioo y₀ y₁ ∧
      (∀ j : ℕ, d.embed (realPt (Z n (rcd p x) + j)) ∈ half) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, (d.old .right).run τ = d.embed (realPt (Z n (rcd p x))) → CutTimeR p S x (d.old .right) τ (lapT d a b)

/-- **From a cut close to the landing the stage runs through the landing**, and up to then its path stays in a smaller half disc. Not random. -/
def CutRunR : Prop := ∀ p, Fit p → ∀ (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision), Good p x.1 → shape p x (banks p x) → Cur p S x d →
  ∀ U : TestFamily, MarkSet (dual p.K) U → Rigid (dual p.K) U → ∀ c' : ℝ, 1 < c' → ∀ 𝒯 : Side → ℕ → TestFamily, Tok U p c' 𝒯 (fun _ _ _ => ∅) →
    Prs p 𝒯 (x.1.W (T p x.1)) (fut p x).2 d → (∀ s j t, 1 ≤ j → excursionRecord d s j t → d.embed (realPt (d.reading s t)) ∈ half) →
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∃ (j : ℕ) (y δ a b : ℝ), 1 ≤ j ∧ 0 < gap p s j ∧ (wrd p s j).ready ∧ 0 < δ ∧
      -1 < a ∧ a ≤ y - j ∧ y + δ - j ≤ b ∧ b < 0 ∧
      ∀ ζ ∈ Ioo y (y + δ), d.embed (realPt ζ) ∈ half →
        (∀ τ ∈ Ioo (0 : ℝ) 1, (d.old .right).run τ = d.embed (realPt (ζ - j)) → CutTimeR p S x (d.old .right) τ (lapT d a b)) →
        ∃ R : ℚ, (0 : ℝ) < R ∧ (R : ℝ) < rad ζ ∧ ∀ g, Near p U x s j ζ R g → CutAtR p S x d s (banks p x s) t (heldS (dual p.K) (wrd p s j, 0) g)

/-- **`LandJoinR` from its parts.** -/
theorem landJoinR_of (hM : Merge) (h1 : CutPickR) (h2 : Ljn.CutFam) (h3 : Ljn.LandAcc) (h4 : CutRunR) : LandJoinR := by
  intro p hp
  obtain ⟨U, hU, hR⟩ := Ljn.exists_both (N72_4Fin.flow hp)
  obtain ⟨c', hc', hfine⟩ := N72_4Fin.rst
  obtain ⟨𝒯, t1, t2⟩ := Lst.exists_tok hp hR hfine (B := fun _ _ _ => ∅) fun _ _ _ _ => ae_of_all _ fun _ => notMem_empty _
  obtain ⟨Z, hZ, hcut⟩ := h1 p hp
  obtain ⟨w, P, hF, hfam⟩ := h2 p hp U hU Z hZ
  refine ⟨w, P, hF, fun G hG S hS => ?_⟩
  filter_upwards [hcut S hS, hfam G hG, h3 p hp S hS, Lst.merge_cur hM hp t1, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)]
    with x k1 k2 k3 k4 k5 hf hs d hd s t ht hl
  obtain ⟨j, y, δ, a, b, hj, hg, hr, hδ, a1, a2, a3, a4, hrun⟩ := h4 p hp S x d (k5 hf) hs hd U hU hR.rigid c' hc' 𝒯 t2 (k4 hf d hd.rcd hd.root) (k3 hf hs d hd) s t ht hl
  obtain ⟨m, hm, hm1, hm2⟩ := k1 hf hs d hd a b (y - j) (y + δ - j) a1 a2 (by linarith) a3 a4
  obtain ⟨R, r1, r2, hC⟩ := hrun (Z m (rcd p x) + j) ⟨by linarith [hm.1], by linarith [hm.2]⟩ (hm1 j) (by rw [add_sub_cancel_right]; exact hm2)
  obtain ⟨n, g, g1, g2, g3⟩ := k2 hf m s j R hj hg hr ⟨by linarith [hm.1], by linarith [hm.2]⟩ r1 r2
  exact ⟨n, g, g1, by rw [g2]; exact hC g g3⟩

end IGBlueprint.Lib.N72_8Fin.Ljs
