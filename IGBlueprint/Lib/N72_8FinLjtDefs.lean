import IGBlueprint.Lib.N72_8FinTsnRp2
import IGBlueprint.Lib.N72_8FinLjsDefs

/-!
# Node 72.8: `LandJoinT` and its parts

As `N72_8FinLjsDefs`. The walk of the cuts is now chosen BEFORE the cuts and before the size of the receiver: it belongs to the landing. Then there is a half disc at the landing
which is seen in the chart of the walk off the whole walk (`nearK`), and all cuts and receivers in this half disc serve. `CutFam`, `LandAcc` as in `N72_8FinLjnDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljt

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
open Ljs (lapT)

/-- All points over the half disc of radius `r` at the point `y` of the line. -/
def nearK (d : IGBlueprint.ConeCollision) (y r : ℝ) : Region := {z | ∃ u : ℂ, 0 < u.im ∧ ‖u - y‖ < r ∧ coneProjection z = coneProjection (d.embed (pt u))}

/-- **The cuts**: as `CutPickR`, near a point `y` of the lap which is not over the open disc; the walk of the cuts goes through `y` and leaves the half disc at `y` free. -/
def CutPickT : Prop := ∀ p, Fit p → ∃ Z : ℕ → N72_3Fin.Rec → ℝ, (∀ n, Measurable (Z n)) ∧
  ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ y ∈ Ioo (-1 : ℝ) 0, d.embed (realPt y) ∉ half → ∃ r > 0, -1 < y - r ∧ y + r < 0 ∧ ∀ y₀ y₁ : ℝ, y - r ≤ y₀ → y₀ < y₁ → y₁ ≤ y + r →
      ∃ n, Z n (rcd p x) ∈ Ioo y₀ y₁ ∧ (∀ j : ℕ, d.embed (realPt (Z n (rcd p x) + j)) ∈ half) ∧
        ∀ τ ∈ Ioo (0 : ℝ) 1, (d.old .right).run τ = d.embed (realPt (Z n (rcd p x))) → CutTimeT p S x (d.old .right) τ (lapT d (y - r) (y + r)) (nearK d y r)

/-- **From a cut close to the landing the stage runs through the landing**, for each half disc in which the walk of the cut is good. Not random. -/
def CutRunT : Prop := ∀ p, Fit p → ∀ (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision), Good p x.1 → shape p x (banks p x) → Cur p S x d →
  ∀ U : TestFamily, MarkSet (dual p.K) U → Rigid (dual p.K) U → ∀ c' : ℝ, 1 < c' → ∀ 𝒯 : Side → ℕ → TestFamily, Tok U p c' 𝒯 (fun _ _ _ => ∅) →
    Prs p 𝒯 (x.1.W (T p x.1)) (fut p x).2 d → (∀ s j t, 1 ≤ j → excursionRecord d s j t → d.embed (realPt (d.reading s t)) ∈ half) →
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∃ (j : ℕ) (y : ℝ), 1 ≤ j ∧ 0 < gap p s j ∧ (wrd p s j).ready ∧
      y - j ∈ Ioo (-1 : ℝ) 0 ∧ d.embed (realPt (y - j)) ∉ half ∧ ∀ r₁ > 0, -1 < y - j - r₁ → y - j + r₁ < 0 → ∃ δ > 0, δ ≤ r₁ ∧
      ∀ ζ ∈ Ioo y (y + δ), d.embed (realPt ζ) ∈ half →
        (∀ τ ∈ Ioo (0 : ℝ) 1, (d.old .right).run τ = d.embed (realPt (ζ - j)) → CutTimeT p S x (d.old .right) τ (lapT d (y - j - r₁) (y - j + r₁)) (nearK d (y - j) r₁)) →
        ∃ R : ℚ, (0 : ℝ) < R ∧ (R : ℝ) < rad ζ ∧ ∀ g, Near p U x s j ζ R g → CutAtT p S x d s (banks p x s) t (heldS (dual p.K) (wrd p s j, 0) g)

/-- **`LandJoinT` from its parts.** -/
theorem landJoinT_of (hM : Merge) (h1 : CutPickT) (h2 : Ljn.CutFam) (h3 : Ljn.LandAcc) (h4 : CutRunT) : LandJoinT := by
  intro p hp
  obtain ⟨U, hU, hR⟩ := Ljn.exists_both (N72_4Fin.flow hp)
  obtain ⟨c', hc', hfine⟩ := N72_4Fin.rst
  obtain ⟨𝒯, t1, t2⟩ := Lst.exists_tok hp hR hfine (B := fun _ _ _ => ∅) fun _ _ _ _ => ae_of_all _ fun _ => notMem_empty _
  obtain ⟨Z, hZ, hcut⟩ := h1 p hp
  obtain ⟨w, P, hF, hfam⟩ := h2 p hp U hU Z hZ
  refine ⟨w, P, hF, fun G hG S hS => ?_⟩
  filter_upwards [hcut S hS, hfam G hG, h3 p hp S hS, Lst.merge_cur hM hp t1, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)]
    with x k1 k2 k3 k4 k5 hf hs d hd s t ht hl
  obtain ⟨j, y, hj, hg, hr, hy, hyn, hrun⟩ := h4 p hp S x d (k5 hf) hs hd U hU hR.rigid c' hc' 𝒯 t2 (k4 hf d hd.rcd hd.root) (k3 hf hs d hd) s t ht hl
  obtain ⟨r₁, hr1, a1, a2, hpick⟩ := k1 hf hs d hd (y - j) hy hyn
  obtain ⟨δ, hδ, hδr, hrun⟩ := hrun r₁ hr1 a1 a2
  obtain ⟨m, hm, hm1, hm2⟩ := hpick (y - j) (y - j + δ) (by linarith) (by linarith) (by linarith)
  obtain ⟨R, r1, r2, hC⟩ := hrun (Z m (rcd p x) + j) ⟨by linarith [hm.1], by linarith [hm.2]⟩ (hm1 j) (by rw [add_sub_cancel_right]; exact hm2)
  obtain ⟨n, g, g1, g2, g3⟩ := k2 hf m s j R hj hg hr ⟨by linarith [hm.1, hy.1], by linarith [hm.2]⟩ r1 r2
  exact ⟨n, g, g1, by rw [g2]; exact hC g g3⟩

end IGBlueprint.Lib.N72_8Fin.Ljt
