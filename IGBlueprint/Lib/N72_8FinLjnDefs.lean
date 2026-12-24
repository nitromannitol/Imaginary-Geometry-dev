import IGBlueprint.Lib.N72_8FinRebDefs
import IGBlueprint.Lib.N72_8FinLst
import IGBlueprint.Lib.N72_4FinFlaFub

/-!
# Node 72.8, `LandJoin`: the parts

* `CutPick`: countably many real functions of the past which are cuts of the old lap, dense in the lap. No future field occurs.
* `CutFam`: the fibre law. For a point `ζ` which is a function of the past, the field after the collision near `ζ` is the field of a held stage, and the path of this stage merges with
  the lines of its field from all rational points. This is the step which replaces "5.2 from a fixed start".
* `LandAcc`: the ends of the excursions of the walls are not over the circle.
* `CutRun` (not random): from a cut close to a landing over the circle the stage runs through the landing.
* `landJoin_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T used72 markedLaw markedWord Good shape banks)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)
open IGBlueprint.Lib.N72_7Fin (Cur seam)
open IGBlueprint.Lib.N72_4Fin (gap fut rad rcd TestFamily Merge excursionRecord)
open IGBlueprint.Lib.N72_4Fin.Mg.Fla (Pt)
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open IGBlueprint.Lib.N69_3Fin (heldS)
open Lst (wgt wrd pfl Prs Tok)

/-- **The cuts.** Countably many measurable functions `Z n` of the record of the past, chosen before the tests. In each interval of the line `(-1, 0)`, which is the lap, there is one of them which
goes over the open disc and is a cut of the old right side. -/
def CutPick : Prop := ∀ p, Fit p → ∃ Z : ℕ → N72_3Fin.Rec → ℝ, (∀ n, Measurable (Z n)) ∧
  ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
    ∀ y₀ y₁ : ℝ, -1 < y₀ → y₀ < y₁ → y₁ < 0 → ∃ n, Z n (rcd p x) ∈ Ioo y₀ y₁ ∧
      (∀ j : ℕ, d.embed (realPt (Z n (rcd p x) + j)) ∈ half) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, (d.old .right).run τ = d.embed (realPt (Z n (rcd p x))) → CutTime p S x (d.old .right) τ

/-- **What the stage of the field `g` has**, seen from the point `ζ`: it is a sample in `U`, near zero its field is the field after the collision near `ζ`, and its path has the
same rest as the line of its field from each rational point, after any common point. -/
structure Near (p : ConeProfile) (U : TestFamily) (x : DiskPair) (s : Side) (j : ℕ) (ζ : ℝ) (R : ℚ) (g : HField) : Prop where
  mem : (wrd p s j, ((sampleStage (dual p.K, wrd p s j, g)).path, g)) ∈ U
  fld : restrictField (hCap R) g = coordField (hCap R) (fun y => y + (ζ : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p (x.1.W (T p x.1)) (fut p x).2 s ζ)
  pts : ∀ q : ℚ, (q : ℝ) ≠ ζ → Pt (dual p.K) (wgt p s j) U (q - ζ) ((sampleStage (dual p.K, wrd p s j, g)).path, g)

/-- **The fibre law** at points which depend on the past. -/
def CutFam : Prop := ∀ p, Fit p → ∀ U : TestFamily, MarkSet (dual p.K) U → ∀ Z : ℕ → N72_3Fin.Rec → ℝ, (∀ n, Measurable (Z n)) →
  ∃ (w : ℕ → Word) (P : ℕ → Measure (DiskPair × HField)), Fam p w P ∧ ∀ G : ℕ → Set (DiskPair × HField), (∀ n, ∀ᵐ y ∂P n, y ∈ G n) →
    ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → ∀ (m : ℕ) (s : Side) (j : ℕ) (R : ℚ), 1 ≤ j → 0 < gap p s j → (wrd p s j).ready →
      Z m (rcd p x) ∈ Ioo (-1 : ℝ) 0 → (0 : ℝ) < R → (R : ℝ) < rad (Z m (rcd p x) + j) →
        ∃ n g, (x, g) ∈ G n ∧ w n = wrd p s j ∧ Near p U x s j (Z m (rcd p x) + j) R g

/-- **No excursion of a wall ends over the circle.** -/
def LandAcc : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s j t, 1 ≤ j → excursionRecord d s j t → d.embed (realPt (d.reading s t)) ∈ half

/-- **From a cut close to the landing the stage runs through the landing.** Not random. -/
def CutRun : Prop := ∀ p, Fit p → ∀ (S : WalkTests) (x : DiskPair) (d : IGBlueprint.ConeCollision), Good p x.1 → shape p x (banks p x) → Cur p S x d →
  ∀ U : TestFamily, MarkSet (dual p.K) U → Rigid (dual p.K) U → ∀ c' : ℝ, 1 < c' → ∀ 𝒯 : Side → ℕ → TestFamily, Tok U p c' 𝒯 (fun _ _ _ => ∅) →
    Prs p 𝒯 (x.1.W (T p x.1)) (fut p x).2 d → (∀ s j t, 1 ≤ j → excursionRecord d s j t → d.embed (realPt (d.reading s t)) ∈ half) →
    ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∃ (j : ℕ) (y δ : ℝ), 1 ≤ j ∧ 0 < gap p s j ∧ (wrd p s j).ready ∧ 0 < δ ∧ (j : ℝ) - 1 < y ∧ y + δ < j ∧
      ∀ ζ ∈ Ioo y (y + δ), d.embed (realPt ζ) ∈ half → (∀ τ ∈ Ioo (0 : ℝ) 1, (d.old .right).run τ = d.embed (realPt (ζ - j)) → CutTime p S x (d.old .right) τ) →
        ∃ R : ℚ, (0 : ℝ) < R ∧ (R : ℝ) < rad ζ ∧ ∀ g, Near p U x s j ζ R g → CutAt p S x d s (banks p x s) t (heldS (dual p.K) (wrd p s j, 0) g)

/-- A family which is good for the lines from real points and rigid for all charts. -/
theorem exists_both {k : ℝ} (hk : flowing k) : ∃ U : TestFamily, MarkSet k U ∧ Rig k U := by
  obtain ⟨U, hU⟩ := N65_1Fin.exists_markSet hk
  obtain ⟨Q, hQ⟩ := exists_rig hk
  have hc : N62_8Fin.Carrier k (U ∩ Q) := ⟨hU.car.1.inter hQ.carrier.1, fun q hq => hU.car.2.1 q hq.1, fun w hw => (hU.car.2.2 w hw).and (hQ.carrier.2.2 w hw)⟩
  exact ⟨U ∩ Q, ⟨hc, fun q hq => hU.good q hq.1, fun q hq q' hq' => hU.same q hq.1 q' hq'.1⟩,
    ⟨hc, fun w₁ w₂ c₁ c₂ g₁ g₂ h1 h2 => hQ.rigid w₁ w₂ c₁ c₂ g₁ g₂ h1.2 h2.2, fun q hq => hQ.reads q hq.2⟩⟩

/-- **`LandJoin` from its parts.** -/
theorem landJoin_of (hM : Merge) (h1 : CutPick) (h2 : CutFam) (h3 : LandAcc) (h4 : CutRun) : LandJoin := by
  intro p hp
  obtain ⟨U, hU, hR⟩ := exists_both (N72_4Fin.flow hp)
  obtain ⟨c', hc', hfine⟩ := N72_4Fin.rst
  obtain ⟨𝒯, t1, t2⟩ := Lst.exists_tok hp hR hfine (B := fun _ _ _ => ∅) fun _ _ _ _ => ae_of_all _ fun _ => notMem_empty _
  obtain ⟨Z, hZ, hcut⟩ := h1 p hp
  obtain ⟨w, P, hF, hfam⟩ := h2 p hp U hU Z hZ
  refine ⟨w, P, hF, fun G hG S hS => ?_⟩
  filter_upwards [hcut S hS, hfam G hG, h3 p hp S hS, Lst.merge_cur hM hp t1, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)]
    with x k1 k2 k3 k4 k5 hf hs d hd s t ht hl
  obtain ⟨j, y, δ, hj, hg, hr, hδ, y1, y2, hrun⟩ := h4 p hp S x d (k5 hf) hs hd U hU hR.rigid c' hc' 𝒯 t2 (k4 hf d hd.rcd hd.root) (k3 hf hs d hd) s t ht hl
  obtain ⟨m, hm, hm1, hm2⟩ := k1 hf hs d hd (y - j) (y + δ - j) (by linarith) (by linarith) (by linarith)
  obtain ⟨R, r1, r2, hC⟩ := hrun (Z m (rcd p x) + j) ⟨by linarith [hm.1], by linarith [hm.2]⟩ (hm1 j) (by rw [add_sub_cancel_right]; exact hm2)
  obtain ⟨n, g, g1, g2, g3⟩ := k2 hf m s j R hj hg hr ⟨by linarith [hm.1], by linarith [hm.2]⟩ r1 r2
  exact ⟨n, g, g1, by rw [g2]; exact hC g g3⟩

end IGBlueprint.Lib.N72_8Fin.Ljn
