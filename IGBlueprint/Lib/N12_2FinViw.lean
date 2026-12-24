import IGBlueprint.Lib.N12_2FinViwBal
import IGBlueprint.Lib.N12_2FinViwRec

/-!
# Node 12.2: the step `ViewStep`

* `keep_mat`: what is kept of the records depends only on the ends.
* `viewStep`: what is read far out depends only on the ends.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N12_1Fin (Mat)

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile} {H : ℝ}

/-- The ends of two records with the same ends of the arcs. -/
theorem steO_record {n : ℕ} (w w' : Walks) (g : WalkCuts) {x y : Curve}
    (h : ∀ s i, ste n ((walkArc w s i).betweenCuts (g s i)) = ste n ((walkArc w' s i).betweenCuts (g s i))) (hx : ste n x = ste n y) :
    steO n (w.record g, x) = steO n (w'.record g, y) := by
  have key : ∀ (f : Side → Bool → Curve) (x : Curve), steO n (allWalks f, x) =
      ((ste n (f .left true), ste n (f .left false)), (ste n (f .right true), ste n (f .right false)), ste n x) := fun f x => by
    show ((ste n (f .left true), ste n (f .left false).rev.rev), (ste n (f .right true), ste n (f .right false).rev.rev), ste n x) = _
    rw [N14_1.rev_rev_curve, N14_1.rev_rev_curve]
  unfold Walks.record
  rw [key, key, h, h, h, h, hx]

/-- **What is kept of the records depends only on the ends.** -/
theorem keep_mat (S : Sys k p) (H : ℝ) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → ∀ (C : Copy S.A) (u v : Update),
    FineO u.2 → FineO v.2 → u.old = v.old → MatO H u.2 v.2 → keep n (C, S.obs D C u) = keep n (C, S.obs D C v) := by
  obtain ⟨n₀, hn⟩ := ball_band H
  refine ⟨n₀, fun n hn' => ?_⟩
  obtain ⟨D₁, hD₁⟩ := near_ball (r := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨max D₁ |H| + S.L, fun D hD C u v hu hv ho hm => ?_⟩
  have r1 : D₁ ≤ D - S.L := by linarith [le_max_left D₁ |H|]
  have r2 : |H| ≤ D - S.L := by linarith [le_max_right D₁ |H|]
  have key : ∀ {c d : Curve} {g : PairOfCuts}, Good c → Good d → Mat H c d → (∀ e, IsClosed (g e)) → (∀ e, g e ⊆ e.near (D - S.L)) →
      ste n (c.betweenCuts g) = ste n (d.betweenCuts g) := fun {c d g} hc hd h h1 h2 => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := record_mat hc hd h r2 h1 h2
    exact ste_mat a1 a2 a3 (hn n hn') (hD₁ _ r1 .bottom a4) (hD₁ _ r1 .top a5)
  have arc : ∀ s i, ste n ((walkArc u.draws s i).betweenCuts (C.wCut p S.L D s i)) =
      ste n ((walkArc v.draws s i).betweenCuts (C.wCut p S.L D s i)) := fun s i => by
    obtain ⟨g1, g2, g3⟩ := arc_mat hu hv hm s i
    exact key g1 g2 g3 (wCut_closed S C D s i) (wCut_near S C D s i)
  have e0 : C.middle S.L D false u.old = C.middle S.L D false v.old := by rw [ho]
  have e5 : ste n (C.middle S.L D true u.new) = ste n (C.middle S.L D true v.new) :=
    key (mid_good hu.2) (mid_good hv.2) hm.2 (mCut_closed S C D true) (mCut_near S C D true)
  show ((C, C.middle S.L D false u.old), steO n (u.draws.record (C.wCut p S.L D), C.middle S.L D true u.new)) =
    ((C, C.middle S.L D false v.old), steO n (v.draws.record (C.wCut p S.L D), C.middle S.L D true v.new))
  rw [e0, steO_record u.draws v.draws (C.wCut p S.L D) arc e5]

/-- **What is read far out depends only on the ends.** -/
theorem viewStep (S : Sys k p) : ViewStep S := fun _ H _ => ⟨pickV_mat S H, keep_mat S H⟩

end IGBlueprint.Lib.N12_2Fin
