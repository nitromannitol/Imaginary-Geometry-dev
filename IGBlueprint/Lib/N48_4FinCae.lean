import IGBlueprint.Lib.N48_4FinCat

/-!
# Node 48.4: the concatenation for almost every field

`cat_ae`: from 34.4, 34.5 and the two statements about the filling which are used of 48.1 and 48.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Open34_4)
open IGBlueprint.Lib.N36_2Fin (flw per dd Two Open34_5)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N48_1Fin (pairG givenG blockG)

variable {K : ℝ} {G : HGraph}

/-- What is used of 48.1 and 48.3 for the filling `G`. -/
structure Inp (K : ℝ) (G : HGraph) : Prop where
  meas : AEMeasurable (pairG K G) ((criticalPair K).field K)
  blk : ∀ L R, Two (dual K) 0 L R → blockG K G (plaw (sd (dual K))) 0 (wallData L R) (wallSection (dual K) L id) (ctr (dual K))
  giv : ∀ L R, Two (dual K) 0 L R → givenG K G (plaw (sd (dual K))) 0 (wallData L R) (wallSection (dual K) L id) (ctr (dual K))
  chd : ∀ᵐ g ∂(criticalPair K).field K, (pairG K G g).projectsTo half pole (graphPath K (criticalPair K) g) ∧ (pairG K G g).times pole = {1}

/-- The logarithm of the inverted ray. -/
structure Fac (x : PlaneRay) : Prop where
  gen : x.generated
  cont : Continuous x.tipLog
  lo : Tendsto (Complex.re ∘ x.tipLog) atBot atBot
  hi : Tendsto (Complex.re ∘ x.tipLog) atTop atTop
  exp : ∀ s, Complex.exp (x.tipLog s) = x.η s

/-- **The concatenation for almost every field.** -/
theorem cat_ae (h4 : Open34_4) (h5 : Open34_5) (hK : narrow K) (hG : Inp K G) :
    ∃ X : PlaneField → PlaneRay,
      HasLawOn (plaw (sd (dual K))) (fun g => (X g, invertedField (ordinaryInversion (dual K))
        (reduceField (ordinaryInversion (dual K)).r (moveField ⊤ 0 0 g)))) (entrance (ordinaryInversion (dual K))) ∧
      Recovers (plaw (sd (dual K))) (fun g => reduceField (ordinaryInversion (dual K)).r (moveField ⊤ 0 0 g)) X ∧
      ∀ᵐ h ∂wpField (sd (dual K)).r, Cat K h (X h.rep) ∧ Fac (X h.rep) := by
  have hk := flw hK.1
  have hp := sector_flow hK
  obtain ⟨L, R, hT, hw⟩ := walls_ae hK
  obtain ⟨e, X, h7, h8, h9⟩ := rlz_ae h4 h5 hK hT
  obtain ⟨S, hS, h10⟩ := okk_ae_all (hG.giv L R hT) (okk_ae hK hG.chd) hG.meas
  refine ⟨X, h7, h8, ?_⟩
  have hg := good hk
  filter_upwards [hw, N40_3Fin.of_plaw hg h9, N40_3Fin.of_plaw hg h10, N40_3Fin.of_plaw hg (hG.blk L R hT), N40_4Fin.shapeStep K _ hp,
    N40_4Fin.ae_two hp, N40_4Fin.ae_origin_line hp (π / 2), N40_4Fin.ae_origin_line hp (3 * π / 2)]
    with h ⟨a1, a2, a3⟩ ⟨a4, a5⟩ a6 a7 a8 b1 b2 b3
  obtain ⟨m, hm⟩ := N40_4Fin.sector_shift (sd (dual K)) h
  have e1 : (wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h))).1.pos =
      deck m ∘ N40_3Fin.wl (sd (dual K)) (π / 2) h.rep := by
    show (sheets _ (π/2) (originRay _ (π/2) (sectorField _ h)).sequence 0).pos = _
    rw [hm, N40_4Fin.wl_eq b2.1]; exact (b2.2 m).2
  have e2 : (wallLines (sd (dual K)) (sectorWalls (sd (dual K)) (sectorField (sd (dual K)) h))).2.pos =
      deck m ∘ N40_3Fin.wl (sd (dual K)) (3 * π / 2) h.rep := by
    show (sheets _ (3*π/2) (originRay _ (3*π/2) (sectorField _ h)).sequence 0).pos = _
    rw [hm, N40_4Fin.wl_eq b3.1]; exact (b3.2 m).2
  have hT' := b1.deck_two m
  rw [← e1, ← e2, a2] at hT'
  have hin : InjOn Complex.exp ((incidentPair (dual K) (wls (L h.rep) (R h.rep)) .left).1.gapRegion
      (incidentPair (dual K) (wls (L h.rep) (R h.rep)) .left).2) := by
    have := a8.2.2.2.1
    unfold sectorInterior at this
    show InjOn Complex.exp _
    rw [← a2]; exact this
  obtain ⟨E, E', D, H⟩ := a5 _ _ rfl hT'.le hT'.next hin
  have hI : (incidentPair (dual K) (wls (L h.rep) (R h.rep)) .left).1.I = univ := by
    rw [← a2]; exact (line_iff.1 a8.1).1
  refine ⟨cat_det (G := G) hK a2 a8 a3 H a4 (fun l hl hs => ?_) fun l hl hs => ?_, ⟨H.gen, H.lift_cont, H.lift_bot, H.lift_top, H.exp_tip⟩⟩
  · rw [a1]; exact (a7 l hl hs).2
  · rw [a1]; exact okk_det a4 H.str hI hin hS a6 hl hs

end IGBlueprint.Lib.N48_4Fin
