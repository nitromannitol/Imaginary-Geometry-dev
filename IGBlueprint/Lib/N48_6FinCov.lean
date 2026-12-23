import IGBlueprint.Lib.N48_6FinDefs
import IGBlueprint.Lib.N48_4FinOcc
import IGBlueprint.Lib.N48_4FinOkk
import IGBlueprint.Lib.N42_4FinBak

/-!
# Node 48.6: the chords of all lenses, and their covariance

`field_dl`: the field of a lens on another sheet, for any seed. `crd_shf`: the chord of a lens moves with the sheets. `chd_ae`: almost surely the
chords of all scaled occupied lenses are chords which cover both rays in order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_6Fin

open IGBlueprint IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_2 (properLine_deck)
open IGBlueprint.Lib.N36_2Fin (dl project_dl liftMap_dl)
open IGBlueprint.Lib.N40_4Fin (walls)

variable {K : ℝ} {p : Seed} {l : Lens} {g : PlaneField} {m : ℤ} {d : Walls}

/-- **The field of a lens on another sheet.** -/
theorem field_dl (hv : l.valid) (hL : N29_7Fin.LiftOK l) (hi : InjOn l.project H) (p : Seed) (j : ℤ) (h : PlaneField) :
    (dl l j).field p 0 (shift h (j * p.r)) = l.field p 0 h := by
  have hd : DifferentiableOn ℂ l.project H := (N34_5FinDsk.lift_conf hv).1.cexp
  unfold Lens.field
  rw [project_dl]
  have h1 := PlaneTurn.pullAdd_shift (U := ⊤) (V := hWin) hd hi (fun _ _ => mem_univ _) (N48_1Fin.corr_cont hv p) (j * p.r)
    (j * p.r) (g' := fun y => 0 * p.σ - (p.A + p.σ) * ((dl l j).liftMap y).im -
      p.b * ((dl l j).liftMap y).re - p.σ * (dl l j).argument y) (fun y hy => ?_) h
  · rw [sub_self, N25_2Pin.shift_zero] at h1
    exact h1
  · have e4 : ((dl l j).liftMap y).im = (l.liftMap y).im + j * fullTurn := by
      rw [liftMap_dl hL (N29_7Fin.H_sub hy)]
      unfold deck
      rw [Complex.add_im]
      congr 1
      rw [show (fullTurn : ℂ) * (j : ℂ) * Complex.I = ((fullTurn * j : ℝ) : ℂ) * Complex.I by push_cast; rfl, Complex.im_ofReal_mul,
        Complex.I_im, mul_one, mul_comm]
    have e5 : ((dl l j).liftMap y).re = (l.liftMap y).re := by
      rw [liftMap_dl hL (N29_7Fin.H_sub hy), deck_reE]
    have e6 : (p.A + p.σ) * fullTurn = p.r := by
      unfold Seed.A
      rw [sub_add_cancel, div_mul_cancel₀ _ ft]
    show _ = _ - _
    beta_reduce
    rw [e4, e5, show (dl l j).argument y = l.argument y from rfl]
    linear_combination (-(j:ℝ)) * e6

/-- **The chord of a lens on another sheet.** -/
theorem crd_shf (hs : sectorShape K p d) (hl : l.occupied p d) (m : ℤ) (g : PlaneField) :
    crd K p (shift g (m * p.r)) (dl l m) = crd K p g l := by
  have la := (line_iff.1 hs.1).2
  have lc := (line_iff.1 hs.2.1).2
  have hok := (N36_2Fin.incident_dl la (properLine_deck la 0) lc (properLine_deck lc 0) rfl rfl hl.1
    (a' := {(wallLines p d).1 with pos := deck 0 ∘ (wallLines p d).1.pos})
    (c' := {(wallLines p d).2 with pos := deck 0 ∘ (wallLines p d).2.pos})).1
  unfold crd
  rw [field_dl hl.1.1 hok (N40_4Fin.project_conf hl.1 hs.2.2.2.1).2.1 p m g]

/-- The field of a gap has a chord. -/
theorem chd_law (hK : narrow K) : ∀ᵐ f ∂(gapHeights (dual K)).law, Chd (graphPath K (criticalPair K) (sgn K f)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, Chd (graphPath K (criticalPair K) g) := by
    have h2 := N38_4Fin.critical_facts hK
    have h3 : critical K = (paired K (criticalPair K)).map Prod.fst := (N15_6.paired_fst hK0 hw).symm
    rw [h3] at h2
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
      rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
      exact Measure.map_congr (hF.2.mono fun x h => h.symm)
    rw [h5] at h2
    exact (ae_of_ae_map hF.1.aemeasurable h2).mono fun g hg => chd_of_facts hg
  rw [← law_signed hK] at h1
  exact ae_of_ae_map (meas_sgn K).aemeasurable h1

/-- **The chords of all scaled lenses of the sector.** -/
theorem chd_ae (hK : narrow K) (hp : p.sector K) :
    ∀ᵐ x ∂wpField p.r, ∀ l : Lens, l.occupied p (walls p x) → l.scaled → Chd (crd K p (sectorField p x) l) :=
  N42_4Fin.lawStep K p (fun f => Chd (graphPath K (criticalPair K) (sgn K f))) hp (by rw [hp.2.1]; exact chd_law hK)

end IGBlueprint.Lib.N48_6Fin
