import IGBlueprint.Lib.N36_2FinRadIdx
import IGBlueprint.Lib.N34_5FinDsk

/-!
# Node 36.2, `RadStep`: the field of the target and the match

`target_field`: the field of the target at `a` is the turned field of the disk of the chain. `match_of`: if the path of the chain is
read from the field of the disk (`Rd`) and the turn `i` is the one of the lens, then `Match` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Rad

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5FinDsk (bb gg Psi bom mob bij_bb cont_gg)
open IGBlueprint (radialTarget)

variable {a : ℂ} {θ K k : ℝ}

theorem ne_one {w : ℂ} (hw : w ∈ D) : w ≠ 1 := fun h => by
  have : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  rw [h, norm_one] at this; exact lt_irrefl _ this

theorem half_pt (a : ℂ) {w : ℂ} (hw : w ∈ D) : diskToHalf a (pt w) = pt (bom a w) := by
  show (if w = 1 then pole else pt ((a - w * star a) / (1 - w))) = _
  rw [ite_eq_right (ne_one hw)]; rfl

theorem bb_turn (a w : ℂ) (θ : ℝ) : bb a θ (cis θ * w) = bom a w := by
  unfold bb; rw [← mul_assoc, cis_neg_mul, one_mul]

theorem target_field (hK : 0 < K) (hk : k = dual K) (ha : a ∈ H) (f : HField) :
    diskTargetField K a f = rot θ (-(chi K * θ)) (Psi k a θ (-f)) := by
  have hB := bij_bb (θ := θ) ha
  have hT := bij_turn θ
  have hchi : chi k = -chi K := by
    have h1 := N72_10Fin.chi_neg_dual hK
    rw [hk]; linarith
  have hgb : ContinuousOn (fun w => gg k a θ (bb a θ w)) (points dWin) := by
    rw [points_dWin]; exact (cont_gg k ha).comp hB.1.continuousOn hB.2.mapsTo
  unfold rot Psi
  rw [neg_neg, N4_6FieldCompose.pullAdd_comp (by rw [points_dWin]; exact hB.1) (by rw [points_dWin]; exact hB.2.injOn)
    (by rw [points_dWin]; exact hB.2.mapsTo) hgb hT.1 hT.2.injOn hT.2.mapsTo continuousOn_const]
  refine N14_1.pullAdd_congrOn (fun w hw => ?_) (fun w hw => ?_) f
  · rw [points_dWin] at hw
    show value (diskToHalf a (pt w)) = bb a θ (cis θ * w)
    rw [half_pt a hw, bb_turn]; rfl
  · rw [points_dWin] at hw
    have hn : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    show -chi K * (π / 2 - 2 * (1 - w).arg) = gg k a θ (bb a θ (cis θ * w)) + -(chi K * θ)
    have h1 := N34_5FinDsk.arg_one ha (N34_5FinDsk.im_bom ha hn)
    rw [N34_5FinDsk.mob_bom ha hn] at h1
    rw [bb_turn, h1]
    unfold gg
    rw [hchi]; ring

variable {l : Lens} {e : Inward} {s : ℝ} {z u : ℂ}

/-- **The match at the lens of the chain.** -/
theorem match_of (hK : 4 < K) (hv : l.valid) (hN : normalizedDisk (e.U s) s (e.f s)) (hi : e.identifies s z u l) (ha : a ∈ H)
    (hu : l.chartAt z (pt a) = pt u) (hθ : θ = (l.liftMap a).im + l.argument a + π / 2) (h : PlaneField) {i : ℤ}
    (hiθ : e.v s + i * fullTurn = θ)
    (hr : Rd K ((θ, a.arg), (e.future s i, e.diskField (ordinaryInversion (dual K)) s (moveField ⊤ u 0 h)))) :
    Match K e s z u a l (-l.unsigned (dual K) z h) := by
  have hK0 : 0 < K := by linarith
  have hk : 0 < dual K := div_pos (by norm_num) hK0
  have hD := N34_5FinDsk.disk_eq hv hN hi ha hu hθ hk h
  obtain ⟨h1, -, -, -⟩ := N34_5FinDsk.ident_coord hv hN hi ha hu hθ
  have hT : radialTarget K .bare a (-l.unsigned (dual K) z h) =
      Tp K ((θ, a.arg), e.diskField (ordinaryInversion (dual K)) s (moveField ⊤ u 0 h)) := by
    unfold radialTarget Tp
    rw [tc_eq ha, circ_eq, target_field (θ := θ) hK0 rfl ha, neg_neg, hD]
  have hc : ∀ t : ℝ≥0, _ := hr.all
  refine ⟨-e.v s, fun t => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h2, h3⟩ := hc t
    have h2 : e.w (s + t) + i * fullTurn = _ + θ := h2
    have h3 : (if (0 : ℕ) = 0 then e.v (s + t) + i * fullTurn else 0) = _ + (θ - 2 * π) := h3
    rw [ite_eq_left rfl] at h3
    rw [hT]
    constructor <;> linarith
  · have hn : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    have h4 : cis (-(-e.v s)) = cis θ := by
      rw [neg_neg, ← hiθ]; exact (N34_5FinDsk.cis_turn _ i).symm
    have h5 := N34_5FinDsk.im_bom ha hn
    rw [half_pt a hζ, N34_5FinPrj.chartAt_pt hv z h5, h4, ← h1 _ h5, N34_5FinDsk.mob_bom ha hn, mul_comm ζ, add_comm]

end IGBlueprint.Lib.N36_2Fin.Rad
