import IGBlueprint.Lib.N69_4FinSeeLoc
import IGBlueprint.Lib.N69_4FinSeeCmp
import IGBlueprint.Lib.N69_1FinLiv
import IGBlueprint.Lib.N63_1FinLvt

/-!
# Node 69.4, `SeedStep`: the condition `Ts` holds almost surely for the field of a gap

`ts_ae`: the line of the angle `θ` in a gap of the two walls is the graph of the field of the gap, which has after a shift the same law as the field of a
pocket of the extreme line in the copy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N69_1Fin
open IGBlueprint.Lib.N42_4Fin (gst)
open IGBlueprint.Lib.N65_1Fin (sideWord side_legal)
open IGBlueprint.Lib.N48_4Fin (sgn)

variable {K θ : ℝ} {G Gc : HField → Curve} {E : Set HField}

theorem sgn_inj (K : ℝ) : Function.Injective (sgn K) := by
  intro f g h
  have h1 : shift f (π * chi (dual K)) = shift g (π * chi (dual K)) := by
    have := congrArg (centeredOut (dual K)) h
    unfold N48_4Fin.sgn at this
    rwa [N63_1Fin.out_in, N63_1Fin.out_in] at this
  have h2 := congrArg (fun f : HField => shift f (-(π * chi (dual K)))) h1
  simp only [sh_sh, add_neg_cancel, sh0] at h2
  exact h2

theorem ts_ae (hK : 4 < K) (hθ : θ ∈ strictAngles) (hG : Eqv (dual K) (sideWord .right (wt (dual K) - dl (dual K) (θ - π)) (dl (dual K) (θ - π) - 2)) G E)
    (hc : ∀ᵐ g ∂(gapHeights (dual K)).law, ∀ T : OwnTest, ((gst (dual K) g).run (dual K) [(θ, T)]).past.finish = pole →
      ((gst (dual K) g).run (dual K) [(θ, T)]).past = Gc g) :
    ∀ᵐ g ∂(gapHeights (dual K)).law, sgn K g ∈ Ts K (θ * chi (dual K)) Gc G E := by
  have hk := N42_3Fin.hK_dual hK
  set k := dual K with hkd
  have hl := lam_pos hk.1
  have hb := N40_4Fin.heights_valid k
  have hL := turn_legal hk hθ
  have hr := N5_2.ready_of_legal hL
  have hα1 : -(π / 2) < θ - π := by linarith [hθ.1]
  have hα2 : θ - π < π / 2 := by linarith [hθ.2]
  set v := sideWord .right (wt k - dl k (θ - π)) (dl k (θ - π) - 2) with hv
  have w1 := wt_dl hk hα1
  have w2 : -2 < dl k (θ - π) - 2 := by linarith [dl_pos hk hα2]
  have hvo : v.ordered := (side_legal (s := .right) w1 w2).1
  have hval : ∀ y ∉ ({0} : Set ℝ), (gapHeights k).value y + θ * chi k = v.heights k y := fun y hy => by
    have h0 : y ≠ 0 := hy
    have e2 : π * chi k = (2 - k / 2) * lam k := N16_1Fin.pi_chi hk.1
    have e4 : lp k = lam k * k / 4 := N7_4Fin.lp_eq hk.1
    rw [hv, side_heights h0 w1 w2]
    show (if y < 0 then lp k else -lp k) - π * chi k + θ * chi k = _
    split_ifs
    · unfold dl; field_simp; linarith
    · unfold wt dl; field_simp; linarith
  have h1 := first_line hk hb θ hr hvo (finite_singleton 0) hval
  have hlaw : (gapHeights k).law.map (fun h => shift h (θ * chi k)) = v.field k := by
    have hp : paired k ((gapHeights k).word k 0 θ) = paired k v := by
      refine N33_1FinBd.paired_eq_of_heights hk.1 (N5_2.word_ordered _ _ _ _) hvo (finite_singleton 0) fun y hy => ?_
      rw [← hval y hy, N5_2Fin.heights_value hk.1 hb 0 _ hy (by rw [add_zero]; simpa [gapHeights] using hy), add_zero]
    rw [N43_1Fin.boundary_law hk.1 hb, ← N37_3.paired_snd hk.1 (N5_2.word_ordered _ _ _ _), hp, N37_3.paired_snd hk.1 hvo]
  have h2 := hG.ae
  rw [← hlaw] at h2
  filter_upwards [h1, ae_of_ae_map (f := fun h : HField => shift h (θ * chi k)) (N42_1Fin.measurable_shift _).aemeasurable h2, hc, live_ae hk hθ,
    N42_4Fin.state_ok hk (ps := fun _ => (θ, fun _ _ => ⊤)) fun _ => ⟨N40_1Fin.valid_const ⊤, hθ⟩] with g a1 a2 a3 ⟨a4, a5⟩ a6
  have g1 : N42_1Fin.StrandOK k ((gst k g).turn k θ) ((gst k g).strand k θ) := ((a6 0 rfl).2 a4).ok
  obtain ⟨b1, b2, b3, b4, -⟩ := N42_1Fin.Reg.path_facts g1.reg g1.pos a5
  have g2 : ((gst k g).run k [(θ, fun _ _ => ⊤)]).past = ((gst k g).strand k θ).path := by
    show ((gst k g).step k (hold θ)).past = _
    rw [N40_4Fin.hold_past a4 a5]
    show (Curve.const (realPt 0)).join (((gst k g).strand k θ).path.map (translate ((0 : ℝ) : ℂ))) = _
    rw [N42_1Fin.translate_zero, N1_1.map_id]
    have := N7_4Fin.const_join_all ((gst k g).strand k θ).path
    rwa [b1, ← N7_3Fin.realPt_zero] at this
  have g3 := a3 (fun _ _ => ⊤) (by rw [g2]; exact b2)
  rw [g2] at g3
  have g4 : (gst k g).strand k θ = fst k (gapHeights k) θ g := ini_strand' (k := k) (b := gapHeights k) (h := g) θ
  intro f hf
  rw [sgn_inj K hf]
  exact ⟨a2.1, by rw [← g3, g4, a1.1, a2.2]⟩

end IGBlueprint.Lib.N69_4Fin
