import IGBlueprint.Lib.N30_4FinSMeH
import IGBlueprint.Lib.N30_4FinIniTurn
import IGBlueprint.Lib.N30_4FinCurDefs

/-!
# Node 30.4: the good times form a measurable set (`StartsMeas`)

For a regular ray stopped after the time `t`, the statement `Starts` at `t` says that for all large `j`
the first piece in the cap of radius `2^{-j}` solves the equation of the cap graph (`starts_iff_eqn`):
all other clauses hold for large `j`.  For one `j` the equation is the trace of a Borel set
(`exists_equation`), and `startsMeas` follows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinSMe

open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4Fin

variable {p : Seed} {U B : Window} {z : ℂ} {γ : Ray}

/-- The small caps at the tip are mapped into every window which contains the tip. -/
theorem ev_maps {e : PlaneRay} {t : ℝ} (hr : Rr e t) (p : Seed) (hB : e.η t + z ∈ points B) :
    ∀ᶠ j in atTop, Maps p B z (rad j) e t := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 B.isOpen _ hB
  filter_upwards [ev_near hr p hε] with j hj u hu
  refine hb ?_
  rw [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub]
  exact (hj u (mem_hCap.1 hu)).2

/-- **The good times** are those where the first pieces solve the equation of the cap graph. -/
theorem starts_iff_eqn (hp : p.good) (hBU : B ≤ U) (θ : ℝ) (hγ : Rg p (around U z) γ) (h : Fld U) {k : ℕ}
    {t T : ℝ} (htT : t < T) (hT : T ≤ Ray.endTime (around U z) γ k)
    (hB : (Ray.atClock (around U z) γ t).η t + z ∈ points B) :
    Starts p U z θ γ h t ↔
      ∀ᶠ j in atTop, Eqn p z θ (rad j) ((γ k).absolute T) (restrictField B h) t := by
  set V := around U z
  have hk : t ≤ Ray.endTime V γ k := htT.le.trans hT
  have hl : Ray.live V γ t := ⟨k, hk⟩
  set e := (γ k).absolute T with he
  set b := Ray.atClock V γ t with hb
  have hr : Rr e t := rr_level hγ htT.le hT
  have hpk : ∀ {t' : ℝ}, Ray.live V γ t' → SamePast e (Ray.atClock V γ t') (min t' T) := fun {t'} hl' =>
    samePast_trans ((SamePast.absolute (γ k) T).symm.mono (min_le_right _ _))
      (clock_past hγ (min_le_left _ _) hl' ((min_le_right _ _).trans hT))
  have hpb : SamePast e b t := by have := hpk hl; rwa [min_eq_left htT.le] at this
  have hη : e.η t = b.η t := hpb.η (mem_Iic.2 le_rfl)
  have hgeo : e.geometricTo T := (SamePast.absolute (γ k) T).geometricTo ((hγ.adm k).geometricTo_le hT)
  have hmaps := ev_maps (B := B) (z := z) hr p (by rw [hη]; exact hB)
  have hch : ∀ R, b.tipChart p t R = e.tipChart p t R := fun R => (tipChart_congr hpb p R).symm
  have hfield : ∀ j, 8 * rad j < 1 → Maps p B z (rad j) e t →
      b.capField p t (rad j) z θ h = e.capField p t (rad j) z θ (restrictField B h) := fun j hj hm =>
    ((capField_congr hpb p (rad j) z θ h).2.symm).trans (capField_restrict hr.tip.1 p (rad_pos j) hj hBU z θ hm h)
  constructor
  · intro hs
    filter_upwards [hs 1 one_pos, hmaps, ev_eight, ev_time hr hgeo htT p (sub_pos.2 htT)] with j h1 hm hj8 htime
    obtain ⟨-, -, -, -, t', ht', hl', -, h2, h3⟩ := h1
    have hpt := hpk hl'
    have hr' : Rr (Ray.atClock V γ t') t := rr_clock hγ ht'.le hl'
    have hch' := tipChart_congr (hpt.mono (le_min ht'.le htT.le)) p (rad j)
    have h2' : ((Ray.atClock V γ t').tipChart p t (rad j)).time ((Ray.atClock V γ t').inward t) = (t' - t).toNNReal := by
      rw [← hch', ← hch]; exact h2
    have h3' : ((Ray.atClock V γ t').tipChart p t (rad j)).cut ((Ray.atClock V γ t').inward t) =
        capGraph p.q ((b.tipChart p t (rad j)).word, rad j, ⟨hCap (2 * rad j), b.capField p t (rad j) z θ h⟩) := by
      rw [← hch', ← hch]; exact h3
    have h4 := cut_of_time hr hr' p (rad_pos j) hj8 ht' hpt (by linarith) h2'
    unfold Eqn
    rw [← h4, h3', hch, hfield j hj8 hm]
  · intro hs ε hε
    have hcont : Continuous (γ k).η := (hγ.adm k).continuous_η
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont t ε hε
    filter_upwards [hs, hmaps, ev_eight, ev_valid (e := e) hp hr.X_mem, ev_near hr p hε,
      ev_time hr hgeo htT p (lt_min hδ (sub_pos.2 htT))] with j h1 hm hj8 hv hnear htime
    set τ := (e.tipChart p t (rad j)).time (e.inward t) with hτ
    have hτ0 : 0 < (τ : ℝ) := by exact_mod_cast (exit_tip hr p (rad_pos j) hj8).1
    have hτδ := htime.trans_le (min_le_left _ _)
    have hτT := htime.trans_le (min_le_right _ _)
    have hl' : Ray.live V γ (t + τ) := ⟨k, by linarith⟩
    have hpt := hpk hl'
    rw [min_eq_left (by linarith)] at hpt
    have hcut := cut_congr hr (rr_clock hγ (by linarith : t ≤ t + (τ : ℝ)) hl') p (rad_pos j) hj8 hpt
    rw [← tipChart_congr (hpt.mono (by linarith)) p (rad j)] at hcut
    have hgo : Go p U z γ t ε (rad j) (fun t' => (Ray.atClock V γ t').inward t) (b.tipChart p t (rad j))
        (b.capMap p t (rad j)) (b.capField p t (rad j) z θ h) := by
      rw [hfield j hj8 hm, hch, ← (capField_congr hpb p (rad j) z θ h).1]
      refine ⟨hv.1, hv.2, calibration_op hp (tipChart_eq e p t (rad j)) hv.1 hv.2, fun w hw => ?_,
        t + τ, by linarith, hl', fun v hv' => ?_, ?_, ?_⟩
      · obtain ⟨h5, h6⟩ := hnear w hw
        refine ⟨hBU (hm w (mem_hCap.2 hw)), ?_, ?_⟩
        · show _ ∉ b.trace t
          rw [← hpb.trace le_rfl]; exact h5
        · show ‖_ - b.η t‖ < ε
          rw [← hη]; exact h6
      · have hvk : v ≤ Ray.endTime V γ k := by linarith [hv'.2]
        have h5 : (γ k).η v = (Ray.atClock V γ v).η v := (clock_past hγ le_rfl ⟨k, hvk⟩ hvk).η (mem_Iic.2 le_rfl)
        have h6 : (γ k).η t = b.η t := (clock_past hγ le_rfl hl hk).η (mem_Iic.2 le_rfl)
        show ‖(Ray.atClock V γ v).η v - b.η t‖ < ε
        rw [← h5, ← h6, ← dist_eq_norm]
        refine hball v ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hv'.1])]
        linarith [hv'.2]
      · show (e.tipChart p t (rad j)).time ((Ray.atClock V γ (t + τ)).inward t) = (t + (τ : ℝ) - t).toNNReal
        rw [hcut.1, add_sub_cancel_left, Real.toNNReal_coe]
      · show (e.tipChart p t (rad j)).cut ((Ray.atClock V γ (t + τ)).inward t) = _
        rw [hcut.2]
        exact h1
    exact hgo

end IGBlueprint.Lib.N30_4FinSMe

namespace IGBlueprint.Lib.N30_4Fin

open IGBlueprint N30_4FinSMe

/-- **The good times form a measurable set** of the ray, the field near the tip, and the time. -/
theorem startsMeas (p : Seed) : StartsMeas p := by
  intro hG hp U B z θ hBU
  have hS : ∀ j : ℕ, ∃ S : Set (PlaneRay × Fld B × ℝ), MeasurableSet S ∧ (8 * rad j < 1 →
      ∀ (e : PlaneRay) (h : Fld B) (s : ℝ), Rr e s → Maps p B z (rad j) e s →
        ((e, h, s) ∈ S ↔ Eqn p z θ (rad j) e h s)) := fun j => by
    by_cases hj : 8 * rad j < 1
    · obtain ⟨S, h1, h2⟩ := exists_equation p hG.1 B z θ (rad_pos j) hj
      exact ⟨S, h1, fun _ => h2⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hj⟩
  choose S hSm hSe using hS
  refine ⟨{x | ∀ᶠ j in atTop, x ∈ S j}, ?_, fun γ h hγ k t T htT hT hB => ?_⟩
  · simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hSm j
  · rw [starts_iff_eqn hp hBU θ hγ h htT hT hB]
    have hr : Rr ((γ k).absolute T) t := rr_level hγ htT.le hT
    have hl : Ray.live (around U z) γ t := ⟨k, htT.le.trans hT⟩
    have hη : ((γ k).absolute T).η t = (Ray.atClock (around U z) γ t).η t :=
      ((N22_1Fin.SamePast.absolute (γ k) T).η (mem_Iic.2 htT.le)).symm.trans
        ((clock_past hγ le_rfl hl (htT.le.trans hT)).η (mem_Iic.2 le_rfl))
    have hm := ev_maps (B := B) (z := z) hr p (by rw [hη]; exact hB)
    exact eventually_congr (by filter_upwards [hm, ev_eight] with j h1 h2 using hSe j h2 _ _ _ hr h1)

end IGBlueprint.Lib.N30_4Fin
