import IGBlueprint.Lib.N30_4FinOwPDefs

/-!
# Node 30.4, `OwnGraph`: from the continuation modulo the period to `StartsMod`

`rr_full`: a ray of the plane which is geometric up to every time is regular at every time. `mod_of`: the continuation `Cont` of
the ray of one stage, with the field moved to the seed, gives all clauses of `StartsMod`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N30_4FinOwP
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_4Fin N30_4FinSMe N30_4FinOwG

variable {p : Seed} {U : Window} {z : ℂ} {γ : Ray} {k : ℕ} {T : ℝ}

theorem rr_full {e : PlaneRay} (he : e ∈ Good) (hg : ∀ T, e.geometricTo T) (s : ℝ) : Rr e s := by
  obtain ⟨hlim, -, -, hall⟩ := hg s
  obtain ⟨hX, htip, -, -⟩ := hall s le_rfl
  refine ⟨⟨⟨he.1, he.2.1⟩, he.2.2⟩, hlim, hX, htip, Continuous.continuousOn (continuous_iff_continuousAt.2 fun t => ?_),
    fun r _ => (((hg (s + r)).2.2.2 s (by linarith [r.coe_nonneg])).2.2.2 r le_rfl).1⟩
  have h1 := ((hg (s + (t + 1 : ℝ≥0))).2.2.2 s (by linarith [(t + 1 : ℝ≥0).coe_nonneg])).2.2.1
  refine h1.continuousAt (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun r hr => ?_)
  have : (r : ℝ) ≤ ((t + 1 : ℝ≥0) : ℝ) := by exact_mod_cast (mem_Iio.1 hr).le
  show s + (r : ℝ) ≤ s + _
  linarith

/-- The ray of a stage is stopped at the end of the stage. -/
theorem stage_self (hγ : Rg p (around U z) γ) (k : ℕ) :
    (γ k).absolute (Ray.endTime (around U z) γ k) = γ k := (hγ.adm k).1.2.2

theorem stage_mem (hγ : Rg p (around U z) γ) (hT : T < Ray.endTime (around U z) γ k) :
    (γ k).η T ∈ points (exhauster (around U z) k) := (hγ.adm k).leaves.2 T hT

theorem stage_mem' (hγ : Rg p (around U z) γ) (hT : T < Ray.endTime (around U z) γ k) :
    (γ k).η T ∈ points (around U z) := (hγ.ex.1 k).1.2.2.2 (subset_closure (stage_mem hγ hT))

/-- **The continuation of the ray of one stage gives `StartsMod`.** -/
theorem mod_of (hp : p.good) (θ : ℝ) (hγ : Rg p (around U z) γ) (h : Fld U) (hT : T < Ray.endTime (around U z) γ k)
    (hc : Cont p (γ k) (moveField (around U z) z (θ * p.σ) h) T) : StartsMod p U z θ γ h T := by
  set V := around U z
  set E := Ray.endTime V γ k with hE
  set e := γ k with he
  have hl : Ray.live V γ T := ⟨k, hT.le⟩
  set b := Ray.atClock V γ T with hb
  have hr : Rr e T := by
    have := rr_level (s := T) hγ hT.le (le_refl E)
    rwa [show (γ k).absolute E = γ k from stage_self hγ k] at this
  have hpk : ∀ {t' : ℝ}, Ray.live V γ t' → t' ≤ E → SamePast e (Ray.atClock V γ t') t' := fun hl' h' =>
    clock_past hγ le_rfl hl' h'
  have hpb : SamePast e b T := hpk hl hT.le
  have hη : e.η T = b.η T := hpb.η (mem_Iic.2 le_rfl)
  have hgeo : e.geometricTo E := (hγ.adm k).geometricTo_le le_rfl
  have hV : ∀ w ∈ points V, w + z ∈ points U := fun w hw => mem_around.1 hw
  have hmaps := ev_maps (B := V) (z := 0) hr p (by rw [add_zero]; exact stage_mem' hγ hT)
  have hch : ∀ R, b.tipChart p T R = e.tipChart p T R := fun R => (tipChart_congr hpb p R).symm
  intro ε hε
  have hcont : Continuous (γ k).η := (hγ.adm k).continuous_η
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont T ε hε
  filter_upwards [hc, hmaps, ev_eight, ev_valid (e := e) hp hr.X_mem, ev_near hr p hε,
    ev_time hr hgeo hT p (lt_min hδ (sub_pos.2 hT))] with j h1 hm hj8 hv hnear htime
  set τ := (e.tipChart p T (rad j)).time (e.inward T) with hτ
  have hτ0 : 0 < (τ : ℝ) := by exact_mod_cast (exit_tip hr p (rad_pos j) hj8).1
  have hτδ := htime.trans_le (min_le_left _ _)
  have hτT := htime.trans_le (min_le_right _ _)
  have hτE : T + (τ : ℝ) ≤ E := by linarith
  have hl' : Ray.live V γ (T + τ) := ⟨k, hτE⟩
  have hpt := hpk hl' hτE
  have hcut := cut_congr hr (rr_clock hγ (by linarith : T ≤ T + (τ : ℝ)) hl') p (rad_pos j) hj8 hpt
  rw [← tipChart_congr (hpt.mono (by linarith)) p (rad j)] at hcut
  have hfield : b.capField p T (rad j) z θ h = e.capField p T (rad j) 0 0 (moveField V z (θ * p.σ) h) :=
    ((capField_congr hpb p (rad j) z θ h).2.symm).trans (capField_move hr.tip.1 (rad_pos j) hj8 hm hV h)
  have hU : e.U T = b.U T := hpb.U (mem_Iic.2 le_rfl)
  have hX : e.X T = b.X T := hpb.X (mem_Iic.2 le_rfl)
  have hV' : e.V T = b.V T := by unfold PlaneRay.V; rw [hU, hX]
  have hz : tz e T = tz b T := by unfold tz; rw [hU, hV']
  have hx : tx e p T (rad j) = tx b p T (rad j) := by unfold tx; rw [hch]
  have hop : Op p.q p.r (-b.U T) (-b.V T) p.ρ (tz b T) (rad j) (tx b p T (rad j))
      (e.capField p T (rad j) 0 0 (moveField V z (θ * p.σ) h)) ((Ray.atClock V γ (T + τ)).inward T) := by
    rw [← hU, ← hV', ← hz, ← hx]
    exact fun a ha hra => hcut.2.trans (h1 a ha hra)
  have hch' := hch (rad j)
  have hmap : e.capMap p T (rad j) = b.capMap p T (rad j) := (capField_congr hpb p (rad j) z θ h).1
  have ho : (b.tipChart p T (rad j)).valid ∧ (b.tipChart p T (rad j)).unforced := by rw [hch']; exact hv
  refine ⟨ho.1, ho.2, calibration_op hp (tipChart_eq b p T (rad j)) ho.1 ho.2, fun w hw => ?_,
    T + τ, by linarith, hl', fun v hv' => ?_, ?_, fun a ha hra => hop a (ha.trans (congrArg _ hfield)) hra⟩
  · obtain ⟨h5, h6⟩ := hnear w hw
    have h7 := hV _ (hm w (mem_hCap.2 hw))
    rw [add_zero] at h7
    rw [hmap] at h5 h6 h7
    rw [hη] at h6
    rw [hpb.trace le_rfl] at h5
    exact ⟨h7, h5, h6⟩
  · have hvk : v ≤ E := by linarith [hv'.2]
    have h5 : (γ k).η v = (Ray.atClock V γ v).η v := (hpk ⟨k, hvk⟩ hvk).η (mem_Iic.2 le_rfl)
    show ‖(Ray.atClock V γ v).η v - b.η T‖ < ε
    rw [← h5, ← hη, ← dist_eq_norm]
    refine hball v ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hv'.1])]
    linarith [hv'.2]
  · show (b.tipChart p T (rad j)).time ((Ray.atClock V γ (T + τ)).inward T) = (T + (τ : ℝ) - T).toNNReal
    rw [hch', hcut.1, add_sub_cancel_left, Real.toNNReal_coe]

end IGBlueprint.Lib.N30_4FinOwP
