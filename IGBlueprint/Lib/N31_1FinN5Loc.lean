import IGBlueprint.Lib.N31_1FinDefs

/-!
# Node 31.1, piece N5: local tools for the exits

* `exists_loc_lift`: a set of full measure meets almost every fibre of a measurable map.
* `move_restrict`, `reduce_pin`: the field seen from a seed is read, up to the period, from the pinned field in a disc.
* `exit_plane`, `exits_of_match`: the first exit from a disc is read from the stopped trace.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N22_1Fin (Leaves Adm)

/-- **A set of full measure meets almost every fibre.** -/
theorem exists_loc_lift {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {L : X → Y} (hL : Measurable L)
    {Q : Set X} (hQ : ∀ᵐ x ∂μ, x ∈ Q) : ∀ᵐ y ∂μ.map L, ∃ x ∈ Q, L x = y := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have h1 : ∀ᵐ p ∂μ.map (fun x => (L x, x)), p.2 ∈ Q ∧ L p.2 = p.1 := by
    have h2 : ∀ᵐ p ∂μ.map (fun x => (L x, x)), p.2 ∈ Q := by
      have h3 : (μ.map fun x => (L x, x)).map Prod.snd = μ := by
        rw [Measure.map_map measurable_snd (f := fun x => (L x, x)) (hL.prodMk measurable_id)]
        exact Measure.map_id
      rw [← h3] at hQ
      exact ae_of_ae_map measurable_snd.aemeasurable hQ
    have h4 : ∀ᵐ p ∂μ.map (fun x => (L x, x)), L p.2 = p.1 :=
      (ae_map_iff (hL.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun (hL.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun _ => rfl)
    exact h2.and h4
  have h5 : μ.map (fun x => (L x, x)) = μ.map L ⊗ₘ condDistrib id L μ :=
    (compProd_map_condDistrib (X := L) (Y := id) (μ := μ) hL.aemeasurable aemeasurable_id).symm
  rw [h5] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with y hy
  obtain ⟨x, hx⟩ := hy.exists
  exact ⟨x, hx⟩

section Field

variable {U W O B : Window} {z : ℂ} {c r : ℝ}

/-- The field seen from `z`, in the window `O`, is read from the field in `B`. -/
theorem move_restrict (hW : ∀ w ∈ points W, w + z ∈ points U) (hO : ∀ w ∈ points O, w + z ∈ points B)
    (hOW : O ≤ W) (hB : B ≤ U) (h : Fld U) :
    restrictField O (moveField W z c h) = moveField O z c (restrictField B h) := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2.restrictField_eq hOW, InteractingSLE.GFF.restrictDist_apply, moveField_apply hW,
    moveField_apply hO, N25_2.restrictField_eq hB, InteractingSLE.GFF.restrictDist_apply]
  have e1 : bk z hW (InteractingSLE.GFF.testIncl O W φ) =
      InteractingSLE.GFF.testIncl B U (bk z hO φ) := by
    ext v
    rw [bk_apply]
    exact (congrFun (InteractingSLE.GFF.coe_testIncl hOW φ) (v - z)).trans
      (congrFun (InteractingSLE.GFF.coe_testIncl hB (bk z hO φ)) v).symm
  have e2 : mass (InteractingSLE.GFF.testIncl O W φ) = mass φ :=
    integral_congr_ae (ae_of_all _ fun v => congrFun (InteractingSLE.GFF.coe_testIncl hOW φ) v)
  rw [e1, e2]

/-- The reduction of the moved field does not see the pinning. -/
theorem reduce_pin (hB : (points B).Nonempty) (hr : 0 < r) (hO : ∀ w ∈ points O, w + z ∈ points B)
    (T : Fld B) : reduceField r (moveField O z c ((Gauge.turns r).pin T)) =
      reduceField r (moveField O z c T) := by
  obtain ⟨j, hj⟩ := N25_1Fin.pin_congr hB hr T
  rw [hj]
  have h1 : moveField O z c (shift T (j * r)) = shift (moveField O z c T) (j * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply hO, moveField_apply hO, N25_2Pin.shift_apply, mass_bk]
    ring
  rw [h1, reduce_shift_int]

end Field

section Path

variable {z o : ℂ} {R : ℝ} {e : PlaneRay}

theorem points_ball (o : ℂ) (R : ℝ) : points (ballWin o R) = ball o R := N25_2.points_ballWin o R

theorem mem_ball_sub {w : ℂ} : w ∈ ball (o - z) R ↔ w + z ∈ ball o R := by
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
  rw [show w - (o - z) = w + z - o by ring]

/-- The exit from a disc, in positions. -/
theorem exit_dist (hc : Continuous e.η) (hl : Leaves (ballWin (o - z) R) e) :
    dist (e.η (e.exitTime (ballWin (o - z) R)) + z) o = R ∧
      ∀ s < e.exitTime (ballWin (o - z) R), e.η s + z ∈ ball o R := by
  set T := e.exitTime (ballWin (o - z) R) with hT
  have h1 : ∀ s < T, e.η s + z ∈ ball o R := fun s hs => by
    have := hl.2 s hs
    rw [points_ball] at this
    exact mem_ball_sub.1 this
  have h2 : ¬ e.η T + z ∈ ball o R := fun h => hl.1 (by rw [points_ball]; exact mem_ball_sub.2 h)
  refine ⟨le_antisymm ?_ (not_lt.1 h2), h1⟩
  have h3 : T ∈ closure (Iio T) := by rw [closure_Iio]; exact self_mem_Iic
  exact closure_minimal (t := {s | dist (e.η s + z) o ≤ R}) (fun s hs => (mem_ball.1 (h1 s hs)).le)
    (isClosed_le ((hc.add continuous_const).dist continuous_const) continuous_const) h3

/-- The exit of a plane ray. -/
theorem exit_plane (hn : Nice e) (h0 : z ∈ ball o R) :
    ExitOf (pos e z) o R (e.η (e.exitTime (ballWin (o - z) R)) + z) := by
  have h1 : (0 : ℂ) ∈ points (ballWin (o - z) R) := by
    rw [points_ball]; exact mem_ball_sub.2 (by rwa [zero_add])
  have h2 : IsCompact (closure (points (ballWin (o - z) R))) := by
    rw [points_ball]; exact isBounded_ball.isCompact_closure
  obtain ⟨h3, h4⟩ := exit_dist hn.cont (hn.full.lv _ h1 h2)
  exact ⟨_, rfl, h3, h4⟩

/-- A proper ray with the stopped trace of `e` has the same exit. -/
theorem exits_of_match {p : Seed} {U : Window} {g : Ray} (hg : Rg p (around U z) g) (hn : Nice e)
    (h0 : z ∈ ball o R) (hV : insideCompactly (ballWin (o - z) R) (around U z))
    (he : (Ray.stop (around U z) (ballWin (o - z) R) g).exitPath (ballWin (o - z) R) =
      e.exitPath (ballWin (o - z) R)) :
    exitsAt U z g o R (e.η (e.exitTime (ballWin (o - z) R)) + z) := by
  set V := ballWin (o - z) R with hVd
  have h1 : (0 : ℂ) ∈ points V := by
    rw [points_ball]; exact mem_ball_sub.2 (by rwa [zero_add])
  obtain ⟨n, hn'⟩ := N25_1Fin.exists_level hg.ex hV
  have hsub := subset_closure.trans hn'
  rw [hg.stop_eq h1 hV hsub] at he
  have ha := (hg.adm n).restrict h1 hsub
  have hT := (hg.adm n).exitTime_restrict h1 hsub
  have hle := (hg.adm n).le_exit h1 hsub
  have hga := ha.2.1.1
  have hge : e.geometricTo (e.exitTime V) := (hn.full.can.2 _).1
  have hT1 := (N26_1Fin.match_time hga hge he le_rfl).1
  have hT2 := (N26_1Fin.match_time hge hga he.symm le_rfl).1
  have hTe : (g n).exitTime V = e.exitTime V := hT.symm.trans (le_antisymm hT1 hT2)
  have hη : ∀ s ≤ e.exitTime V, (g n).η s = e.η s := fun s hs => by
    have h2 := (N26_1Fin.match_time hge hga he.symm hs).2
    rw [h2]
    show _ = (g n).η (min ((g n).exitTime V) s)
    rw [hTe, min_eq_right hs]
  have hw := walks_of_rg hg
  have hat : ∀ s ≤ e.exitTime V, Ray.atPoint U z g s = e.η s + z := fun s hs => by
    rw [← hη s hs]
    show N25_6Fin.posAt (around U z) g s + z = _
    rw [(hw.read (n := n) ((hs.trans hTe.ge).trans hle)).2]
  obtain ⟨h3, h4⟩ := exit_dist hn.cont (hn.full.lv V h1 hV.1)
  exact ⟨e.exitTime V, ⟨n, hTe.ge.trans hle⟩, hat _ le_rfl, h3, fun s hs => by
    rw [hat s hs.le]; exact h4 s hs⟩

end Path

end IGBlueprint.Lib.N31_1Fin
