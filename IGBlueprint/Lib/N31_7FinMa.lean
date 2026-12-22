import IGBlueprint.Lib.N31_7FinDefs
import IGBlueprint.Lib.N31_1FinN5
import IGBlueprint.Lib.N21_2FinModA
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 31.7, step 5: the completion of the local field to a plane field

`exists_completion`: the conditional law of the plane field given its part in a window; every almost sure property of the plane
field passes to the sample, for almost every value of the part. `law_part`: the part of a proper field has a density with respect
to the part of the plane field (25.2). `seen_eq`: a stopped trace which agrees with that of a plane ray sees the points of the plane
path before its exit. `matchStep`: both rays are read by the same map from the same local field (31.1, piece N5).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N31_1Fin (mem_ball_sub exit_dist ae_plane_read ae_proper_read ball_maps)

section Law

variable {r : ℝ} {V : Window}

/-- **The completion.** One conditional law of the plane field given its part in `V` serves all almost sure properties. -/
theorem exists_completion (hr : 0 < r) (hV : (points V).Nonempty) :
    ∃ K, Given (wpField r) (fun f => f.part V) id K ∧ ∀ p : WPField r → Prop, (∀ᵐ f ∂wpField r, p f) →
      ∀ᵐ y ∂(wpField r).map (fun f => f.part V), ∀ᵐ f ∂K y, f.part V = y ∧ p f := by
  have hF : Fact (points V).Nonempty := ⟨hV⟩
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have i2 : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  have hP : IsProbabilityMeasure (wpField r) := (N22_1Fin.isWPField_wpField hr).1
  have hL : Measurable fun f : WPField r => f.part V := N22_1Fin.measurable_part hr V
  have hR : Measurable fun f : WPField r => f.rep := N21_2.measurable_rep hr
  have hq : Measurable (reduceField r : PlaneField → WPField r) := N21_2.measurable_reduce r
  have hrepV : Measurable fun y : ModField V r => y.rep := N21_2Fin.measurable_rep hr
  set κ := condDistrib (fun f : WPField r => f.rep) (fun f => f.part V) (wpField r) with hκ
  have hdis : (wpField r).map (fun f => (f.part V, f.rep)) = (wpField r).map (fun f => f.part V) ⊗ₘ κ :=
    (compProd_map_condDistrib hL.aemeasurable hR.aemeasurable).symm
  refine ⟨fun y => (κ y).map (reduceField r), ⟨hL.aemeasurable, aemeasurable_id, ?_, ?_, ?_⟩, ?_⟩
  · exact ((Measure.measurable_map _ hq).comp κ.measurable).aemeasurable
  · exact ae_of_all _ fun y => (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  · intro A B hA hB
    have h1 : wpField r {f | f.part V ∈ A ∧ id f ∈ B} =
        (wpField r).map (fun f => (f.part V, f.rep)) (A ×ˢ (reduceField r ⁻¹' B)) := by
      rw [Measure.map_apply (hL.prodMk hR) (hA.prod (hq hB))]
      congr 1
      ext f
      show _ ∧ f ∈ B ↔ _ ∧ reduceField r f.rep ∈ B
      rw [N21_2.reduce_rep hr]
    rw [h1, hdis, Measure.compProd_apply_prod hA (hq hB), setLIntegral_map hA (κ.measurable_coe (hq hB)) hL]
    refine lintegral_congr fun f => ?_
    exact (Measure.map_apply hq hB).symm
  · intro p hp
    set S := (toMeasurable (wpField r) {f | ¬ p f})ᶜ with hS
    have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
    have hSp : ∀ f ∈ S, p f := fun f hf => by
      by_contra hn
      exact hf (subset_toMeasurable _ _ hn)
    have hSa : ∀ᵐ f ∂wpField r, f ∈ S := by
      rw [ae_iff]
      have : {f | ¬ f ∈ S} = toMeasurable (wpField r) {f | ¬ p f} := by ext f; simp [hS]
      rw [this, measure_toMeasurable]
      exact ae_iff.1 hp
    have hD : MeasurableSet {q : ModField V r × PlaneField | ((reduceField r q.2).part V).rep = q.1.rep ∧
        reduceField r q.2 ∈ S} :=
      (measurableSet_eq_fun (hrepV.comp (hL.comp (hq.comp measurable_snd))) (hrepV.comp measurable_fst)).inter
        ((hq.comp measurable_snd) hSm)
    have h1 : ∀ᵐ q ∂(wpField r).map (fun f => (f.part V, f.rep)), ((reduceField r q.2).part V).rep = q.1.rep ∧
        reduceField r q.2 ∈ S := by
      rw [ae_map_iff (hL.prodMk hR).aemeasurable hD]
      filter_upwards [hSa] with f hf
      rw [N21_2.reduce_rep hr]
      exact ⟨rfl, hf⟩
    rw [hdis] at h1
    filter_upwards [Measure.ae_ae_of_ae_compProd h1] with y hy
    have hy' : ∀ᵐ f ∂(κ y).map (reduceField r), (f.part V).rep = y.rep ∧ f ∈ S := by
      exact (ae_map_iff hq.aemeasurable (((hrepV.comp hL) (measurableSet_singleton y.rep)).inter hSm)).2 hy
    filter_upwards [hy'] with f hf
    refine ⟨?_, hSp f hf.2⟩
    rw [← N21_2Fin.reduce_rep hr (f.part V), hf.1, N21_2Fin.reduce_rep hr]

/-- The part of a proper field in `V` has a density with respect to the part of the plane field. -/
theorem law_part (hr : 0 < r) (hV : (points V).Nonempty) {U : Window} {m : ℂ → ℝ} (h1 : Greenian U)
    (h2 : Harmonic (points U) m) (hVU : insideCompactly V U) :
    (gffLaw U m).map (fun g => reduceField r (restrictField V g)) ≪ (wpField r).map fun f => f.part V := by
  let G : Gauge := .turns r
  have hGp : G.plane := hr
  have hpin : Measurable (G.pin : Fld V → Fld V) := N25_2Pin.measurable_pin hV hGp
  have hLu : Measurable (G.localize V : Fld U → Fld V) :=
    hpin.comp (N2_3R.measurable_restrictField (subset_closure.trans hVU.2))
  have hLp : Measurable (G.localize V : PlaneField → Fld V) := hpin.comp (N2_3R.measurable_restrictField le_top)
  have hq : Measurable (reduceField r : Fld V → ModField V r) := N21_2Fin.measurable_reduce r
  have hred : ∀ T : Fld V, reduceField r (G.pin T) = reduceField r T := fun T =>
    (N25_2Pin.reduce_eq_iff.2 (N25_1Fin.pin_congr hV hr T)).symm
  have h3 := (N25_2.clause_one hGp h1 h2 hVU).1.map hq
  have h4 : (G.properLaw U m V).map (reduceField r) = (gffLaw U m).map fun g => reduceField r (restrictField V g) := by
    unfold Gauge.properLaw
    rw [Measure.map_map hq hLu]
    exact congrArg (fun f => (gffLaw U m).map f) (funext fun g => hred _)
  have h5 : (G.planeLaw V).map (reduceField r) = (wpField r).map fun f => f.part V := by
    have hLrep : Measurable fun f : WPField r => G.localize V f.rep := hLp.comp (N21_2.measurable_rep hr)
    show ((wpField r).map fun f => G.localize V f.rep).map (reduceField r) = _
    rw [Measure.map_map hq hLrep]
    exact congrArg (fun f => (wpField r).map f) (funext fun g => hred _)
  rwa [h4, h5] at h3

end Law

/-- The points seen before the exit, for a stopped trace which agrees with that of the plane ray. -/
theorem seen_eq {U : Window} {z o : ℂ} {R : ℝ} {e : PlaneRay} {g : Ray} (hn : Nice e) (h0 : z ∈ ball o R)
    (he : (Ray.stop (around U z) (ballWin (o - z) R) g).exitPath (ballWin (o - z) R) = e.exitPath (ballWin (o - z) R)) :
    seen U o R z g = pst (pos e z) z o R := by
  unfold seen pst
  rw [he]
  set V := ballWin (o - z) R with hV
  have h1 : (0 : ℂ) ∈ points V := by
    rw [points_ball]; exact mem_ball_sub.2 (by rwa [zero_add])
  have h2 : IsCompact (closure (points V)) := by
    rw [points_ball]; exact isBounded_ball.isCompact_closure
  obtain ⟨h3, h4⟩ := exit_dist hn.cont (hn.full.lv V h1 h2)
  have h5 : {t | ∀ s < t, pos e z s ∈ ball o R} = Iic (e.exitTime V) := by
    ext t
    refine ⟨fun ht => ?_, fun ht s hs => h4 s (hs.trans_le ht)⟩
    by_contra hc
    exact absurd h3 (mem_ball.1 (ht _ (not_le.1 hc))).ne
  rw [h5, show (e.exitPath V).finiteTrace = e.trace (e.exitTime V) from
    N26_1Fin.finiteTrace_prefix (hn.full.can.2 _).1]
  unfold PlaneRay.trace
  rw [image_insert_eq, zero_add, image_image]
  rfl

/-- The step in the radii `2 s`, `4 s`, `5 s` of the reading lemmas. -/
theorem match_core {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F)
    {r : ℝ} (hrk : (sd k).r = r) (U : Window) (o : ℂ) (s : ℝ) (hs : 0 < s) (hos : insideCompactly (ballWin o (6 * s)) U) :
    ∃ K, Given (wpField r) (fun f => f.part (ballWin o (5 * s))) id K ∧
      ∀ (θ : ℝ) (Q : Set PlaneField), (∀ᵐ g ∂plaw (sd k), g ∈ Q) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (m : ℂ → ℝ) (w : ℕ → ℂ) (h : Ω → Fld U) (γ : Ω → ℕ → Ray),
        properMean U m → SameField (.proper U m) k P w (fun _ => θ) h γ →
        ∀ᵐ x ∂P, let g := reduceField r (restrictField (ballWin o (5 * s)) (h x))
          ∀ᵐ f ∂K g, f.part (ballWin o (5 * s)) = g ∧ f.rep ∈ Q ∧ ∀ i, w i ∈ ball o (2 * s) →
            seen U o (4 * s) (w i) (γ x i) = pst (ln F θ (w i) f.rep) (w i) o (4 * s) := by
  subst hrk
  have hr := N21_2.seed_r_pos (good hk)
  have hG : PlaneGraph (sd k) := (graph28_3 @N27_5Closed.n27_5 @N28_2Proof.n28_2 hk).1
  set B := ballWin o (5 * s) with hBd
  have hne : (points B).Nonempty := by
    rw [points_ball]; exact nonempty_ball.2 (by linarith)
  have hBU : insideCompactly B U := by
    rw [insideCompactly, points_ball]
    refine ⟨isBounded_ball.isCompact_closure, fun w hw => hos.2 (subset_closure ?_)⟩
    rw [points_ball]
    exact closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hw)
  obtain ⟨K, hK, hKp⟩ := exists_completion hr hne
  refine ⟨K, hK, fun θ Q hQ Ω _ P m w h γ hm hS => ?_⟩
  obtain ⟨h1, hU, h3, h2⟩ := hm
  obtain ⟨-, -, -, hh, hS⟩ := hS
  -- the good plane fields
  have hgood : ∀ᵐ g ∂plaw (sd k), g ∈ Q ∧ ∀ i, w i ∈ ball o (2 * s) →
      Nice (ray F θ (w i) g) ∧ lg hk hG (ballWin (o - w i) (4 * s)) (ballWin (o - w i) (5 * s))
        (reduceField (sd k).r (moveField (ballWin (o - w i) (5 * s)) (w i) (θ * (sd k).σ)
          (restrictField B g))) = (ray F θ (w i) g).exitPath (ballWin (o - w i) (4 * s)) := by
    refine hQ.and (ae_all_iff.2 fun i => ?_)
    by_cases hi : w i ∈ ball o (2 * s)
    · filter_upwards [ae_ray hk hF θ (w i), ae_plane_read hk hG hF θ hs hi] with g a1 a2 _
      exact ⟨a1, a2⟩
    · exact ae_of_all _ fun _ hi' => absurd hi' hi
  have h4 : (wpField (sd k).r).map (fun f => f.rep) = plaw (sd k) := (N28_3.plane_background_law (good hk)).symm
  rw [← h4] at hgood
  have h5 := hKp _ (ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable hgood)
  have hh' : P.map h = gffLaw U m := hh.2.trans (ite_eq_right hU)
  have h6 := (law_part hr hne h1 h2 hBU).ae_le h5
  rw [← hh'] at h6
  have hLu : Measurable fun g : Fld U => reduceField (sd k).r (restrictField B g) :=
    (N21_2Fin.measurable_reduce _).comp (N2_3R.measurable_restrictField (subset_closure.trans hBU.2))
  have h7 := ae_of_ae_map hh.1 (ae_of_ae_map hLu.aemeasurable h6)
  have h8 : ∀ᵐ x ∂P, ∀ i, w i ∈ ball o (2 * s) → _ := ae_all_iff.2 fun i => by
    by_cases hi : w i ∈ ball o (2 * s)
    · exact (ae_proper_read hk hG hU h1 h2 h3 θ (hS i) hs hi hos).mono fun _ a _ => a.2
    · exact ae_of_all _ fun _ hi' => absurd hi' hi
  filter_upwards [h7, h8] with x a1 a2
  show ∀ᵐ f ∂K (reduceField (sd k).r (restrictField B (h x))), _
  filter_upwards [a1] with f ⟨b1, b2, b3⟩
  refine ⟨b1, b2, fun i hi => ?_⟩
  obtain ⟨c1, c2⟩ := b3 i hi
  refine seen_eq c1 (ball_subset_ball (by linarith) hi) ?_
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 b1
  rw [← a2 i hi, ← c2, hj]
  have h9 : moveField (ballWin (o - w i) (5 * s)) (w i) (θ * (sd k).σ) (shift (restrictField B f.rep) (j * (sd k).r)) =
      shift (moveField (ballWin (o - w i) (5 * s)) (w i) (θ * (sd k).σ) (restrictField B f.rep)) (j * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply ball_maps, moveField_apply ball_maps, N25_2Pin.shift_apply, mass_bk]
    ring
  rw [h9, reduce_shift_int]

/-- **Step 5 of node 31.7: the completion of the local field to a plane field.** -/
theorem matchStep : MatchStep := by
  intro k hk F hF U o s hs hos
  have h1 : insideCompactly (ballWin o (6 * (4 / 5 * s))) U := by
    rw [insideCompactly, points_ball] at hos ⊢
    have h2 : closure (ball o (6 * (4 / 5 * s))) ⊆ closure (ball o (6 * s)) :=
      closure_mono (ball_subset_ball (by linarith))
    exact ⟨isBounded_ball.isCompact_closure, h2.trans hos.2⟩
  have h2 := match_core hk hF (N29_11Fin.sd_r hk) U o (4 / 5 * s) (by linarith) h1
  rw [show 5 * (4 / 5 * s) = 4 * s by ring, show 4 * (4 / 5 * s) = 16 / 5 * s by ring,
    show 2 * (4 / 5 * s) = 8 / 5 * s by ring] at h2
  exact h2

end IGBlueprint.Lib.N31_7Fin
