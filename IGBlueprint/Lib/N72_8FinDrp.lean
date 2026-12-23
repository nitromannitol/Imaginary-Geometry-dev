import IGBlueprint.Lib.N72_8FinDrpLaw

/-!
# Node 72.8: `PlaneToDisk`

`planeToDisk`: the statement at the first full turn of the plane ray gives the statement for the law `one p 0`, for every coupled field. The field of the plane on the event of a full
turn is glued to `ν × P`, where `ν` is the law of the start: the pair of `P`, turned to the start, is the pair at the first full turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr StripLaw nearStep root_turn)
open IGBlueprint.Lib.N72_4Fin (one srcP hs hs_nonneg one_ae_path inw_of)
open IGBlueprint.Lib.N72_8Fin.Dry (xs yo ry AtTurn PlaneToDisk WallsRunL)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : ConeProfile}

theorem nullPre {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {f : Ω → Y} (hf : AEMeasurable f μ) {E : Set Y} (hE : NullMeasurableSet E (μ.map f)) :
    NullMeasurableSet (f ⁻¹' E) μ := by
  have h := hE
  rw [Measure.map_congr hf.ae_eq_mk] at h
  refine (h.preimage (hf.measurable_mk.quasiMeasurePreserving μ)).congr ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  exact propext (by show hf.mk f x ∈ E ↔ f x ∈ E; rw [hx])

/-- A restriction and an image, for a null measurable set. -/
theorem map_restrict₀ {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {f : Ω → Y} (hf : AEMeasurable f μ) {E : Set Y} (hE : NullMeasurableSet E (μ.map f)) :
    (μ.restrict (f ⁻¹' E)).map f = (μ.map f).restrict E := by
  have hE' : NullMeasurableSet (f ⁻¹' E) μ := nullPre hf hE
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply_of_aemeasurable hf.restrict hS, Measure.restrict_apply₀' hE', Measure.restrict_apply hS, Measure.map_apply₀ hf (hS.nullMeasurableSet.inter hE)]
  rfl

/-- **From the plane to the disk**, given the law of the plane pair. -/
theorem planeToDisk (hS : StripLaw) : PlaneToDisk := by
  intro hPM p hp s z₀ r hr hr2 hB b hb z hz P _ hP1 hP2 hfld
  obtain ⟨h1, h2, h3, h4, h5⟩ := N72_4Fin.src_facts hp
  have hq : (xs p).good := N46_3Fin.ext_good h4
  obtain ⟨-, -, -, -, -, -, -, hX, -, -⟩ := inw_of hS h4
  have hpr := N42_4Fin.prob_wp h4
  have hr0 : 0 < (srcP p).r := N21_2.seed_r_pos h4.2.2.1
  have hrq : 0 < (xs p).r := N21_2.seed_r_pos hq
  obtain ⟨N, hN, hEn, hFm, hst, hlaw⟩ := turn_law hp hq
  set J : WPField (srcP p).r → PlanePair (xs p) := fun x => (ry p x, yo p x) with hJ
  have hJm : AEMeasurable J (wpField (srcP p).r) := hX.1
  have hJl : (wpField (srcP p).r).map J = entrance (xs p) := hX.2
  have hpe : IsProbabilityMeasure (entrance (xs p)) := by rw [← hJl]; exact (Measure.isProbabilityMeasure_map_iff hJm).2 hpr
  -- the plane, on the event
  set E := evt p N with hE
  set c := entrance (xs p) E with hc
  have hct : c ≠ ⊤ := measure_ne_top _ _
  have hEJ : NullMeasurableSet (J ⁻¹' E) (wpField (srcP p).r) := nullPre hJm (by rw [hJl]; exact hEn)
  set μ : Measure (WPField (srcP p).r) := c⁻¹ • (wpField (srcP p).r).restrict (J ⁻¹' E) with hμ
  have hac : μ ≪ wpField (srcP p).r := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hμJ : μ.map J = c⁻¹ • (entrance (xs p)).restrict E := by
    rw [hμ, Measure.map_smul (hf := hJm.restrict), map_restrict₀ hJm (by rw [hJl]; exact hEn), hJl]
  have hJμ : AEMeasurable J μ := hJm.mono_ac hac
  have : IsProbabilityMeasure (μ.map J) := ⟨by
    rw [hμJ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]; exact ENNReal.inv_mul_cancel hN hct⟩
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hJμ).1 this
  have hac' : μ.map J ≪ entrance (xs p) := by rw [hμJ]; exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hsm : AEMeasurable (stt p N) (μ.map J) := hst.mono_ac hac'
  have hfm : AEMeasurable (fst₁ p N) (μ.map J) := hFm.mono_ac hac'
  -- the disk, with the start
  set ν : Measure ℝ := (μ.map J).map (stt p N) with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hsm).2 inferInstance
  set PP : Measure (ℝ × DiskPair × HField) := ν.prod P with hPP
  have hPP2 : PP.map Prod.snd = P := by rw [hPP, Measure.map_snd_prod, measure_univ, one_smul]
  set G : ℝ × DiskPair × HField → Radial × ModField punctured (xs p).r := fun y => diskReduction (xs p).r (bk p y.1 y.2.1) with hG
  have hGm : Measurable G := (N25_6Fin.measurable_red _).comp (Measurable.comp (g := fun z : ℝ × DiskPair => bk p z.1 z.2) (f := fun y : ℝ × DiskPair × HField => (y.1, y.2.1))
    (meas_bk p) (Measurable.prodMk measurable_fst measurable_snd.fst))
  have hred : Measurable fun z : ℝ × DiskPair => diskReduction (xs p).r (bk p z.1 z.2) := (N25_6Fin.measurable_red _).comp (meas_bk p)
  have hone : IsProbabilityMeasure (one p 0) := Dry.prob_one hp 0
  have e : μ.map (fst₁ p N ∘ J) = PP.map G := by
    rw [← AEMeasurable.map_map_of_aemeasurable hfm hJμ]
    refine Measure.ext fun S hS => ?_
    have mS : MeasurableSet {z : ℝ × DiskPair | diskReduction (xs p).r (bk p z.1 z.2) ∈ S} := hred hS
    have mg : Measurable fun w : ℝ => (one p 0) {u | diskReduction (xs p).r (bk p w u) ∈ S} := measurable_measure_prodMk_left mS
    have a1 : PP.map G S = ∫⁻ w, (one p 0) {u | diskReduction (xs p).r (bk p w u) ∈ S} ∂ν := by
      rw [Measure.map_apply hGm hS, hPP, Measure.prod_apply (hGm hS)]
      refine lintegral_congr fun w => ?_
      have h := Measure.map_apply (μ := P) measurable_fst (measurable_prodMk_left (x := w) mS)
      rw [hP1] at h
      exact h.symm
    rw [a1, hν, lintegral_map' mg.aemeasurable hsm, hμJ, lintegral_smul_measure, Measure.map_smul (hf := hFm.restrict), Measure.smul_apply, hlaw S hS]
  -- the facts on both sides
  have b1 : ∀ᵐ x ∂μ, (ry p x) ∈ N22_1Fin.Good ∧ (ry p x).X (hs N (ry p x)) = fullTurn ∧ ∀ s, 0 ≤ s → s < hs N (ry p x) → (ry p x).X s ≠ fullTurn := by
    have h := ae_evt hq N
    rw [← hJl] at h
    have h := hac.ae_le (ae_of_ae_map hJm h)
    have h' : ∀ᵐ x ∂μ, J x ∈ E := Measure.ae_smul_measure ((ae_restrict_iff'₀ hEJ).2 (ae_of_all _ fun x hx => hx)) _
    filter_upwards [h, h'] with x h1 h2 using ⟨h1.1, h1.2 h2⟩
  have b2 : ∀ᵐ u ∂one p 0, Nr u.1 ∧ u.1.W 0 = 0 ∧ u.1 ∈ N21_3.Cset := by
    have k1 : ∀ᵐ u ∂one p 0, Nr u.1 := one_ae_path hp (nearStep p.K p.c _ 0 hp.1.1 (N72_3Fin.crit_le hp) hp.2.2)
    have k2 : ∀ᵐ u ∂one p 0, u.1.W 0 = 0 := one_ae_path hp (A := fun r => r.W 0 = 0) (N56_1Fin.ae_W_zero (hK0 hp) (N72_3Fin.low hp) ⟨le_rfl, by positivity⟩)
    have k3 : ∀ᵐ u ∂one p 0, u.1 ∈ N21_3.Cset := by
      refine one_ae_path hp (A := fun r => r ∈ N21_3.Cset) ?_
      exact RepDisk.ae_cont (hK0 hp) (by rw [add_zero]; exact (N72_4Fin.one_legal' (N72_3Fin.low hp) 0).1)
    filter_upwards [k1, k2, k3] with u a b c using ⟨a, b, c⟩
  have b3 : ∀ᵐ y ∂P, Nr y.1.1 ∧ y.1.1.W 0 = 0 ∧ y.1.1 ∈ N21_3.Cset := by
    rw [← hP1] at b2; exact ae_of_ae_map measurable_fst.aemeasurable b2
  have b4 : ∀ᵐ y ∂PP, (Nr y.2.1.1 ∧ y.2.1.1.W 0 = 0 ∧ y.2.1.1 ∈ N21_3.Cset) ∧
      restrictField (win (ball z₀ r)) y.2.2 = N72_4Fin.dfl p 0 y.2.1.2 s (win (ball z₀ r)) := by
    have h := b3.and hfld
    rw [← hPP2] at h; exact ae_of_ae_map measurable_snd.aemeasurable h
  -- the codes
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have s1 : StdAe PP := by
    obtain ⟨S, _, _, c', d', hc', hd', hdc'⟩ := N24_2Fin.stdAe_pair (P := one p 0) (b2.mono fun _ h => h.2.2)
    refine ⟨ℝ × S × HField, inferInstance, inferInstance, Prod.map id (Prod.map c' id), Prod.map id (Prod.map d' id), measurable_id.prodMap (hc'.prodMap measurable_id),
      measurable_id.prodMap (hd'.prodMap measurable_id), ?_⟩
    rw [← hP1] at hdc'
    have h := ae_of_ae_map measurable_fst.aemeasurable hdc'
    rw [← hPP2] at h
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h] with y hy using Prod.ext rfl (Prod.ext hy rfl)
  have hFJ : AEMeasurable (fst₁ p N ∘ J) μ := hfm.comp_aemeasurable hJμ
  have s2 : StdAe (PP.map G) := by
    rw [← e]
    refine N25_6Fin.stdAe_red hrq ((ae_map_iff hFJ (measurable_fst N21_3.measurableSet_Cset)).2 ?_)
    filter_upwards [b1] with x hx using N25_6Fin.cset_inward hx.1 _
  obtain ⟨S, _, Q, d, hQ, hd, q1, q2, q3, q4⟩ := glue (N40_4Fin.stdAe_wp hr0) s1 hFJ hGm s2 e
  have md : Measurable fun y : WPField (srcP p).r × S => d y.2 := hd.comp measurable_snd
  have c1 : ∀ᵐ y ∂Q, (ry p y.1) ∈ N22_1Fin.Good ∧ (ry p y.1).X (hs N (ry p y.1)) = fullTurn ∧ ∀ s, 0 ≤ s → s < hs N (ry p y.1) → (ry p y.1).X s ≠ fullTurn := by
    rw [← q1] at b1; exact ae_of_ae_map measurable_fst.aemeasurable b1
  have c2 : ∀ᵐ y ∂Q, (Nr (d y.2).2.1.1 ∧ (d y.2).2.1.1.W 0 = 0 ∧ (d y.2).2.1.1 ∈ N21_3.Cset) ∧
      restrictField (win (ball z₀ r)) (d y.2).2.2 = N72_4Fin.dfl p 0 (d y.2).2.1.2 s (win (ball z₀ r)) := by
    rw [← q2] at b4; exact ae_of_ae_map md.aemeasurable b4
  have tn : ∀ y : ℝ × DiskPair × HField, Nr y.2.1.1 → Nr (bk p y.1 y.2.1).1 := fun y h =>
    h.turn h.gen (by rw [bk_W]; exact N68_3Fin.allGen_turn h.gen _) (bk_W _ _)
  have mh : Measurable fun y : WPField (srcP p).r × S => (d y.2).2.2 := measurable_snd.snd.comp md
  have key := hPM p hp s z₀ r hr hr2 hB b hb z hz (WPField (srcP p).r × S) Q Prod.fst (fun y => bk p (d y.2).1 (d y.2).2.1) (fun y => hs N (ry p y.1)) (fun y => (d y.2).2.2)
    measurable_fst.aemeasurable mh.aemeasurable (by rw [q1]; exact hac)
    (by
      have h : Q.map (fun y => (d y.2).2.2) = P.map Prod.snd := by
        rw [← hPP2, ← q2, Measure.map_map measurable_snd md, Measure.map_map measurable_snd (measurable_snd.comp md)]; rfl
      rw [h]; exact hP2)
    (by
      filter_upwards [c1, c2, q3] with y k1 k2 k3
      exact ⟨hs_nonneg _ _, k1.2.1, k1.2.2, congrArg Prod.fst k3, congrArg Prod.snd k3, tn _ k2.1.1⟩)
    (by
      filter_upwards [c2] with y k2
      refine ⟨0, -1, ?_⟩
      have hw : (bk p (d y.2).1 (d y.2).2.1).1.W 0 = (d y.2).1 := by rw [bk_W]; show _ + _ = _; rw [k2.1.2.1, add_zero]
      rw [hw, k2.2]
      exact dfl_bk hp _ _ s (by rw [Rid.ball_pts]; exact ball_subset_closedBall.trans hB) (by rw [Rid.ball_pts]; exact Slr.crc_inj_any _ hr2))
  have fin := q4 (fun y => WallsRunL p b z y.2.2 y.2.1.1.W s (ball z₀ r)) (by
    filter_upwards [key, c2] with y k1 k2 Y Z q' V hR
    have hN' := tn _ k2.1.1
    refine k1 Y Z q' V (root_turn (b := -(d y.2).1) (r := Lst.bar (bk p (d y.2).1 (d y.2).2.1).1.W) (s := Lst.bar (d y.2).2.1.1.W) hN'.gen hN'.lim ?_ hR)
    show (d y.2).2.1.1.W = fun t => -(d y.2).1 + (bk p (d y.2).1 (d y.2).2.1).1.W t
    rw [bk_W]; funext t; ring)
  obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod fin).exists
  exact hw.mono fun y hy _ _ => hy

end IGBlueprint.Lib.N72_8Fin.Drp
