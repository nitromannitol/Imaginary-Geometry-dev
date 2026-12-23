import IGBlueprint.Lib.N8_2FinCutL
import IGBlueprint.Lib.N10_6FinRst
import IGBlueprint.Lib.N10_6FinCmp
import IGBlueprint.Lib.N10_6Antichain
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.StrongMarkovWord
import IGBlueprint.Lib.StrongMarkovLive
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N9_2Path
import InteractingSLE.Spec.Supplement.GW2BjExit

/-!
# Restart at a prefix stop, for every ready word

`restart_live` asks for a stage with infinite lifetime, so it does not apply to a
word which is ready but not legal (its chord ends at its threshold). Here the same
disintegration is proved for every ready word. A curve on which the stop is live
is cut before the lifetime of its stage (`live_iff_ES`), the joint law of the cut
and of the restarted path is `joint_ES`, and the chart and the word read off the
cut are those of the stage, by completing the stage (`cut_reads`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Gate

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts zip_W ae_stage rpath_cuts)
open IGBlueprint.Lib.StageMarkov (rpath stSh stSt wd)
open IGBlueprint.Lib.N2_1 (Ψ)
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.CurveBorel

/-! ### The part of a join after its first curve -/

/-- As `N1_1J.join_parts`, for a second curve which is only not constant. -/
theorem join_parts' {a b : Curve} (hab : a.finish = b.start)
    (ha : ∃ x ∈ unitInterval, a.run x ≠ a.run 0) (hb : ∃ y ∈ unitInterval, b.run y ≠ b.run 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (Curve.join a b).part 0 θ = a ∧ (Curve.join a b).part θ 1 = b := by
  set F := N1_1J.joinF a b with hFdef
  have hFc : Continuous F := N1_1J.continuous_joinF hab
  have hF : ContinuousOn F unitInterval := hFc.continuousOn
  set R := N5_2.rawOf F with hRdef
  have hR : ∀ u : unitInterval, R u = F u := fun u => N1_2.ofFun_spec hF u
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hFa : ∀ x ∈ unitInterval, F (x / 2) = a.run x := fun x hx => by
    show (if x / 2 ≤ 1 / 2 then a.run (2 * (x / 2)) else _) = _
    rw [if_pos (by linarith [hx.2])]
    congr 1
    ring
  have hF0 : F 0 = a.run 0 := by simpa using hFa 0 ⟨le_rfl, zero_le_one⟩
  have hFh : F (1 / 2) = a.finish := by
    have := hFa 1 ⟨zero_le_one, le_rfl⟩
    rw [show (1 : ℝ) / 2 = 1 / 2 from rfl] at this
    exact this
  obtain ⟨x, hx, hxa⟩ := ha
  let xh : unitInterval := ⟨x / 2, by linarith [hx.1], by linarith [hx.2]⟩
  have hRx : R xh ≠ R 0 := by
    rw [hR, hR]
    show F (x / 2) ≠ F 0
    rw [hFa x hx, hF0]
    exact hxa
  have hL : 0 < Curve.clock R 1 := N6_3.clock_pos_of_ne hRx
  set θ := Phi R half with hθdef
  have hθ0 : 0 < (θ : ℝ) := by
    by_contra hneg
    have hθz : θ = 0 := Subtype.ext (le_antisymm (not_lt.1 hneg) θ.2.1)
    have hle : Phi R xh ≤ θ := Phi_mono R (show (x / 2 : ℝ) ≤ 1 / 2 by linarith [hx.2])
    have hz : Phi R xh = Phi R 0 := by
      rw [Phi_zero R hL]
      exact le_antisymm (hθz ▸ hle) (Phi R xh).2.1
    exact hRx (eq_of_Phi_eq R hL hz)
  have hθ1 : (θ : ℝ) < 1 := by
    by_contra hneg
    have hθo : θ = 1 := Subtype.ext (le_antisymm θ.2.2 (not_lt.1 hneg))
    obtain ⟨y, hy, hyb⟩ := hb
    have hy0 : y ≠ 0 := fun h => hyb (by rw [h])
    have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    let yh : unitInterval := ⟨(1 + y) / 2, by linarith [hy.1], by linarith [hy.2]⟩
    have h1 : Phi R half ≤ Phi R yh := Phi_mono R (show (1 / 2 : ℝ) ≤ (1 + y) / 2 by linarith)
    have h2 : Phi R yh ≤ Phi R half := by
      rw [← hθdef, hθo]
      exact (Phi R yh).2.2
    have h3 := eq_of_Phi_eq R hL (le_antisymm h1 h2)
    rw [hR, hR] at h3
    have e1 : F half = F (1 / 2) := rfl
    have e2 : F yh = b.run y := by
      show (if (1 + y) / 2 ≤ 1 / 2 then _ else b.run (2 * ((1 + y) / 2) - 1)) = b.run y
      rw [if_neg (by linarith)]
      congr 1
      ring
    rw [e1, e2, hFh, hab] at h3
    exact hyb h3.symm
  refine ⟨θ, hθ0.le, hθ1.le, ?_, ?_⟩
  · rw [N1_1J.join_eq, IGBlueprint.Lib.N1_1J.part0_Phi hF hL half hθ0]
    have e : Curve.ofFun (fun x => F ((half : ℝ) * x)) = Curve.ofFun a.run := by
      refine N5_2.ofFun_congr fun y hy => ?_
      show F (1 / 2 * y) = a.run y
      rw [show (1 : ℝ) / 2 * y = y / 2 by ring, hFa y hy]
    rw [e]
    exact N1_2.ofFun_run (N4_3Rep.hasRep a)
  · rw [N1_1J.join_eq, N5_2.part_Phi hF hL half hθ1]
    have e : Curve.ofFun (fun x => F ((half : ℝ) + (1 - half) * x)) = Curve.ofFun b.run := by
      refine N5_2.ofFun_congr fun y hy => ?_
      show F (1 / 2 + (1 - 1 / 2) * y) = b.run y
      by_cases hy0 : y = 0
      · subst hy0
        rw [show (1 : ℝ) / 2 + (1 - 1 / 2) * 0 = 1 / 2 by ring, hFh, hab]
        rfl
      · have hpos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        show (if 1 / 2 + (1 - 1 / 2) * y ≤ 1 / 2 then _ else b.run (2 * (1 / 2 + (1 - 1 / 2) * y) - 1))
          = b.run y
        rw [if_neg (by linarith)]
        congr 1
        ring
    rw [e]
    exact N1_2.ofFun_run (N4_3Rep.hasRep b)

/-! ### A live cut is a cut before the lifetime -/

theorem life_pos_of_live {S : PrefixStop} (h0 : c0 ∉ S.hits) {a : Stage} (hg : a.generated)
    (hp : a.path ∈ S.live) : 0 < a.life := by
  refine pos_iff_ne_zero.2 fun hl => h0 ?_
  have hη : ∀ t : ℝ≥0, a.η t = 0 := fun t => by
    rw [hg.2.2.1 t (by rw [hl]; exact bot_le), hl, ENNReal.toNNReal_zero]
    exact hg.1.1
  have e : a.path = c0 := by
    unfold Stage.path c0
    refine N6_3.ofFun_congr fun u _ => ?_
    unfold Stage.fromTime Stage.endPoint
    split_ifs with h1 h2
    · rw [hη]
    · exact absurd (hl.symm.trans h2) ENNReal.zero_ne_top
    · rw [hη]
  rw [← e]
  exact hp.1

theorem live_iff_ES {S : PrefixStop} (hS : S.Valid) (h0 : c0 ∉ S.hits) {a : Stage} (ha : a ∈ Gd) :
    a.path ∈ S.live ↔ a ∈ ES S := by
  have hg := Gd.gst ha
  constructor
  · intro hp
    have hl := life_pos_of_live h0 hg.1 hp
    obtain ⟨t, ht, hseg⟩ := N10_6.segment_of_prefix hg.1 hg.2.1 hg.2.2 hl (hS.2.2 _ hp.1).1 hp.2
    have e := IGBlueprint.Lib.N4_6PrefixStop.aliveHitE_eq_of_cut hS hg.1 hg.2.1 hg.2.2 ht hp.1 hseg
    exact ⟨ha, show IGBlueprint.Lib.N4_6PrefixStop.aliveHitE S a < a.life by rw [e]; exact ht⟩
  · intro h
    obtain ⟨ht, hp, hseg, -⟩ := ES_spec hS h
    exact live_of_attained hg ht hp hseg

theorem Tm_pos {S : PrefixStop} (hS : S.Valid) (h0 : c0 ∉ S.hits) {a : Stage} (ha : a ∈ ES S) :
    0 < Tm S a := by
  obtain ⟨-, hp, hseg, -⟩ := ES_spec hS ha
  have hg := Gd.gst ha.1
  refine pos_iff_ne_zero.2 fun h => h0 ?_
  rw [h, segment_zero hg.1] at hseg
  rw [hseg]
  exact ((hS.2.2 _ hp).2 _ ⟨1, ⟨zero_le_one, le_rfl⟩, part_zero_one' _⟩).1

/-! ### The stage completed -/

/-- Before the lifetime, the force points at rational times are read off the driver. -/
def Rat (w : Word) (a : Stage) : Prop :=
  ∀ q : ℚ, (((q : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life → imgSt w a (q : ℝ).toNNReal =
    InteractingSLE.Theorem14.GW2Bh.imgStateRead w.xL w.xR (q : ℝ).toNNReal a.W

theorem ae_rat {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    ∀ᵐ a ∂stageLaw K w, Rat w a := by
  have hS : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  obtain ⟨e, X, hrun, -, hlaw⟩ := hS
  obtain ⟨hXm, ⟨F, B, hEv⟩, hfrz⟩ := id hrun
  have hm : MeasurableSet {a : Stage | Rat w a} := by
    refine measurableSet_setOf.2 (Measurable.forall fun q => ?_)
    refine (measurableSet_setOf.1 (measurableSet_lt measurable_const
      PathMeasurable.measurable_life)).imp (measurableSet_setOf.1 ?_)
    exact measurableSet_eq_fun (measurable_imgSt w _)
      ((InteractingSLE.Theorem14.GW2Bh.measurable_imgStateRead _ _ _).comp measurable_W)
  rw [← hlaw, ae_map_iff (p := fun a : Stage => Rat w a) hXm.aemeasurable hm]
  filter_upwards [hfrz, hEv.2.2.2.2.2] with ω h1 hp
  intro q hq
  set t : ℝ≥0 := (q : ℝ).toNNReal
  have hζ : ENNReal.ofReal (t : ℝ) < (Drive.life ∘ Stage.toDrive ∘ X) ω := by
    show ENNReal.ofReal (t : ℝ) < (X ω).life
    rw [ENNReal.ofReal_coe_nnreal]
    exact hq
  have hWc : ContinuousOn (X ω).W (Iic t) := h1.1.1.continuousOn
  rw [InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ hWc]
  unfold imgSt InteractingSLE.Theorem14.GW2Sdg.imgState
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact InteractingSLE.Sec7.SideHeight.vL_eq_neg_rightImg_frozenDrive hp hζ le_rfl i
  · exact InteractingSLE.Sec7.SideHeight.vR_eq_rightImg_frozenDrive hp hζ le_rfl j

/-- **A stage before its lifetime is the beginning of a stage which lives for ever.** -/
theorem exists_word_stage {w : Word} {a : Stage} (hF : Facts w a) (hr : Rat w a) {t : ℝ≥0}
    (htl : (t : ℝ≥0∞) < a.life) :
    ∃ c ∈ GoodSt, c ∈ wordM w ∧ c.segment t = a.segment t ∧ c.zipChart t = a.zipChart t ∧
      a.reword w t = c.reword w t := by
  obtain ⟨c, hc, hcW, hcη⟩ := (Pre.of_facts hF).exists_full
  have hW : Continuous a.W := hF.frozen.1
  set I := fun u : ℝ≥0 => InteractingSLE.Theorem14.GW2Sdg.imgState w.xL w.xR a.W u with hI
  have hIc : Continuous I := InteractingSLE.Theorem14.GW2Bh.continuous_imgState _ _ hW
  set V : Side → ℕ → ℝ≥0 → ℝ := fun s i u => match s with
    | .left => if h : i < w.left.length then (I u).2.1 ⟨i, h⟩ else 0
    | .right => if h : i < w.right.length then (I u).2.2 ⟨i, h⟩ else 0 with hV
  set c' : Stage := ⟨⟨a.W, V, ⊤⟩, c.η⟩ with hc'
  have hg' : c'.generated := by
    have h := hc.1
    unfold Stage.generated at h ⊢
    have e1 : c'.W = c.W := hcW.symm
    have e2 : c'.life = c.life := hc.2.1.symm
    rw [e1, e2]
    exact h
  have hVc : ∀ s i, Continuous (c'.V s i) := by
    intro s i
    cases s
    · show Continuous fun u => V .left i u
      simp only [hV]
      split_ifs
      · exact (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp hIc))
      · exact continuous_const
    · show Continuous fun u => V .right i u
      simp only [hV]
      split_ifs
      · exact (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp hIc))
      · exact continuous_const
  have hcont : c' ∈ ContStage := ⟨hW, hVc⟩
  have hgood : c' ∈ GoodSt := ⟨hg', rfl, hcont, hF.zero⟩
  have hst : ∀ u : ℝ≥0, imgSt w c' u = I u := by
    intro u
    unfold imgSt
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
    · show (if h : i.val < w.left.length then (I u).2.1 ⟨i.val, h⟩ else 0) = (I u).2.1 i
      rw [dif_pos i.isLt]
    · show (if h : j.val < w.right.length then (I u).2.2 ⟨j.val, h⟩ else 0) = (I u).2.2 j
      rw [dif_pos j.isLt]
  have hm : c' ∈ wordM w := by
    intro q
    rw [hst]
    exact (InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ hW.continuousOn).symm
  have hseg : c'.segment t = a.segment t := by
    unfold Stage.segment
    refine N6_3.ofFun_congr fun u hu => ?_
    show pt (c.η ((t : ℝ) * u).toNNReal) = pt (a.η ((t : ℝ) * u).toNNReal)
    rw [hcη]
    refine le_trans (ENNReal.coe_le_coe.2 ?_) htl.le
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right t.coe_nonneg hu.2
  have hzip : c'.zipChart t = a.zipChart t := zip_W rfl t
  have hat : imgSt w a t = imgSt w c' t := by
    rw [hst]
    have hac : a ∈ ContStage := ⟨hW, hF.frozen.2.1⟩
    obtain ⟨u, -, hu, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto (t : ℝ)
    have h1 := ((continuous_imgSt w hac).tendsto (t : ℝ)).comp hlim
    have h2 := ((hIc.comp continuous_real_toNNReal).tendsto (t : ℝ)).comp hlim
    have e : (fun n => imgSt w a ((u n : ℚ) : ℝ).toNNReal) =
        fun n => I ((u n : ℚ) : ℝ).toNNReal := funext fun n => by
      have hlt : (((u n : ℚ) : ℝ).toNNReal : ℝ≥0∞) < a.life := by
        refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) htl
        rw [Real.toNNReal_le_iff_le_coe]
        exact (hu n).le
      rw [hr (u n) hlt, InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ hW.continuousOn]
    have h1' : Tendsto (fun n => imgSt w a ((u n : ℚ) : ℝ).toNNReal) atTop
        (𝓝 (imgSt w a (t : ℝ).toNNReal)) := h1
    have h2' : Tendsto (fun n => I ((u n : ℚ) : ℝ).toNNReal) atTop
        (𝓝 (I (t : ℝ).toNNReal)) := h2
    rw [e] at h1'
    have := tendsto_nhds_unique h1' h2'
    rwa [Real.toNNReal_coe] at this
  exact ⟨c', hgood, hm, hseg, hzip, reword_eq_of_imgSt w hat⟩

/-- **The word and the chart read off a cut before the lifetime are those of the stage.** -/
theorem cut_reads {w : Word} {a : Stage} (hF : Facts w a) (hr : Rat w a) {t : ℝ≥0} (ht : 0 < t)
    (htl : (t : ℝ≥0∞) < a.life) :
    a.reword w t = segWord w (a.segment t) ∧
      EqOn (segChart (a.segment t)) (a.zipChart t) (closure half) := by
  obtain ⟨c, hc, hm, hseg, hzip, hrew⟩ := exists_word_stage hF hr htl
  constructor
  · rw [hrew, reword_eq_segWord w hc hm ht, hseg]
  · rw [← hseg, ← hzip]
    exact segChart_spec hc ht

/-- **The tail after a cut before the lifetime is the restarted path, zipped up.** -/
theorem tail_cut {w : Word} {a : Stage} (hF : Facts w a) (hg : a ∈ GSt) {t : ℝ≥0} (ht : 0 < t)
    (htl : (t : ℝ≥0∞) < a.life) :
    a.path.after (a.segment t) = (rpath w t a).map (a.zipChart t) ∧
      (rpath w t a).trace ⊆ closure half := by
  have hP := Pre.of_facts hF
  obtain ⟨d, h⟩ := hP.exists_cuts ht htl
  rw [rpath_cuts hF h]
  refine ⟨?_, h.tail.1⟩
  set b := d.path.map (a.zipChart t) with hb
  set s := a.segment t with hs
  have hpath : a.path = s.join b := h.path
  have hbst : b.start = a.zipChart t (pt 0) := by
    rw [hb, N6_4Fin.start_map_on h.tail.1 h.cont, h.tail.2]
  have hab : s.finish = b.start := h.tip.trans hbst.symm
  have htr : s.trace = pt '' a.track t := N4_6PrefixGeom.trace_segment_generated hg.1 t
  have hlt : ∀ u : ℝ≥0, u ≤ t → (u : ℝ≥0∞) < a.life := fun u hu =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) htl
  have h0l : ((0 : ℝ≥0) : ℝ≥0∞) < a.life := hlt 0 bot_le
  have ha : ∃ x ∈ unitInterval, s.run x ≠ s.run 0 := by
    by_contra hne
    push Not at hne
    have hc : ∀ p ∈ s.trace, p = s.run 0 := by
      rintro p ⟨x, hx, rfl⟩
      exact hne x hx
    have h1 := hc (pt (a.η 0)) (by rw [htr]; exact ⟨_, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩, rfl⟩)
    have h2 := hc (pt (a.η t)) (by rw [htr]; exact ⟨_, ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩, rfl⟩)
    have h3 := hP.inj h0l htl (OnePoint.coe_injective (h1.trans h2.symm))
    exact ht.ne h3
  -- a later point of the path, not on the segment
  obtain ⟨u, htu, hul⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htl
  have htu' : t < u := ENNReal.coe_lt_coe.1 htu
  have hfin : b.start = pt (a.η t) := by
    rw [← hab, hs]
    have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg.1
    have e : (a.segment t).finish = pt (a.η ((t : ℝ) * 1).toNNReal) :=
      by
        have hc : ContinuousOn (fun x : ℝ => (pt (a.η ((t : ℝ) * x).toNNReal) : Sph)) unitInterval :=
          (OnePoint.continuous_coe.comp
            (hη.comp (continuous_real_toNNReal.comp (by fun_prop)))).continuousOn
        show (Curve.ofRaw _).finish = _
        rw [N4_3Rep.finish_ofRaw]
        exact N1_2.ofFun_spec hc 1
    rw [e, mul_one, Real.toNNReal_coe]
  have hb' : ∃ y ∈ unitInterval, b.run y ≠ b.run 0 := by
    have hu : (pt (a.η u) : Sph) ∈ a.path.trace := by
      rw [IGBlueprint.Lib.N9_2Path.trace_path hg.1]
      have h1 : (0 : ℝ) ≤ (u : ℝ) := u.coe_nonneg
      have h2 : (0 : ℝ) < 1 + u := by linarith
      refine ⟨(u : ℝ) / (1 + u), ⟨div_nonneg h1 h2.le, (div_le_one h2).2 (by linarith)⟩, ?_⟩
      have h3 : (u : ℝ) / (1 + u) < 1 := (div_lt_one h2).2 (by linarith)
      have h4 : (u : ℝ) / (1 + u) / (1 - (u : ℝ) / (1 + u)) = u := by
        field_simp
        ring
      simp only [Stage.fromTime, if_pos h3, h4, Real.toNNReal_coe]
    rw [hpath, N7_3Fin.trace_join hab] at hu
    rcases hu with hu | ⟨y, hy, hyu⟩
    · rw [htr] at hu
      obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hu
      have := hP.inj (hlt v hv.2) hul (OnePoint.coe_injective e)
      exact absurd (this ▸ hv.2) (not_le.2 htu')
    · refine ⟨y, hy, fun e => ?_⟩
      have e' : (pt (a.η u) : Sph) = pt (a.η t) := by
        rw [← hyu, e]
        exact hfin
      exact htu'.ne' (hP.inj hul htl (OnePoint.coe_injective e'))
  obtain ⟨θ, h0, h1, hpa, hpb⟩ := join_parts' hab ha hb'
  have hL : 0 < N1_1.Lc (s.join b) := by
    rw [← hpath]
    exact Lc_pos hg (bot_le.trans_lt htl)
  have h := after_part hL (τ := θ) ⟨h0, h1⟩
  rw [hpa, hpb] at h
  rw [hpath]
  exact h

/-! ### The disintegration -/

theorem wd_inj {w : Word} {s s' : StageMarkov.St w.left.length w.right.length}
    (h : wd w s = wd w s') : s = s' := by
  have h1 := congrArg Word.left h
  have h2 := congrArg Word.right h
  have g1 := List.ofFn_injective h1
  have g2 := List.ofFn_injective h2
  exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun g1 i))
    (funext fun j => congrArg Prod.fst (congrFun g2 j))

/-- **The restart at a prefix stop, for every ready word.** -/
theorem prefix_core {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) {S : PrefixStop}
    (hS : S.Valid) (h0 : c0 ∉ S.hits) {Q : Curve → Prop}
    (hQ : ∀ᵐ a ∂stageLaw k w, Facts w a → Rat w a → a ∈ ES S → Q (S.cut a.path)) :
    ∃ L : Kernel Curve Curve, IsFiniteKernel L ∧
      ((chordal k w).restrict S.live).map (fun c => (S.cut c, S.tail c)) =
        (((chordal k w).restrict S.live).map S.cut) ⊗ₘ L ∧
      (∀ᵐ y ∂(((chordal k w).restrict S.live).map S.cut),
        L y = chordIn (segChart y) k (segWord w y) ∧ Q y) ∧
      AEMeasurable S.tail ((chordal k w).restrict S.live) := by
  have hk0 : 0 < k := hk.1
  have hwo : w.ordered := hw.1
  haveI := IGBlueprint.Lib.StageLaw.isProbabilityMeasure_chordal hk0 hwo
  haveI := isProbabilityMeasure_stageLaw' hk0 hwo
  haveI : Nonempty Curve := ⟨c0⟩
  set μ := stageLaw k w with hμ
  have hGd := ae_Gd hk0 hwo
  set pM : Stage → Curve := fun a => Curve.ofRaw (PathMeasurable.raw a) with hpM
  have hpm : Measurable pM := PathMeasurable.measurable_path'
  have hpath : ∀ᵐ a ∂μ, a.path = pM a := by
    filter_upwards [hGd] with a ha
    exact Gd.path ha
  have hlive := measurableSet_live hS
  set E := ES S with hE_def
  have hE : MeasurableSet E := measurableSet_ES hS
  set T := Tm S with hT_def
  have hT : Measurable T := measurable_Tm hS
  have hres : (chordal k w).restrict S.live = (μ.restrict E).map pM := by
    have e1 : chordal k w = μ.map pM := Measure.map_congr hpath
    rw [e1, Measure.restrict_map hpm hlive]
    congr 1
    refine Measure.restrict_congr_set ?_
    filter_upwards [hpath, hGd] with a h1 h2
    change (pM a ∈ S.live) = (a ∈ E)
    rw [← h1]
    exact propext (live_iff_ES hS h0 h2)
  -- the tail, as a measurable function of the curve
  set G : Curve → Curve := fun c => c.part (N1_1.Lc (S.cut c) / N1_1.Lc c) 1 with hG_def
  have hGm : Measurable G :=
    N17_2Step.measurable_part ((N1_1.measurable_Lc.comp hS.2.1).div N1_1.measurable_Lc)
      measurable_const
  set π' : Stage → Curve × Curve := fun a => (cutM S a, rpathAt w T a) with hπ_def
  have hπ : Measurable π' := (measurable_cutM hS).prodMk (measurable_rpathAt w hT)
  set ψ : Curve × Curve → Curve := fun x => x.2.map (segChart x.1) with hψ_def
  -- what holds along the alive cut
  have hcut : ∀ᵐ a ∂μ, a ∈ E → Facts w a ∧ cutM S a = a.segment (T a) ∧
      a.reword w (T a) = segWord w (cutM S a) ∧ G (pM a) = S.tail a.path ∧
      G (pM a) = ψ (π' a) := by
    filter_upwards [ae_stage hk hw, ae_rat hk0 hwo, hGd] with a hF hr ha haE
    have hg := Gd.gst ha
    obtain ⟨htl, hp, hseg, -⟩ := ES_spec hS haE
    have ht : 0 < T a := Tm_pos hS h0 haE
    have hl : 0 < a.life := bot_le.trans_lt htl
    have hpa : a.path = pM a := Gd.path ha
    have hcm : cutM S a = a.segment (T a) := by
      rw [show cutM S a = S.cut a.path by rw [hpa]; rfl]
      exact hseg.symm
    obtain ⟨hrew, hch⟩ := cut_reads hF hr ht htl
    have htail : G (pM a) = S.tail a.path := by
      have hL := Lc_pos hg hl
      have e1 : S.cut a.path = a.path.part 0 (cl a (T a)) := by
        rw [← hseg]
        exact seg_part hg hl _
      have e2 : N1_1.Lc (S.cut a.path) / N1_1.Lc a.path = cl a (T a) := by
        rw [e1, N1_1.Lc_part _ (cl_mem a _), mul_div_assoc, div_self hL.ne', mul_one]
      show (pM a).part (N1_1.Lc (S.cut (pM a)) / N1_1.Lc (pM a)) 1 = a.path.after (S.cut a.path)
      rw [← hpa, e2, e1, after_part hL (cl_mem a _)]
    refine ⟨hF, hcm, by rw [hcm]; exact hrew, htail, ?_⟩
    obtain ⟨h1, h2⟩ := tail_cut hF hg ht htl
    have er : rpathAt w T a = rpath w (T a) a := by
      rw [rpathAt_congr w (T := T) (T' := fun _ => T a) rfl, rpathAt_eq_rpath w _ (Gd.cont ha)]
    show G (pM a) = (rpathAt w T a).map (segChart (cutM S a))
    rw [htail, show S.tail a.path = a.path.after (S.cut a.path) from rfl, ← hseg, er, hcm, h1]
    exact (map_congr_half hch h2).symm
  haveI := N2_3.standardBorelSpace_stageCode
  have hdc := ae_decode_stage hk0 hwo
  have hdcE : ∀ᵐ a ∂μ.restrict E, N2_3.decode (N2_3.code a) = a := ae_restrict_of_ae hdc
  have hfac : ∀ᵐ a ∂μ.restrict E, G (pM a) = ψ (π' a) := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hcut] with a h haE
    exact (h haE).2.2.2.2
  obtain ⟨g, hg, hψg, hφg'⟩ := AeFactor.ae_factor (P := (μ.restrict E).map N2_3.code)
    (hπ.comp N2_3.measurable_decode) ((hGm.comp hpm).comp N2_3.measurable_decode)
    (ψ := ψ) (AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdcE hfac)
  rw [AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdcE hπ] at hψg
  have hφg : ∀ᵐ a ∂μ, a ∈ E → G (pM a) = g (π' a) := by
    rw [← ae_restrict_iff' hE]
    have h1 := ae_of_ae_map N2_3.measurable_code.aemeasurable hφg'
    filter_upwards [h1, hdcE] with a h1 h2
    simp only [Function.comp_apply, h2] at h1
    exact h1
  -- the state at the cut is a function of the cut
  set ψs : Curve → StageMarkov.St w.left.length w.right.length :=
    fun y => Classical.epsilon fun s => wd w s = segWord w y with hψs
  have hfacs : ∀ᵐ a ∂μ.restrict E, cSt w T a = ψs (cutM S a) := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hcut, hGd] with a h ha haE
    have e1 : wd w (stSt w (T a) a) = segWord w (cutM S a) := by
      rw [← reword_eq_wd]
      exact (h haE).2.2.1
    have e2 : wd w (ψs (cutM S a)) = segWord w (cutM S a) :=
      Classical.epsilon_spec (p := fun s => wd w s = segWord w (cutM S a)) ⟨_, e1⟩
    rw [cSt_eq w T (Gd.cont ha)]
    exact wd_inj (e1.trans e2.symm)
  obtain ⟨hs, hhs, hψh, hsh'⟩ := AeFactor.ae_factor (P := (μ.restrict E).map N2_3.code)
    ((measurable_cutM hS).comp N2_3.measurable_decode)
    ((measurable_cSt w hT).comp N2_3.measurable_decode)
    (ψ := ψs) (AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdcE hfacs)
  have hsh : ∀ᵐ a ∂μ, a ∈ E → cSt w T a = hs (cutM S a) := by
    rw [← ae_restrict_iff' hE]
    have h1 := ae_of_ae_map N2_3.measurable_code.aemeasurable hsh'
    filter_upwards [h1, hdcE] with a h1 h2
    simp only [Function.comp_apply, h2] at h1
    exact h1
  -- the kernel
  set K1 : Kernel Curve Curve := ⟨fun y => Kw k w (hs y), (measurable_Kw hk0 w).comp hhs⟩ with hK1
  haveI : IsFiniteKernel K1 := ⟨⟨1, ENNReal.one_lt_top, fun y => Kw_univ_le k w (hs y)⟩⟩
  set L : Kernel Curve Curve := (Kernel.id ×ₖ K1).map g with hL_def
  haveI : IsFiniteKernel L := Kernel.IsFiniteKernel.map _ _
  have hLap : ∀ y, L y = (Kw k w (hs y)).map (fun r => g (y, r)) := by
    intro y
    rw [hL_def, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left]
    rfl
  -- the null sections
  set Nn := toMeasurable ((μ.restrict E).map π') {x | ¬ ψ x = g x} with hNn_def
  have hNnm : MeasurableSet Nn := measurableSet_toMeasurable _ _
  have hNn : ∀ x, ¬ ψ x = g x → x ∈ Nn := fun x hx => subset_toMeasurable _ _ hx
  have hNn0 : μ (π' ⁻¹' Nn ∩ E) = 0 := by
    have h := ae_iff.1 hψg
    rw [← measure_toMeasurable, Measure.map_apply hπ hNnm, Measure.restrict_apply (hπ hNnm)] at h
    exact h
  have hpos : ∀ a ∈ ES S, 0 < Tm S a := fun a ha => Tm_pos hS h0 ha
  have hsecm : ∀ {D : Set (Curve × Curve)}, MeasurableSet D →
      Measurable fun a => rker k w T a (Prod.mk (cutM S a) ⁻¹' D) := by
    intro D hD
    set κ : Kernel Stage Curve := ⟨rker k w T, measurable_rker hk0 w hT⟩ with hκ
    haveI : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun a => rker_univ_le k w T a⟩⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := κ)
      (t := {p : Stage × Curve | (cutM S p.1, p.2) ∈ D})
      ((((measurable_cutM hS).comp measurable_fst).prodMk measurable_snd) hD)
  have hsec : ∀ᵐ a ∂μ, a ∈ E → rker k w T a (Prod.mk (cutM S a) ⁻¹' Nn) = 0 := by
    have hj := joint_ES hk0 hwo hS hpos hNnm
    have hz : μ {a | a ∈ ES S ∧ (cutM S a, rpathAt w (Tm S) a) ∈ Nn} = 0 :=
      measure_mono_null (fun a ha => show a ∈ π' ⁻¹' Nn ∩ E from ⟨ha.2, ha.1⟩) hNn0
    rw [hz, eq_comm, lintegral_eq_zero_iff (hsecm hNnm)] at hj
    rw [← ae_restrict_iff' hE]
    exact hj
  have hre : ∀ᵐ a ∂μ, a ∈ E → chordal k (a.reword w (T a)) = rker k w T a :=
    ae_reword hk0 hwo hT hE fun a ha => ⟨Tm_pos hS h0 ha, (ES_spec hS ha).1⟩
  have hpt : ∀ᵐ a ∂μ, a ∈ E → rker k w T a = Kw k w (hs (cutM S a)) ∧
      L (cutM S a) = chordIn (segChart (cutM S a)) k (segWord w (cutM S a)) ∧ Q (cutM S a) := by
    filter_upwards [hcut, hsh, hsec, hre, hQ, hpath, ae_rat hk0 hwo] with a h hh hz hr hq hpa hrat haE
    obtain ⟨hF, hcm, hrew, -, -⟩ := h haE
    have hk1 : rker k w T a = Kw k w (hs (cutM S a)) := by
      rw [← hh haE]
      rfl
    have hk2 : rker k w T a = chordal k (segWord w (cutM S a)) := by
      rw [← hr haE, hrew]
    refine ⟨hk1, ?_, ?_⟩
    · have hgψ : ∀ᵐ r ∂rker k w T a, g (cutM S a, r) = r.map (segChart (cutM S a)) := by
        have h0' := hz haE
        rw [measure_eq_zero_iff_ae_notMem] at h0'
        filter_upwards [h0'] with r hr'
        by_contra hne
        exact hr' (hNn _ (Ne.symm hne))
      rw [hLap, ← hk1, Measure.map_congr hgψ, hk2]
      rfl
    · have e : cutM S a = S.cut a.path := by rw [hpa]; rfl
      rw [e]
      exact hq hF hrat haE
  have hν : ((chordal k w).restrict S.live).map S.cut = (μ.restrict E).map (cutM S) := by
    rw [hres, Measure.map_map hS.2.1 hpm]
    rfl
  have htailae : (fun c => (S.cut c, S.tail c)) =ᵐ[(chordal k w).restrict S.live]
      fun c => (S.cut c, G c) := by
    rw [hres]
    have hm : MeasurableSet {c : Curve | True} := MeasurableSet.univ
    have h1 : ∀ᵐ a ∂μ.restrict E, S.tail (pM a) = G (pM a) := by
      rw [ae_restrict_iff' hE]
      filter_upwards [hcut, hpath] with a h hpa haE
      rw [← hpa]
      have := (h haE).2.2.2.1
      rw [← hpa] at this
      exact this.symm
    have h2 : ∀ᵐ c ∂(μ.restrict E).map pM, S.tail c = G c := by
      have h3 := AeFactor.ae_map_of_ae (P := (μ.restrict E).map N2_3.code)
        (π := pM ∘ N2_3.decode) (hpm.comp N2_3.measurable_decode) (p := fun c => S.tail c = G c)
        (AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdcE h1)
      rwa [AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdcE hpm] at h3
    filter_upwards [h2] with c hc
    rw [hc]
  refine ⟨L, inferInstance, ?_, ?_, ⟨G, hGm, htailae.mono fun c h => congrArg Prod.snd h⟩⟩
  · have hpair : Measurable fun c => (S.cut c, G c) := hS.2.1.prodMk hGm
    rw [Measure.map_congr htailae, hν]
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, Measure.map_apply hpair (hA.prod hB), hres,
      Measure.map_apply hpm (hpair (hA.prod hB)), Measure.restrict_apply
      (hpm (hpair (hA.prod hB))),
      setLIntegral_map hA (L.measurable_coe hB) (measurable_cutM hS)]
    set D : Set (Curve × Curve) := A ×ˢ univ ∩ g ⁻¹' B with hD_def
    have hD : MeasurableSet D := (hA.prod MeasurableSet.univ).inter (hg hB)
    have e1 : μ ((pM ⁻¹' ((fun c => (S.cut c, G c)) ⁻¹' A ×ˢ B)) ∩ E) =
        μ {a | a ∈ ES S ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} := by
      refine measure_congr ?_
      filter_upwards [hφg] with a h
      refine propext ⟨?_, ?_⟩
      · rintro ⟨h1, haE⟩
        refine ⟨haE, ⟨h1.1, mem_univ _⟩, ?_⟩
        show g (π' a) ∈ B
        rw [← h haE]
        exact h1.2
      · rintro ⟨haE, h1, h2⟩
        refine ⟨⟨h1.1, ?_⟩, haE⟩
        show G (pM a) ∈ B
        rw [h haE]
        exact h2
    rw [e1, joint_ES hk0 hwo hS hpos hD, ← lintegral_indicator (measurable_cutM hS hA)]
    refine lintegral_congr_ae ?_
    change ∀ᵐ a ∂μ.restrict E, rker k w T a (Prod.mk (cutM S a) ⁻¹' D) =
      ((cutM S) ⁻¹' A).indicator (fun a => L (cutM S a) B) a
    rw [ae_restrict_iff' hE]
    filter_upwards [hpt] with a h haE
    by_cases haA : cutM S a ∈ A
    · have e2 : Prod.mk (cutM S a) ⁻¹' D = (fun r => g (cutM S a, r)) ⁻¹' B := by
        ext r
        simp [hD_def, haA]
      rw [indicator_of_mem (show a ∈ (cutM S) ⁻¹' A from haA), e2, (h haE).1, hLap]
      exact (Measure.map_apply (hg.comp measurable_prodMk_left) hB).symm
    · have e2 : Prod.mk (cutM S a) ⁻¹' D = ∅ := by
        ext r
        simp [hD_def, haA]
      rw [indicator_of_notMem (show a ∉ (cutM S) ⁻¹' A from haA), e2, measure_empty]
  · rw [hν]
    have h1 : ∀ᵐ a ∂μ.restrict E, L (cutM S a) =
        chordIn (segChart (cutM S a)) k (segWord w (cutM S a)) ∧ Q (cutM S a) := by
      rw [ae_restrict_iff' hE]
      filter_upwards [hpt] with a h haE
      exact (h haE).2
    have h3 := AeFactor.ae_map_of_ae (P := (μ.restrict E).map N2_3.code)
      (π := cutM S ∘ N2_3.decode) ((measurable_cutM hS).comp N2_3.measurable_decode)
      (p := fun y => L y = chordIn (segChart y) k (segWord w y) ∧ Q y)
      (AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdcE h1)
    rwa [AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdcE (measurable_cutM hS)] at h3

end IGBlueprint.Lib.N11_4Gate
