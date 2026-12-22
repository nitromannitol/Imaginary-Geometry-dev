import IGBlueprint.Lib.N8_4FarCursor
import IGBlueprint.Lib.N8_4FarCoupling
import IGBlueprint.Lib.N8_1_PieceLimit
import IGBlueprint.Lib.N8_1_WalkValue
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N8_1_ValueLimit
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4RootMarks

/-!
# Node 8.4: the limit of one firing with a far mark

If the near stage lives for ever, the far stage follows it far out and lands beyond every near
mark, so the walk is over after it and what is left of the far path is close to the far point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric N7_3Base N7_3Geometry N8_2PassPrem
open IGBlueprint.Lib.N8_1StageAlign N8_2Up N8_2CodeCont N42_1RecordOperations
open IGBlueprint.Lib.N7_4 IGBlueprint.Lib.N7_4.ZipConj

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-- A far word whose far mark lies beyond the marks is a legal word of the pass. -/
theorem good_farRight {k : ℝ} {w : Word} {L c : ℝ} (hg : PassWordOK k .right w)
    (hb : Beyond w L) : PassWordOK k .right (farRight w L c) := by
  refine ⟨ordered_farRight hg.1 (fun q hq => (beyond_right hb q hq).le) (beyond_pos hb),
    fun r hr => ?_⟩
  have h2 := hg.2 r hr
  rw [N8_2Up.cum_eq'] at h2 ⊢
  exact h2

/-- After a near stage that lives for ever, the far walk ends near the near limit. -/
theorem far_done {k : ℝ} (hk : ordinary k) {p : CodedCursor} {q : ℕ → CodedCursor}
    {L B : ℕ → ℝ} (h : Travels k .right p q) (hb : ∀ j, Beyond (q j).2.1 (L j))
    (hL : Tendsto L atTop atTop) (hB : Tendsto B atTop atTop) {a : Stage}
    (ha : FireOK k .right p.2.1 a) (htop : a.life = ⊤) {c : ℕ → Stage}
    (hc : ∀ j, FireOK k .right (farRight (q j).2.1 (L j) (farWeight (q j).2.1)) (c j))
    (hpos : ∀ j, 0 < (c j).life) (hgen : ∀ j, c j ∈ N4_6Gen.Gen)
    (hg8 : ∀ j, c j ∈ N2_8Transfer.G8) (hcut : ∀ j, CutR (B j) (L j) a (c j))
    {φ : Curve → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ x, |φ x| ≤ C) (N : ℕ) :
    Tendsto (fun j => passValue k .right N (arcTest φ) (afterFire (farCur (L j) (q j)) (c j)))
      atTop (𝓝 (passValue k .right N (arcTest φ) (afterFire p a))) := by
  have hf : Measurable (arcTest φ) := measurable_arcTest hφ
  have hfb : ∀ p, |arcTest φ p| ≤ C := fun p => hbd _
  have hV := fun M => PassValueMeas hk .right M hf hC hfb
  have hraw : ∀ s : Stage, s.generated → s.path = Curve.ofRaw (PathMeasurable.raw s) :=
    fun s hs => PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hs)
  have hatr := N4_1.trace_path_subset ha.1
  set X : Curve := p.2.2.2.join (mapCurve p.1 a.path) with hXdef
  set Xs : ℕ → Curve := fun j => (q j).2.2.2.join (mapCurve (q j).1 (c j).path) with hXsdef
  have htarget : passValue k .right N (arcTest φ) (afterFire p a) = φ X := by
    have h1 : afterFire p a = (p.1, p.2.1, true, X) := by
      rw [hXdef, hraw a ha.1]
      unfold afterFire
      simp only [htop, if_true]
    rw [h1, (hV N).2.2.2.1 _ rfl]
    rfl
  have hXt : Tendsto Xs atTop (𝓝 X) :=
    PieceLimit h (tendsto_path_of_cut ha.1 htop (Eventually.of_forall fun j => (hc j).1) hB hL
        (Eventually.of_forall hcut)) hatr (fun n => N4_1.trace_path_subset (hc n).1)
      (stage_path_start_eq_zero ha.1) (fun n => stage_path_start_eq_zero (hc n).1)
  have hpm : pole ∈ closure half := N1_1.pole_mem_closure_half
  have hXfin : X.finish = foldChart p.1 pole := by
    have hm := mapCurve_chart p.1 hatr
    have he := N7_3OnePass.map_ends (continuous_chart p.1).continuousOn hatr
    rw [hXdef, hm, N1_1.join_finish]
    · rw [he.2, StrongMarkov.path_finish' ha.1 htop]
    · rw [he.1, stage_path_start_eq_zero ha.1]
      exact h.tip
  have key : ∀ j, ∃ y : Curve, (Xs j).finish = y.start ∧
      passValue k .right N (arcTest φ) (afterFire (farCur (L j) (q j)) (c j)) =
        φ ((Xs j).join y) ∧
      (y = Curve.const (Xs j).finish ∨ ∀ v ∈ y.trace, ∃ z : N42_1ChartRead.K,
        v = (q j).1 z ∧ (z.1 = pole ∨ ∃ u : ℝ, L j ≤ u ∧ z.1 = realPt u)) := by
    intro j
    have h4 : (afterFire (farCur (L j) (q j)) (c j)).2.2.2 = Xs j := by
      simp only [hXsdef]
      rw [hraw (c j) (hc j).1]
      unfold afterFire farCur
      split_ifs <;> rfl
    by_cases hstop : (c j).life = ⊤ ∨ N = 0
    · refine ⟨Curve.const (Xs j).finish, (N17_2Big.start_const _).symm, ?_, Or.inl rfl⟩
      rw [join_const_finish, ← h4]
      rcases hstop with htopc | hN
      · have hdone : (afterFire (farCur (L j) (q j)) (c j)).2.2.1 = true := by
          unfold afterFire
          rw [if_pos htopc]
        rw [(hV N).2.2.2.1 _ hdone]
        rfl
      · rw [hN, (hV 0).2.2.2.2]
        rfl
    rw [not_or] at hstop
    obtain ⟨hfin, hN⟩ := hstop
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    set T : ℝ≥0 := (c j).life.toNNReal with hTdef
    set w0 : Word := farRight (q j).2.1 (L j) (farWeight (q j).2.1) with hw0def
    have hgood0 : PassWordOK k .right w0 := good_farRight (h.goods j) (hb j)
    have hcl := (hc j).2.2.2.2.2.2.1 T (ENNReal.coe_toNNReal hfin)
    have hlands : Lands (c j) w0 := fun _ => ⟨hcl.2.2.1, hcl.2.2.2.1, hcl.2.2.2.2⟩
    have hdisj : Disjoint (c j).path.realTrace Side.right.opp.ray := by
      rw [Set.disjoint_left]
      intro x hx hr
      exact Set.disjoint_left.1 (hc j).2.2.2.2.1 hx ⟨x, hr, rfl⟩
    have hopp : ∀ r : ℝ, 0 ≤ r → -2 < w0.cum Side.right.opp r := fun r hr =>
      lt_of_lt_of_le (by unfold avoid; linarith [hk.1]) (hgood0.2 r hr)
    have hrec : RecStage (c j) Side.right T :=
      (recStage_of_gen (hgen j) (hg8 j) (hpos j) hdisj hgood0.1 hopp hlands hfin).1
    have hland : L j ≤ land (c j) T := by
      obtain ⟨t, -, -, -, -, hend⟩ := hcut j
      obtain ⟨x, hx, hxe⟩ := hend (lt_top_iff_ne_top.2 hfin)
      rw [Stage.endPoint, if_neg hfin] at hxe
      have h2 : (c j).η T = (x : ℂ) := OnePoint.coe_injective hxe
      unfold land
      rw [h2]
      simpa using hx
    have hz := (hc j).2.2.2.2.2.2.2.1 hfin
    rw [← hTdef] at hz
    set r' : CodedCursor := afterFire (farCur (L j) (q j)) (c j) with hr'def
    set F' : C(N42_1ChartRead.K, Sph) :=
      compCode ((q j).1, N42_1StageChartCode.chartCode (c j) T) with hF'def
    have hr1 : r'.1 = F' := by
      rw [hr'def]
      unfold afterFire farCur
      rw [if_neg hfin]
    have hr2 : r'.2.1 = (c j).reword w0 T := by
      rw [hr'def]
      unfold afterFire farCur
      rw [if_neg hfin]
      exact N42_1WordReads.rewordC_eq (hc j).2.2.2.2.2.2.2.2 T
    have hr3 : r'.2.2.1 = false := by
      rw [hr'def]
      unfold afterFire farCur
      rw [if_neg hfin]
    have hsites : r'.2.1.sites .right ∩ Side.right.ray = ∅ := by
      rw [hr2, Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨β, hx⟩, hxr⟩
      change (x, β) ∈ List.ofFn (fun i => ((c j).toDrive.right w0 i T - (c j).W T, w0.ρR i)) at hx
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 hx
      have hxR : w0.xR i ≤ L j := by
        have hm : w0.right.get i ∈ (q j).2.1.right ++ [(L j, farWeight (q j).2.1)] :=
          List.get_mem w0.right i
        rcases List.mem_append.1 hm with hm | hm
        · exact (beyond_right (hb j) _ hm).le
        · exact (congrArg Prod.fst (List.mem_singleton.1 hm)).le
      have hx0 : x = 0 := by
        have h2 := hcl.2.2.2.2 i
        rw [rightImg_eq_of_land hrec (hxR.trans hland)] at h2
        rw [← (Prod.mk.inj hi).1, h2, sub_self]
      rw [hx0] at hxr
      simp [Side.ray] at hxr
    have hwalk : afterWalk k .right r' =
        (r'.1, r'.2.1, true, r'.2.2.2.join (mapCurve r'.1 (alongRay .right))) := by
      unfold afterWalk
      rw [if_pos hsites]
    have hGmem : ∀ z : N42_1ChartRead.K,
        N42_1StageChartCode.chartCode (c j) T z = (c j).zipChart T z := fun z =>
      N42_1StageChartCode.chartCode_eq (hc j).2.1 (hc j).2.2.1 T hz.1 hz.2.2.1 z
    have hG : ∀ z, N42_1StageChartCode.chartCode (c j) T z ∈ closure half := fun z => by
      rw [hGmem]
      exact hz.2.1 z.2
    have hF' : ∀ (z0 : Sph) (hz0 : z0 ∈ closure half),
        foldChart F' z0 = (q j).1 ⟨(c j).zipChart T z0, hz.2.1 hz0⟩ := by
      intro z0 hz0
      rw [← chart_eq F' ⟨z0, hz0⟩, hF'def, compCode_eq hG]
      exact congrArg _ (Subtype.ext (hGmem ⟨z0, hz0⟩))
    have hasub := alongRay_sub Side.right
    have hymap : mapCurve F' (alongRay .right) = (alongRay .right).map (foldChart F') :=
      mapCurve_chart F' hasub
    refine ⟨mapCurve F' (alongRay .right), ?_, ?_, Or.inr ?_⟩
    · have hcp := hrec.path_ends
      have hcsub := N4_1.trace_path_subset (hc j).1
      have hfm : realPt (land (c j) T) ∈ closure half := by
        rw [← hcp.2.2]
        exact hcsub ⟨1, unitInterval.one_mem, rfl⟩
      have h0m : pt 0 ∈ closure half := by
        rw [← hcp.2.1]
        exact hcsub ⟨0, unitInterval.zero_mem, rfl⟩
      have hys : (mapCurve F' (alongRay .right)).start = (q j).1 ⟨_, hfm⟩ := by
        rw [hymap, (N7_3OnePass.map_ends (continuous_chart F').continuousOn hasub).1,
          N14_1.alongRay_start, hF' _ h0m]
        exact congrArg _ (Subtype.ext hrec.zip_zero)
      have hxs : (Xs j).finish = (q j).1 ⟨_, hfm⟩ := by
        have he := N7_3OnePass.map_ends (continuous_chart (q j).1).continuousOn hcsub
        simp only [hXsdef]
        rw [mapCurve_chart _ hcsub, N1_1.join_finish]
        · rw [he.2, hcp.2.2]
          exact (chart_eq (q j).1 ⟨_, hfm⟩).symm
        · rw [he.1, hcp.2.1]
          exact h.tips j
      rw [hxs, hys]
    · rw [WalkValue hk (by rw [hr2]; exact hcl.1) hr3 (by rw [hr2]; exact hcl.2.2.1) M hf hC hfb,
        hwalk, (hV M).2.2.2.1 _ rfl]
      show φ (r'.2.2.2.join _) = _
      rw [h4, hr1]
    · intro v hv
      rw [hymap, N30_2Trace.trace_map _ (continuous_chart F')] at hv
      obtain ⟨z0, hz0, rfl⟩ := hv
      have hz0c := hasub hz0
      refine ⟨⟨(c j).zipChart T z0, hz.2.1 hz0c⟩, hF' z0 hz0c, ?_⟩
      change (c j).zipChart T z0 = pole ∨ ∃ u : ℝ, L j ≤ u ∧ (c j).zipChart T z0 = realPt u
      rcases alongRay_trace_cases hz0 with h0 | ⟨t, ht, h0⟩
      · rw [h0]
        exact Or.inl hz.2.2.2.2
      · have ht0 : 0 ≤ t := by simpa [Side.sign] using ht
        rcases ht0.lt_or_eq with htp | htz
        · have htr : t ∈ Side.right.ray := by
            show 0 < Side.right.sign * t
            simpa [Side.sign] using htp
          obtain ⟨y, -, hly, hbd', -⟩ := hrec.ray htr
          have hly' : land (c j) T < y := by simpa [Side.sign] using hly
          refine Or.inr ⟨y, hland.trans hly'.le, ?_⟩
          rw [h0, hrec.zip_real t, hbd']
          rfl
        · refine Or.inr ⟨land (c j) T, hland, ?_⟩
          rw [h0, ← htz]
          exact hrec.zip_zero
  choose y hy using key
  have hfinish : Tendsto (fun j => (Xs j).finish) atTop (𝓝 X.finish) :=
    (N17_2Ends.continuous_finish.tendsto X).comp hXt
  have hyt : ∀ ε > 0, ∀ᶠ j in atTop, ∀ v ∈ (y j).trace, sdist X.finish v ≤ ε := by
    intro ε₀ hε₀
    obtain ⟨ε, hε, hεε⟩ : ∃ ε : ℝ, 0 < ε ∧ π / 2 * ε ≤ ε₀ := by
      refine ⟨ε₀ / 2, half_pos hε₀, ?_⟩
      nlinarith [Real.pi_le_four, Real.pi_pos]
    have hev : Continuous fun x : C(N42_1ChartRead.K, Sph) × N42_1ChartRead.K => x.1 x.2 :=
      continuous_eval
    have h0 : p.1 ⟨pole, hpm⟩ = X.finish := by
      rw [hXfin]
      exact chart_eq p.1 ⟨pole, hpm⟩
    have hnear : ∀ᶠ x in 𝓝 ((p.1, ⟨pole, hpm⟩) : C(N42_1ChartRead.K, Sph) × N42_1ChartRead.K),
        dist (x.1 x.2) X.finish < ε := by
      refine (hev.tendsto _).eventually (p := fun v => dist v X.finish < ε) ?_
      rw [h0]
      exact Metric.ball_mem_nhds _ hε
    rw [nhds_prod_eq] at hnear
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hnear
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hpb
    obtain ⟨R, hR⟩ := exists_sdist_pole (half_pos hr)
    have hfe : ∀ᶠ j in atTop, dist (Xs j).finish X.finish < ε :=
      hfinish.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [h.charts.eventually hpa, hL.eventually_ge_atTop R, hfe] with j h1 h2 h3 v hv
    refine (CurveBorel.sdist_le_dist _ _).trans (le_trans ?_ hεε)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [dist_comm]
    rcases (hy j).2.2 with hconst | htr
    · rw [hconst, N7_3Base.curve_trace_const, Set.mem_singleton_iff] at hv
      rw [hv]
      exact h3.le
    · obtain ⟨z, rfl, hz⟩ := htr v hv
      have hzb : pb z := by
        apply hr'
        show dist z.1 pole < r
        rcases hz with hz | ⟨u, hu, hz⟩
        · rw [hz, dist_self]
          exact hr
        · rw [hz]
          refine lt_of_le_of_lt (CurveBorel.dist_le_sdist _ _) ?_
          rw [CurveBorel.sdist_comm]
          have h5 : R ≤ ‖(u : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact h2.trans (hu.trans (le_abs_self u))
          exact lt_of_le_of_lt (hR u h5) (half_lt_self hr)
      exact (hab h1 hzb).le
  have hlim : Tendsto (fun j => φ ((Xs j).join (y j))) atTop (𝓝 (φ X)) :=
    (hφ.tendsto X).comp (tendsto_join_tail hXt (Eventually.of_forall fun j => (hy j).1) hyt)
  rw [htarget]
  exact hlim.congr fun j => (hy j).2.1.symm

end IGBlueprint.Lib.N8_4
