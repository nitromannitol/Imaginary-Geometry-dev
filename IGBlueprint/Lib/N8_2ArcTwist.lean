import IGBlueprint.Lib.N8_2ArcStable
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N30_2Trace

/-!
Card 20a of node 8.2: the steps of the coded pass commute with a change of chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.WindSwap
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode connectX)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

attribute [local irreducible] sampleStage N62_4.activeCode

/-! ### Associativity of the join -/

private theorem concF_low (p q : RawCurve) {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    N1_1J.concF p q t = p (projIcc 0 1 zero_le_one (2 * (t : ℝ))) := by
  unfold N1_1J.concF; rw [if_pos ht]

private theorem concF_high {p q : RawCurve} (h : p 1 = q 0) {t : unitInterval}
    (ht : 1 / 2 ≤ (t : ℝ)) :
    N1_1J.concF p q t = q (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) := by
  unfold N1_1J.concF
  split_ifs with h'
  · have e : (t : ℝ) = 1 / 2 := le_antisymm h' ht
    rw [e, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, N1_1J.proj_one, N1_1J.proj_zero]
    exact h
  · rfl

private theorem conc_apply {p q : RawCurve} (h : p 1 = q 0) (t : unitInterval) :
    N1_1J.conc (p, q) t = N1_1J.concF p q t := by
  unfold N1_1J.conc
  rw [dif_pos h]
  rfl

private theorem conc_zero {p q : RawCurve} (h : p 1 = q 0) : N1_1J.conc (p, q) 0 = p 0 := by
  rw [conc_apply h, concF_low p q (by norm_num)]
  refine congrArg p ?_
  rw [show (2 : ℝ) * ((0 : unitInterval) : ℝ) = 0 by simp, N1_1J.proj_zero]

private theorem conc_one {p q : RawCurve} (h : p 1 = q 0) : N1_1J.conc (p, q) 1 = q 1 := by
  rw [conc_apply h, concF_high h (by norm_num)]
  refine congrArg q ?_
  rw [show (2 : ℝ) * ((1 : unitInterval) : ℝ) - 1 = 1 by norm_num, N1_1J.proj_one]

/-- The join of two raw curves that meet is read by their concatenation. -/
theorem join_ofRaw (p q : RawCurve) (h : p 1 = q 0) :
    (Curve.ofRaw p).join (Curve.ofRaw q) = Curve.ofRaw (N1_1J.conc (p, q)) := by
  set A := Curve.ofRaw p with hAd
  set B := Curve.ofRaw q with hBd
  have hAB : A.finish = B.start := by
    rw [hAd, hBd, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw]; exact h
  rw [WindSwap.join_eq hAB, ← dist_eq_zero, dist_ofRaw]
  refine le_antisymm (le_of_forall_pos_le_add fun ξ hξ => ?_) ?_
  swap
  · rw [← dist_ofRaw]; exact dist_nonneg
  have hA : matchCost A.rep p < ξ := by
    rw [← dist_ofRaw, CurveMeas.ofRaw_rep, ← hAd, dist_self]; exact hξ
  have hB : matchCost B.rep q < ξ := by
    rw [← dist_ofRaw, CurveMeas.ofRaw_rep, ← hBd, dist_self]; exact hξ
  obtain ⟨E0, hE0⟩ := exists_mc_lt hA
  obtain ⟨E1, hE1⟩ := exists_mc_lt hB
  obtain ⟨e, he⟩ := N17_2Glue.exists_iso CurveMeas.halves_data CurveMeas.halves_data
    (fun _ _ _ _ _ => Iff.rfl) (fun i => if i = 0 then E0 else E1)
  rw [zero_add]
  refine (matchCost_le_mc _ _ e).trans (mc_le _ _ _ fun s => ?_)
  show sdist (gj A B s) (N1_1J.conc (p, q) (e s)) ≤ _
  rw [conc_apply h]
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · have hσ : 2 * (s : ℝ) ∈ unitInterval := ⟨by linarith [s.2.1], by linarith⟩
    set σ : unitInterval := ⟨2 * s, hσ⟩
    have h1 := he 0 (by simp) σ s (by simp [CurveMeas.hu, CurveMeas.hv, σ])
    simp only [CurveMeas.hu, CurveMeas.hv, if_pos, zero_add, sub_zero] at h1
    have hE : (E0 σ : ℝ) ∈ unitInterval := (E0 σ).2
    have hes : ((e s : unitInterval) : ℝ) ≤ 1 / 2 := by rw [h1]; linarith [hE.2]
    have hpr : projIcc (0 : ℝ) 1 zero_le_one (2 * ((e s : unitInterval) : ℝ)) = E0 σ := by
      rw [h1, show 2 * (1 / 2 * (E0 σ : ℝ)) = E0 σ by ring]
      exact projIcc_val zero_le_one (E0 σ)
    rw [CurveMeas.gj_low hs, concF_low p q hes, hpr, CurveMeas.run_rep A hσ]
    exact (le_mc _ _ E0 σ).trans hE0.le
  · push_neg at hs
    have hσ : 2 * (s : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [s.2.2]⟩
    set σ : unitInterval := ⟨2 * s - 1, hσ⟩
    have h1 := he 1 (by simp) σ s (by simp [CurveMeas.hu, CurveMeas.hv, σ]; try ring)
    simp only [CurveMeas.hu, CurveMeas.hv, one_ne_zero, if_false] at h1
    have hE : (E1 σ : ℝ) ∈ unitInterval := (E1 σ).2
    have hes : 1 / 2 ≤ ((e s : unitInterval) : ℝ) := by rw [h1]; linarith [hE.1]
    have hpr : projIcc (0 : ℝ) 1 zero_le_one (2 * ((e s : unitInterval) : ℝ) - 1) = E1 σ := by
      rw [h1, show 2 * (1 / 2 + (1 - 1 / 2) * (E1 σ : ℝ)) - 1 = E1 σ by ring]
      exact projIcc_val zero_le_one (E1 σ)
    rw [CurveMeas.gj_high hAB hs.le, concF_high h hes, hpr, CurveMeas.run_rep B hσ]
    exact (le_mc _ _ E1 σ).trans hE1.le

private theorem ofRaw_eq_ofFun (r : RawCurve) :
    Curve.ofRaw r = Curve.ofFun fun t => r (projIcc 0 1 zero_le_one t) :=
  (N1_2.ofFun_eq_ofRaw fun u => by rw [projIcc_val]).symm

/-- The clock change between the two bracketings of three arcs. -/
private def reclock (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 2 * t else if t ≤ 1 / 2 then t + 1 / 4 else t / 2 + 1 / 2

private theorem continuous_reclock : Continuous reclock := by
  unfold reclock
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun t ht => ?_
  · exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun t ht => by rw [ht]; norm_num
  · subst ht; norm_num

private theorem monotone_reclock : Monotone reclock := by
  intro a b hab
  unfold reclock
  split_ifs <;> linarith

private theorem reclock_mem {t : ℝ} (ht : t ∈ unitInterval) : reclock t ∈ unitInterval := by
  obtain ⟨h0, h1⟩ := ht
  unfold reclock
  split_ifs <;> constructor <;> linarith

private theorem conc_assoc (p q r : RawCurve) (h1 : p 1 = q 0) (h2 : q 1 = r 0) :
    Curve.ofRaw (N1_1J.conc (N1_1J.conc (p, q), r)) =
      Curve.ofRaw (N1_1J.conc (p, N1_1J.conc (q, r))) := by
  have h3 : N1_1J.conc (p, q) 1 = r 0 := by rw [conc_one h1]; exact h2
  have h4 : p 1 = N1_1J.conc (q, r) 0 := by rw [conc_zero h2]; exact h1
  set L := N1_1J.conc (N1_1J.conc (p, q), r) with hL
  set R := N1_1J.conc (p, N1_1J.conc (q, r)) with hR
  set F : ℝ → Sph := fun t => R (projIcc 0 1 zero_le_one t) with hF
  have hFc : Continuous F := R.continuous.comp continuous_projIcc
  have hLR : ∀ u : unitInterval, L u = F (reclock u) := by
    intro u
    obtain ⟨u0, u1⟩ := u.2
    set v : unitInterval := ⟨reclock u, reclock_mem u.2⟩ with hv
    have hFv : F (reclock u) = R v := by
      show R (projIcc 0 1 zero_le_one (v : ℝ)) = R v
      rw [projIcc_val]
    rw [hFv, hL, hR, conc_apply h3, conc_apply h4]
    have hval : (v : ℝ) = reclock u := rfl
    by_cases ha : (u : ℝ) ≤ 1 / 4
    · have hv' : (v : ℝ) = 2 * u := by rw [hval]; unfold reclock; rw [if_pos ha]
      have hul : (u : ℝ) ≤ 1 / 2 := by linarith
      have hvl : (v : ℝ) ≤ 1 / 2 := by rw [hv']; linarith
      have m1 : (2 : ℝ) * u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have m2 : (2 : ℝ) * v ∈ Icc (0 : ℝ) 1 := ⟨by rw [hv']; linarith, by rw [hv']; linarith⟩
      rw [concF_low _ _ hul, concF_low _ _ hvl, projIcc_of_mem _ m1, projIcc_of_mem _ m2,
        conc_apply h1, concF_low p q (show ((⟨2 * u, m1⟩ : unitInterval) : ℝ) ≤ 1 / 2 by
          show 2 * (u : ℝ) ≤ 1 / 2
          linarith)]
      refine congrArg p ?_
      rw [show (2 : ℝ) * ((⟨2 * u, m1⟩ : unitInterval) : ℝ) = 2 * v by
        show 2 * (2 * (u : ℝ)) = 2 * (v : ℝ)
        rw [hv'], projIcc_of_mem _ m2]
    · by_cases hb : (u : ℝ) ≤ 1 / 2
      · have hv' : (v : ℝ) = u + 1 / 4 := by
          rw [hval]; unfold reclock; rw [if_neg ha, if_pos hb]
        have hvh : 1 / 2 ≤ (v : ℝ) := by rw [hv']; linarith
        have m1 : (2 : ℝ) * u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have m2 : (2 : ℝ) * v - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by rw [hv']; linarith⟩
        rw [concF_low _ _ hb, concF_high h4 hvh, projIcc_of_mem _ m1, projIcc_of_mem _ m2,
          conc_apply h1, conc_apply h2,
          concF_high h1 (show 1 / 2 ≤ ((⟨2 * u, m1⟩ : unitInterval) : ℝ) by
            show 1 / 2 ≤ 2 * (u : ℝ)
            linarith),
          concF_low q r (show ((⟨2 * v - 1, m2⟩ : unitInterval) : ℝ) ≤ 1 / 2 by
            show 2 * (v : ℝ) - 1 ≤ 1 / 2
            rw [hv']; linarith)]
        refine congrArg q (congrArg (projIcc (0 : ℝ) 1 zero_le_one) ?_)
        show 2 * (2 * (u : ℝ)) - 1 = 2 * (2 * (v : ℝ) - 1)
        rw [hv']; ring
      · push_neg at hb
        have hv' : (v : ℝ) = u / 2 + 1 / 2 := by
          rw [hval]; unfold reclock
          rw [if_neg ha, if_neg (not_le.2 hb)]
        have hvh : 1 / 2 ≤ (v : ℝ) := by rw [hv']; linarith
        have m1 : (2 : ℝ) * u - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have m2 : (2 : ℝ) * v - 1 ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith, by rw [hv']; linarith⟩
        rw [concF_high h3 hb.le, concF_high h4 hvh, projIcc_of_mem _ m1, projIcc_of_mem _ m2,
          conc_apply h2, concF_high h2 (show 1 / 2 ≤ ((⟨2 * v - 1, m2⟩ : unitInterval) : ℝ) by
            show 1 / 2 ≤ 2 * (v : ℝ) - 1
            rw [hv']; linarith)]
        refine congrArg r ?_
        rw [show (2 : ℝ) * ((⟨2 * v - 1, m2⟩ : unitInterval) : ℝ) - 1 = 2 * u - 1 by
          show 2 * (2 * (v : ℝ) - 1) - 1 = 2 * u - 1
          rw [hv']; ring, projIcc_of_mem _ m1]
  rw [ofRaw_eq_ofFun R]
  have e := N5_2.ofFun_comp (F := F) hFc.continuousOn (φ := reclock)
    (fun u hu => reclock_mem hu) continuous_reclock.continuousOn
    (monotone_reclock.monotoneOn _) (by norm_num [reclock]) (by norm_num [reclock])
  rw [← e]
  exact (N1_2.ofFun_eq_ofRaw fun u => hLR u).symm

/-- The join of arcs that meet is associative. -/
theorem join_assoc {a b c : Curve} (hab : a.finish = b.start) (hbc : b.finish = c.start) :
    (a.join b).join c = a.join (b.join c) := by
  have h1 : a.rep 1 = b.rep 0 := by
    rw [N7_1C.rep_one, N7_1C.rep_zero]; exact hab
  have h2 : b.rep 1 = c.rep 0 := by
    rw [N7_1C.rep_one, N7_1C.rep_zero]; exact hbc
  have h3 : N1_1J.conc (a.rep, b.rep) 1 = c.rep 0 := by rw [conc_one h1]; exact h2
  have h4 : a.rep 1 = N1_1J.conc (b.rep, c.rep) 0 := by rw [conc_zero h2]; exact h1
  have e1 : a.join b = Curve.ofRaw (N1_1J.conc (a.rep, b.rep)) := by
    rw [← join_ofRaw _ _ h1, CurveMeas.ofRaw_rep, CurveMeas.ofRaw_rep]
  have e2 : b.join c = Curve.ofRaw (N1_1J.conc (b.rep, c.rep)) := by
    rw [← join_ofRaw _ _ h2, CurveMeas.ofRaw_rep, CurveMeas.ofRaw_rep]
  have e3 : (a.join b).join c = Curve.ofRaw (N1_1J.conc (N1_1J.conc (a.rep, b.rep), c.rep)) := by
    rw [e1, ← join_ofRaw _ _ h3, CurveMeas.ofRaw_rep]
  have e4 : a.join (b.join c) = Curve.ofRaw (N1_1J.conc (a.rep, N1_1J.conc (b.rep, c.rep))) := by
    rw [e2, ← join_ofRaw _ _ h4, CurveMeas.ofRaw_rep]
  rw [e3, e4]
  exact conc_assoc _ _ _ h1 h2

/-! ### The change of chart -/

/-- The cursor at the start of a pass. -/
def startCur (w : Word) : CodedCursor := (idCode, w, false, Curve.const (pt 0))

/-- The cursor seen through the chart `G`, after the arc `p`. -/
def twist (G : C(K, Sph)) (p : Curve) (c : CodedCursor) : CodedCursor :=
  (compCode (G, c.1), c.2.1, c.2.2.1, p.join (mapCurve G c.2.2.2))

/-- The stage sampled by the next step is a generated trace whose end chart stays in the half
plane. -/
def StepOK (k : ℝ) (st : CodedCursor × HField) : Prop :=
  st.1.2.2.1 = false → st.1.2.1.ready →
    (sampleStage (k, st.1.2.1, st.2)).generated ∧
      ((sampleStage (k, st.1.2.1, st.2)).life ≠ ⊤ → ∀ z : K,
        N42_1StageChartCode.chartCode (sampleStage (k, st.1.2.1, st.2))
          (sampleStage (k, st.1.2.1, st.2)).life.toNNReal z ∈ closure half)

private theorem compCode_assoc {G F E : C(K, Sph)} (hF : ∀ z : K, F z ∈ closure half)
    (hE : ∀ z : K, E z ∈ closure half) :
    compCode (compCode (G, F), E) = compCode (G, compCode (F, E)) := by
  have hFE : ∀ z : K, compCode (F, E) z ∈ closure half := fun z => by
    rw [N42_1RecordOperations.compCode_eq hE]; exact hF _
  refine ContinuousMap.ext fun z => ?_
  rw [N42_1RecordOperations.compCode_eq hE, N42_1RecordOperations.compCode_eq hFE]
  have h2 : compCode (F, E) z = F ⟨E z, hE z⟩ := N42_1RecordOperations.compCode_eq hE z
  by_cases hG : ∀ z : K, F z ∈ closure half
  · rw [N42_1RecordOperations.compCode_eq hF]
    exact congrArg G (Subtype.ext h2.symm)
  · exact absurd hF hG

private theorem mapCurve_comp {G F : C(K, Sph)} (hF : ∀ z : K, F z ∈ closure half) {d : Curve}
    (hd : d.trace ⊆ closure half) :
    mapCurve (compCode (G, F)) d = mapCurve G (mapCurve F d) := by
  have hcF := N8_2CodeCont.continuous_foldChart F
  have hcG := N8_2CodeCont.continuous_foldChart G
  have hsub : (d.map (N8_2CodeCont.foldChart F)).trace ⊆ closure half := by
    rw [N30_2Trace.trace_map d hcF]
    rintro _ ⟨z, hz, rfl⟩
    rw [foldChart_apply F z (hd hz)]
    exact hF _
  have e : mapCurve (compCode (G, F)) d =
      d.map (N8_2CodeCont.foldChart G ∘ N8_2CodeCont.foldChart F) := by
    refine N42_1RecordOperations.mapCurve_eq (hcG.comp hcF).continuousOn (fun z => ?_) hd
    rw [N42_1RecordOperations.compCode_eq hF, Function.comp_apply, foldChart_apply F z z.2,
      foldChart_apply G (F z) (hF z)]
  rw [e, N8_2CodeCont.mapCurve_eq_foldChart F hd, N8_2CodeCont.mapCurve_eq_foldChart G hsub]
  exact (N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ
    (subset_univ _) hcF.continuousOn (mapsTo_univ _ _) hcG.continuousOn).symm

/-- The past arc and the new piece seen through the chart. -/
private theorem past_twist {G F F' : C(K, Sph)} (hF : ∀ z : K, F z ∈ closure half)
    (hF' : F = F') {p q d : Curve} (hpf : p.finish = N8_2CodeCont.foldChart G (pt 0))
    (hq : q.start = pt 0) (hqt : q.trace ⊆ closure half)
    (hqf : q.finish = N8_2CodeCont.foldChart F (pt 0)) (hd : d.start = pt 0)
    (hdt : d.trace ⊆ closure half) :
    p.join (mapCurve G (q.join (mapCurve F d))) =
      (p.join (mapCurve G q)).join (mapCurve (compCode (G, F)) d) := by
  have hcF := N8_2CodeCont.continuous_foldChart F
  have hcG := N8_2CodeCont.continuous_foldChart G
  have hXt : (mapCurve F d).trace ⊆ closure half := by
    rw [N8_2CodeCont.mapCurve_eq_foldChart F hdt, N30_2Trace.trace_map d hcF]
    rintro _ ⟨z, hz, rfl⟩
    rw [foldChart_apply F z (hdt hz)]
    exact hF _
  have hXs : (mapCurve F d).start = N8_2CodeCont.foldChart F (pt 0) := by
    rw [N8_2CodeCont.mapCurve_eq_foldChart F hdt, N6_3OpeningSegment.map_start hcF, hd]
  have hm : q.finish = (mapCurve F d).start := by rw [hqf, hXs]
  have hjt : (q.join (mapCurve F d)).trace ⊆ closure half := by
    rw [N42_1JoinGeometry.trace_join hm]; exact union_subset hqt hXt
  have hjoin : mapCurve G (q.join (mapCurve F d)) =
      (mapCurve G q).join (mapCurve G (mapCurve F d)) := by
    rw [N8_2CodeCont.mapCurve_eq_foldChart G hjt, N8_2CodeCont.mapCurve_eq_foldChart G hqt,
      N8_2CodeCont.mapCurve_eq_foldChart G hXt]
    exact N7_4.map_join_eq (K := univ) isCompact_univ (subset_univ _) (subset_univ _)
      hcG.continuousOn hm
  have h1 : p.finish = (mapCurve G q).start := by
    rw [N8_2CodeCont.mapCurve_eq_foldChart G hqt, N6_3OpeningSegment.map_start hcG, hq, hpf]
  have h2 : (mapCurve G q).finish = (mapCurve G (mapCurve F d)).start := by
    rw [N8_2CodeCont.mapCurve_eq_foldChart G hqt, N8_2CodeCont.mapCurve_eq_foldChart G hXt,
      N6_3PieceCoupling.map_finish q hcG, N6_3OpeningSegment.map_start hcG, hm]
  rw [hjoin, ← join_assoc h1 h2, mapCurve_comp hF hdt]

/-- One step commutes with the change of chart. -/
private theorem step_twist (k : ℝ) (s : Side) (G : C(K, Sph)) (p : Curve)
    (hpf : p.finish = N8_2CodeCont.foldChart G (pt 0)) (c : CodedCursor) (h : HField)
    (hI : Inv c) (hO : StepOK k (c, h)) :
    stepCode k s (twist G p c, h) =
      (twist G p (stepCode k s (c, h)).1, (stepCode k s (c, h)).2) := by
  obtain ⟨F, w, done, q⟩ := c
  obtain ⟨hq, hqt, hrun⟩ := hI
  by_cases hdone : done = true
  · subst hdone
    have h1 : stepCode k s (twist G p (F, w, true, q), h) = (twist G p (F, w, true, q), h) :=
      iterate_done k s 1 (twist G p (F, w, true, q), h) rfl
    have h2 : stepCode k s ((F, w, true, q), h) = ((F, w, true, q), h) :=
      iterate_done k s 1 ((F, w, true, q), h) rfl
    rw [h1, h2]
  have hd0 : done = false := by simpa using hdone
  subst hd0
  obtain ⟨hF, hqf⟩ := hrun rfl
  dsimp only at hq hqt hF hqf
  by_cases hr : w.ready
  · obtain ⟨hgen, hchart⟩ := hO rfl hr
    dsimp only at hgen hchart
    obtain ⟨hP, hP0, hPt⟩ := path_piece hgen
    set a := sampleStage (k, w, h) with ha
    have hds : (Curve.ofRaw (PathMeasurable.raw a)).start = pt 0 := by rw [hP]; exact hP0
    have hdt : (Curve.ofRaw (PathMeasurable.raw a)).trace ⊆ closure half := by rw [hP]; exact hPt
    have hpast := past_twist (G := G) hF rfl (p := p) hpf hq hqt hqf hds hdt
    unfold stepCode twist
    simp only [Bool.false_eq_true, if_false, if_pos hr, ← ha]
    by_cases htop : a.life = ⊤
    · simp only [if_pos htop, ← hpast]
    · simp only [if_neg htop, compCode_assoc hF (hchart htop), ← hpast]
  · by_cases hE : w.sites s ∩ s.ray = ∅
    · obtain ⟨hds, hdt⟩ := ray_piece s
      have hpast := past_twist (G := G) hF rfl (p := p) hpf hq hqt hqf hds hdt
      unfold stepCode twist
      simp only [Bool.false_eq_true, if_false, if_neg hr, if_pos hE, ← hpast]
    · obtain ⟨hds, -, hdt⟩ := line_piece (connectX s w)
      have hpast := past_twist (G := G) hF rfl (p := p) hpf hq hqt hqf hds hdt
      unfold stepCode twist
      simp only [Bool.false_eq_true, if_false, if_neg hr, if_neg hE, ← hpast,
        compCode_assoc hF (N42_1RecordOperations.translateCode_maps (connectX s w))]

/-- **Card 20a.** The steps of the pass commute with a change of chart. -/
theorem twist_iterate (k : ℝ) (s : Side) (G : C(K, Sph)) (p : Curve)
    (hpf : p.finish = N8_2CodeCont.foldChart G (pt 0)) (c : CodedCursor) (h : HField) (N : ℕ)
    (hI : ∀ n ≤ N, Inv ((stepCode k s)^[n] (c, h)).1)
    (hO : ∀ n < N, StepOK k ((stepCode k s)^[n] (c, h))) :
    (stepCode k s)^[N] (twist G p c, h) =
      (twist G p ((stepCode k s)^[N] (c, h)).1, ((stepCode k s)^[N] (c, h)).2) := by
  induction N generalizing c h with
  | zero => rfl
  | succ N ih =>
    have h1 := step_twist k s G p hpf c h (hI 0 (Nat.zero_le _)) (hO 0 (Nat.succ_pos _))
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1]
    refine ih (stepCode k s (c, h)).1 (stepCode k s (c, h)).2 (fun n hn => ?_) fun n hn => ?_
    · have := hI (n + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    · have := hO (n + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this

end IGBlueprint.Lib.N8_2Arc
