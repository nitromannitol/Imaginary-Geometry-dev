import IGBlueprint.Lib.N8_2ArcShift
import IGBlueprint.Lib.N8_2CodeCont
import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N6_4IntMatch
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.CurveBorel

/-!
# The path splits at the cut (node 8.2)

If the second stage is the first one run from time `t` on, then the first path is its
initial segment joined to the second path mapped by the chart at time `t`.
-/

noncomputable section

namespace IGBlueprint.Lib.N8_2Arc

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6PrefixGeom
open IGBlueprint.Lib.N4_5ZF (raw_par par)
open IGBlueprint.Lib.N42_1ChartRead

/-- A join is recovered from its pieces as soon as the second piece is not constant. -/
theorem join_parts_of_ne {a b : Curve} (hab : a.finish = b.start)
    (ha : ∃ x ∈ unitInterval, a.run x ≠ a.run 0) (hb : ∃ y ∈ unitInterval, b.run y ≠ b.start) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (Curve.join a b).part 0 θ = a ∧ (Curve.join a b).part θ 1 = b := by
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
  have hFb : ∀ y ∈ unitInterval, F ((1 + y) / 2) = b.run y := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [show (1 : ℝ) + 0 = 1 by ring, hFh, hab]
      rfl
    · have hpos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      show (if (1 + y) / 2 ≤ 1 / 2 then _ else b.run (2 * ((1 + y) / 2) - 1)) = b.run y
      rw [if_neg (by linarith)]
      congr 1
      ring
  obtain ⟨x, hx, hxa⟩ := ha
  let xh : unitInterval := ⟨x / 2, by linarith [hx.1], by linarith [hx.2]⟩
  have hRx : R xh ≠ R 0 := by
    rw [hR, hR]
    show F (x / 2) ≠ F 0
    rw [hFa x hx, hF0]
    exact hxa
  have hL : 0 < Curve.clock R 1 := N6_3.clock_pos_of_ne hRx
  set θ := N4_3Rep.Phi R half with hθdef
  have hθ0 : 0 < (θ : ℝ) := by
    by_contra hneg
    have hθz : θ = 0 := Subtype.ext (le_antisymm (not_lt.1 hneg) θ.2.1)
    have hle : N4_3Rep.Phi R xh ≤ θ := N4_3Rep.Phi_mono R (show (x / 2 : ℝ) ≤ 1 / 2 by linarith [hx.2])
    have hz : N4_3Rep.Phi R xh = N4_3Rep.Phi R 0 := by
      rw [N4_3Rep.Phi_zero R hL]
      exact le_antisymm (hθz ▸ hle) (N4_3Rep.Phi R xh).2.1
    exact hRx (N4_3Rep.eq_of_Phi_eq R hL hz)
  have hθ1 : (θ : ℝ) < 1 := by
    by_contra hneg
    have hθo : θ = 1 := Subtype.ext (le_antisymm θ.2.2 (not_lt.1 hneg))
    obtain ⟨y, hy, hyb⟩ := hb
    let yh : unitInterval := ⟨(1 + y) / 2, by linarith [hy.1], by linarith [hy.2]⟩
    have h1 : N4_3Rep.Phi R half ≤ N4_3Rep.Phi R yh :=
      N4_3Rep.Phi_mono R (show (1 / 2 : ℝ) ≤ (1 + y) / 2 by linarith [hy.1])
    have hz : N4_3Rep.Phi R yh = N4_3Rep.Phi R half := by
      refine le_antisymm ?_ h1
      rw [← hθdef, hθo]
      exact (N4_3Rep.Phi R yh).2.2
    have := N4_3Rep.eq_of_Phi_eq R hL hz
    rw [hR, hR] at this
    have e1 : F half = F (1 / 2) := rfl
    have e2 : F yh = F ((1 + y) / 2) := rfl
    rw [e1, e2, hFh, hFb y hy, hab] at this
    exact hyb this
  refine ⟨θ, hθ0, hθ1, ?_, ?_⟩
  · rw [N1_1J.join_eq, N1_1J.part0_Phi hF hL half hθ0]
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
      rw [show (1 : ℝ) / 2 + (1 - 1 / 2) * y = (1 + y) / 2 by ring, hFb y hy]
    rw [e]
    exact N1_2.ofFun_run (N4_3Rep.hasRep b)

/-- The cut and its tail join back to the curve when the tail is not constant. -/
theorem join_part_of_ne (c : Curve) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hL : 0 < N1_1.Lc c)
    (h1 : ∃ y ∈ unitInterval, (c.part τ 1).run y ≠ (c.part τ 1).start) :
    Curve.join (c.part 0 τ) (c.part τ 1) = c := by
  have hτI : τ ∈ unitInterval := ⟨hτ.1.le, hτ.2.le⟩
  set a := c.part 0 τ with hadef
  set b := c.part τ 1 with hbdef
  have hab : a.finish = b.start := by rw [N1_1J.part_finish, N1_1J.part_start]
  have ha : ∃ x ∈ unitInterval, a.run x ≠ a.run 0 := by
    by_contra hcon
    push Not at hcon
    have hconst : ∀ u : unitInterval, u ≤ 1 → a.rep u = a.rep 0 := fun u _ => by
      rw [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
      exact hcon u u.2
    have hz : N1_1.Lc a = 0 := N6_2.clock_eq_zero_of_const hconst
    rw [hadef, N1_1.Lc_part c hτI] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact hτ.1.ne' h
    · exact hL.ne' h
  obtain ⟨θ, hθ0, hθ1, hpa, hpb⟩ := join_parts_of_ne hab ha h1
  have hle : (Curve.join a b).fd c ≤ 0 := by
    refine N17_2Glue.fd_le_of_pieces (A := {0, 1}) (u := N1_1J.u2 θ) (v := N1_1J.v2 θ)
      (u' := N1_1J.u2 τ) (v' := N1_1J.v2 τ) (N1_1J.data2 hθ0 hθ1) (N1_1J.data2 hτ.1 hτ.2)
      (fun i hi j hj hij => ?_) fun i hi => ?_
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · simp [N1_1J.u2, N1_1J.v2]
      · simp [N1_1J.u2, N1_1J.v2]
      · exact absurd rfl hij
    · rcases hi with rfl | rfl
      · simp only [N1_1J.u2, N1_1J.v2, if_true]
        rw [hpa, N1_1J.fd_self]
      · simp only [N1_1J.u2, N1_1J.v2, one_ne_zero, ↓reduceIte]
        rw [hpb, N1_1J.fd_self]
  have hd : dist (Curve.join a b) c = 0 := le_antisymm (by rw [CurveBorel.dist_eq_fd]; exact hle) dist_nonneg
  exact dist_eq_zero.1 hd

/-- **The geometry of a stage cut at time `t`.** -/
theorem split_at_shift {nL nR : ℕ} {a a' : Stage} {t : ℝ≥0} (ha : a ∈ N4_6Gen.Gen)
    (hS : Shifted nL nR a t a') :
    a.generated ∧ a'.generated ∧ a'.life = a.life - t ∧
      (∀ z : K, N42_1StageChartCode.chartCode a t z ∈ closure half) ∧
      (a.segment t).start = pt 0 ∧ (a.segment t).trace ⊆ closure half ∧
      (a.segment t).finish = N8_2CodeCont.foldChart (N42_1StageChartCode.chartCode a t) (pt 0) ∧
      a.path = (a.segment t).join
        (N42_1RecordOperations.mapCurve (N42_1StageChartCode.chartCode a t) a'.path) := by
  have hg : a.generated := N4_6Gen.generated_of_mem ha
  have hW : Continuous a.W := ha.1.1.1
  have h0 : a.W 0 = 0 := ha.1.2.1
  have hg' : a'.generated := N4_6Gen.generated_of_mem hS.gen
  have hW' : Continuous a'.W := hS.gen.1.1.1
  have h0' : a'.W 0 = 0 := hS.gen.1.2.1
  have ht0 := hS.pos
  have htL := hS.lt
  have hal : 0 < a.life := zero_le.trans_lt htL
  have hz := N4_6PostPhys.zipChart_geom hg hW h0 ht0 htL
  set G := N42_1StageChartCode.chartCode a t with hG
  set f := a.zipChart t with hf
  have hGf : ∀ z : K, G z = f z := fun z =>
    N42_1StageChartCode.chartCode_eq hW h0 t hz.1 hz.2.2.1 z
  have hcl : ∀ s : ℝ≥0, pt (a.η s) ∈ closure half := fun s => by
    rw [← raw_par hg]
    refine N3_2.trace_raw hg ?_
    rw [N4_7Dim.trace_ofRaw]
    exact mem_range_self _
  have h0cl : pt (0 : ℂ) ∈ closure half := N1_1.pt_mem_cl (by simp)
  have hL := clock_raw_pos_alive hg hW h0 hal
  have hseg := segment_eq_part_alive hg hL t
  have hfin : (a.segment t).finish = pt (a.η t) := N6_4.segment_finish hg hW h0 hal t
  have hev : N8_2CodeCont.foldChart G (pt 0) = pt (a.η t) := by
    show N42_1ChartRead.eval G (N6_3Inv.foldS (pt 0)) = _
    have e : N6_3Inv.foldS (pt 0) = pt 0 := N8_2CodeCont.foldS_eqOn h0cl
    rw [e, N42_1ChartRead.eval, dif_pos h0cl, hGf]
    exact hz.2.2.2
  refine ⟨hg, hg', hS.life, fun z => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGf]; exact hz.2.1 z.2
  · rw [hseg, N1_1J.part_start]
    exact (N4_3Start.path_start hg).trans (by simp [realPt])
  · rw [trace_segment_generated hg]
    rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩
    exact hcl s
  · rw [hfin, hev]
  · have hd : a'.path.trace ⊆ closure half := by
      rw [path_eq_raw (good_of_generated hg')]
      exact N3_2.trace_raw hg'
    have hfut : a.future t = a'.path.map f :=
      N4_6FutureMap.future_eq_map hg hg' hW hW' h0 h0' ht0 htL hS.life fun s _ => hS.drive s
    rw [N42_1RecordOperations.mapCurve_eq hz.1 hGf hd, ← hfut]
    have hcI : cl a t ∈ unitInterval := cl_mem a t
    have hLc : 0 < N1_1.Lc a.path := by
      rw [path_eq_raw (good_of_generated hg)]
      show 0 < Curve.clock (Curve.ofRaw (raw a)).rep 1
      have e := N4_3Rep.clock_q_Phi (raw a) hL 1
      rw [N4_3Rep.Phi_one (raw a) hL] at e
      rw [N6_3.rep_ofRaw (raw a) hL, e]
      exact hL
    have haft : a.future t = a.path.part (cl a t) 1 := by
      show a.path.after (a.segment t) = _
      rw [hseg]
      exact N1_1.after_part a.path hcI hLc
    -- the future is not constant
    have hne : ∃ y ∈ unitInterval, (a.future t).run y ≠ (a.future t).start := by
      have hl' : 0 < a'.life := by rw [hS.life]; exact tsub_pos_of_lt htL
      obtain ⟨q, hq0, hqL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl'
      obtain ⟨s, hs, hH⟩ := N4_6LiftDense.exists_interior_between hg' hW' h0'
        (ENNReal.coe_pos.1 hq0) hqL
      obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, -⟩ := N4_6Zip.exists_global_prefix hg hW h0 htL
      have hneq : f (pt (a'.η s)) ≠ f (pt 0) := by
        intro h
        have h' := N4_6Zip.zipChart_unique_interior ht0 hγ hV hV0 hr hVE
          (show pt (a'.η s) ∈ half from ⟨_, hH, rfl⟩) h0cl h.symm
        have e0 := OnePoint.coe_injective h'
        rw [← e0] at hH
        simpa [H, QuantumZipper.H] using hH
      have hbr (u : unitInterval) : raw a' u ∈ closure half := N3_2.trace_raw hg' (by
        rw [N4_7Dim.trace_ofRaw]; exact mem_range_self u)
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have htr : (a.future t).trace = range (N17_2Chart.comp f (raw a') hz.1 hbr) := by
        rw [hfut, path_eq_raw (good_of_generated hg'), N17_2Chart.map_ofRaw hK hbr hz.1,
          N4_7Dim.trace_ofRaw]
      have h1 : f (pt (a'.η s)) ∈ (a.future t).trace := by
        rw [htr]
        refine ⟨par s, ?_⟩
        show f (raw a' (par s)) = _
        rw [raw_par hg']
      have h2 : f (pt 0) ∈ (a.future t).trace := by
        rw [htr]
        refine ⟨0, ?_⟩
        show f (raw a' 0) = _
        have e : par 0 = 0 := Subtype.ext (by simp [par])
        rw [← e, raw_par hg', hg'.1.1]
      by_contra hcon
      push Not at hcon
      have hconst : ∀ x ∈ (a.future t).trace, x = (a.future t).start := by
        rintro _ ⟨y, hy, rfl⟩
        exact hcon y hy
      exact hneq ((hconst _ h1).trans (hconst _ h2).symm)
    have hseg0 : ∀ u v : ℝ, 0 ≤ u → u = v → v ≤ 1 → ∀ x ∈ (a.path.part u v).trace,
        x = a.path.run u := by
      intro u v hu huv hv x hx
      rw [N15_1.trace_part a.path hu huv.le hv, ← huv, Icc_self, image_singleton] at hx
      exact hx
    have hτ0 : 0 < cl a t := by
      refine lt_of_le_of_ne hcI.1 fun h => ?_
      obtain ⟨u, hu, hH⟩ := N4_6LiftDense.exists_interior_between hg hW h0 ht0 htL
      have hmem : pt (a.η u) ∈ (a.segment t).trace := by
        rw [trace_segment_generated hg]
        exact ⟨_, ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, rfl⟩
      rw [hseg, ← h] at hmem
      have e := hseg0 0 0 le_rfl rfl zero_le_one _ hmem
      have e' : a.path.run 0 = pt 0 := (N4_3Start.path_start hg).trans (by simp [realPt])
      rw [e'] at e
      have e0 := OnePoint.coe_injective e
      rw [e0] at hH
      simpa [H, QuantumZipper.H] using hH
    have hτ1 : cl a t < 1 := by
      refine lt_of_le_of_ne hcI.2 fun h => ?_
      obtain ⟨y, hy, hyne⟩ := hne
      rw [haft, h] at hyne
      apply hyne
      have e1 := hseg0 1 1 zero_le_one rfl le_rfl _ (mem_image_of_mem _ hy)
      have e2 := hseg0 1 1 zero_le_one rfl le_rfl ((a.path.part 1 1).start)
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      exact e1.trans e2.symm
    rw [haft] at hne
    rw [haft, hseg]
    exact (join_part_of_ne a.path ⟨hτ0, hτ1⟩ hLc hne).symm

end IGBlueprint.Lib.N8_2Arc
