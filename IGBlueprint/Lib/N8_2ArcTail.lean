import IGBlueprint.Lib.N8_2ArcFar
import IGBlueprint.Lib.N8_2ArcJoin
import IGBlueprint.Lib.N8_2Lift
import IGBlueprint.Lib.N8_2Totals
import IGBlueprint.Lib.N8_2Cap
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.N5_3PhysicalHolder
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N4_5ZR
import IGBlueprint.Lib.N7_2Girsanov
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N5_2L

/-!
# 8.2 card 33: the finished changed arc has a far tail

`far_tail`: with probability tending to `1`, the changed arc after `steps + 2` steps is the past of
the far state joined to the chart image of a far curve.

* `tailReg`: a measurable set of regular curves, which holds almost surely for a chordal sample of
  a protected word;
* `tail_glue`: the deterministic identification of the last connector and the last curve;
* `tail_markov`: the next stage given the held state, for the changed pass.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode connectX idCode measurable_stepCode)
open IGBlueprint.Lib.N8_2PassPrem (codedArc)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode translateCode)
open IGBlueprint.Lib.N8_2Up (farLeft)
open IGBlueprint.Lib.N7_3Base (PassWordOK)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

/-! ### A measurable set of regular curves -/

theorem tail_continuous_realPt : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- Simple chords of the half-plane which avoid the positive axis and contain no interval of the
negative axis. -/
def tailReg : Set Curve :=
  {γ | γ.Simple ∧ (γ.run 0 = pt 0 ∧ γ.run 1 = pole ∧ γ.trace ⊆ closure half) ∧
    Disjoint γ.trace (realPt '' Ioi (0:ℝ)) ∧
    ∀ q₁ q₂ : ℚ, q₁ < q₂ → (q₂:ℝ) < 0 → ∃ q : ℚ, q₁ < q ∧ q < q₂ ∧ realPt (q:ℝ) ∉ γ.trace}

theorem measurableSet_tailReg : MeasurableSet tailReg := by
  have h0 : MeasurableSet {c : Curve | c.run 0 = pt 0} :=
    N1_1.measurable_run 0 (measurableSet_singleton _)
  have h1 : MeasurableSet {c : Curve | c.run 1 = pole} :=
    N1_1.measurable_run 1 (measurableSet_singleton _)
  have hT : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  have hD : MeasurableSet {c : Curve | Disjoint c.trace (realPt '' Ioi (0:ℝ))} := by
    have hU : Ioi (0:ℝ) = ⋃ n : ℕ, Icc (1/((n:ℝ)+1)) ((n:ℝ)+1) := by
      ext x
      simp only [mem_Ioi, mem_iUnion, mem_Icc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
        obtain ⟨m, hm⟩ := exists_nat_gt x
        refine ⟨max n m, ?_, ?_⟩
        · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le
          have : (n:ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left n m
          linarith
        · have : (m:ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
          linarith
      · rintro ⟨n, hn, -⟩
        exact lt_of_lt_of_le (by positivity) hn
    have he : {c : Curve | Disjoint c.trace (realPt '' Ioi (0:ℝ))} =
        ⋂ n : ℕ, {c : Curve | Disjoint c.trace (realPt '' Icc (1/((n:ℝ)+1)) ((n:ℝ)+1))} := by
      ext c
      simp only [mem_setOf_eq, mem_iInter, hU, image_iUnion, disjoint_iUnion_right]
    rw [he]
    exact MeasurableSet.iInter fun n => N7_2Girsanov.measurableSet_disjoint_trace
      (isCompact_Icc.image tail_continuous_realPt).isClosed
  have hQ : MeasurableSet {c : Curve | ∀ q₁ q₂ : ℚ, q₁ < q₂ → (q₂:ℝ) < 0 →
      ∃ q : ℚ, q₁ < q ∧ q < q₂ ∧ realPt (q:ℝ) ∉ c.trace} := by
    have hq : ∀ q : ℚ, MeasurableSet {c : Curve | realPt (q:ℝ) ∉ c.trace} := by
      intro q
      have he : {c : Curve | realPt (q:ℝ) ∉ c.trace} =
          {c : Curve | Disjoint c.trace {realPt (q:ℝ)}} := by
        ext c
        simp only [mem_setOf_eq, disjoint_singleton_right]
      rw [he]
      exact N7_2Girsanov.measurableSet_disjoint_trace isClosed_singleton
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    have he : {c : Curve | ∃ q : ℚ, q₁ < q ∧ q < q₂ ∧ realPt (q:ℝ) ∉ c.trace} =
        ⋃ q : ℚ, ⋃ _ : q₁ < q, ⋃ _ : q < q₂, {c : Curve | realPt (q:ℝ) ∉ c.trace} := by
      ext c
      simp only [mem_setOf_eq, mem_iUnion, exists_prop]
    rw [he]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => hq q
  exact (N4_5I.measurableSet_simple).inter ((h0.inter (h1.inter hT)).inter (hD.inter hQ))

theorem tail_rational_of_noInterval {γ : Curve} (h : noRealInterval γ .left) :
    ∀ q₁ q₂ : ℚ, q₁ < q₂ → (q₂:ℝ) < 0 → ∃ q : ℚ, q₁ < q ∧ q < q₂ ∧ realPt (q:ℝ) ∉ γ.trace := by
  intro q₁ q₂ h12 h2
  by_contra hc
  push Not at hc
  have h12' : (q₁:ℝ) < q₂ := by exact_mod_cast h12
  have hcl : IsClosed γ.realTrace := by
    have ht : IsCompact γ.trace := by
      rw [N7_1C.trace_eq_range]
      exact isCompact_range γ.rep.continuous
    exact ht.isClosed.preimage tail_continuous_realPt
  have hsub : Ioo (q₁:ℝ) q₂ ⊆ γ.realTrace := by
    intro x hx
    rw [← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hlt : max (q₁:ℝ) (x - ε) < x := max_lt hx.1 (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq1' : (q₁:ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
    have hqx : x - ε < q := lt_of_le_of_lt (le_max_right _ _) hq1
    refine ⟨q, hc q (by exact_mod_cast hq1') (by exact_mod_cast hq2.trans hx.2), ?_⟩
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have hint : Ioo (q₁:ℝ) q₂ ⊆ interior (γ.realTrace ∩ Side.left.ray) :=
    interior_maximal (subset_inter hsub fun x hx => by
      show 0 < (-1:ℝ) * x
      have := hx.2
      linarith) isOpen_Ioo
  rw [h] at hint
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 h12'
  exact hint hx

/-- The pairs `(X, γ)` for which `γ` comes within `R` of `X`. -/
theorem measurableSet_tailMeetPair (R : ℝ) :
    MeasurableSet {p : ℝ × Curve | p.2 ∈ N8_2Cap.MeetsBall p.1 R} := by
  set O : Set (ℝ × Sph) :=
    Prod.map (id : ℝ → ℝ) pt '' {p : ℝ × ℂ | dist p.2 (p.1:ℂ) < R} with hOdef
  have hO : IsOpen O :=
    (IsOpenMap.id.prodMap OnePoint.isOpenMap_coe) _
      (isOpen_lt (by fun_prop) continuous_const)
  have he : {p : ℝ × Curve | p.2 ∈ N8_2Cap.MeetsBall p.1 R} =
      ⋃ q : ℚ, (fun p : ℝ × Curve => (p.1, p.2.run q)) ⁻¹' O := by
    ext p
    have hm : p.2 ∈ N8_2Cap.MeetsBall p.1 R ↔
        ∃ q : ℚ, p.2.run q ∈ pt '' Metric.ball (p.1:ℂ) R :=
      N4_5M.finiteTrace_inter_nonempty_iff p.2 Metric.isOpen_ball
    rw [mem_setOf_eq, hm, mem_iUnion]
    refine exists_congr fun q => ?_
    constructor
    · rintro ⟨z, hz, hzq⟩
      exact ⟨(p.1, z), hz, Prod.ext rfl hzq⟩
    · rintro ⟨⟨X, z⟩, hz, hzq⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj hzq
      have h1' : X = p.1 := h1
      exact ⟨z, h1' ▸ hz, h2⟩
  rw [he]
  exact MeasurableSet.iUnion fun q =>
    (measurable_fst.prodMk ((N1_1.measurable_run q).comp measurable_snd)) hO.measurableSet

/-! ### The held pass -/

theorem tail_iterate_done (k : ℝ) {p : CodedCursor × HField} (hd : p.1.2.2.1 = true) (n : ℕ) :
    (stepCode k .left)^[n] p = p := by
  apply Function.iterate_fixed
  obtain ⟨z, y⟩ := p
  exact stepCode_done hd y

theorem tail_hold_run {S : Set CodedCursor} {k : ℝ} {p : CodedCursor × HField} (m : ℕ)
    (h : ∀ i < m, ((stepCode k .left)^[i] p).1 ∉ S) :
    (holdOn S k)^[m] p = (stepCode k .left)^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), holdOn_notMem (h m (Nat.lt_succ_self m))]

theorem tail_hold_stop {S : Set CodedCursor} {k : ℝ} {p : CodedCursor × HField} {j m : ℕ}
    (h : ∀ i < j, ((stepCode k .left)^[i] p).1 ∉ S) (hj : ((stepCode k .left)^[j] p).1 ∈ S)
    (hjm : j ≤ m) : (holdOn S k)^[m] p = (stepCode k .left)^[j] p := by
  induction hjm with
  | refl => exact tail_hold_run j h
  | step _ ih => rw [Function.iterate_succ_apply', ih, holdOn_mem hj]

theorem tail_hold_index (S : Set CodedCursor) (k : ℝ) (p : CodedCursor × HField) (m : ℕ) :
    ∃ j ≤ m, (holdOn S k)^[m] p = (stepCode k .left)^[j] p := by
  induction m with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨j, hj, he⟩ := ih
    rw [Function.iterate_succ_apply', he]
    by_cases hS : ((stepCode k .left)^[j] p).1 ∈ S
    · exact ⟨j, Nat.le_succ_of_le hj, holdOn_mem hS⟩
    · exact ⟨j + 1, Nat.succ_le_succ hj, by
        rw [holdOn_notMem hS, Function.iterate_succ_apply']⟩

/-! ### The geometry of the last two steps -/

theorem tail_glue {F : C(K,Sph)} {past γ : Curve} {ξ R : ℝ} (hξ : ξ < 0) (hR : 0 < R)
    (hξR : ξ < -R) (hγ : γ ∈ tailReg) (hfar : γ ∉ N8_2Cap.MeetsBall (-ξ) R)
    (hpast : past.finish = N42_1ChartRead.eval F (pt 0)) :
    ∃ q, FarCurve R ξ q ∧
      (past.join (mapCurve F (linePiece 0 ξ))).join
        (mapCurve (compCode (F, translateCode ξ)) γ) = past.join (mapCurve F q) := by
  classical
  obtain ⟨hsimp, ⟨h0, h1, hcl⟩, hpos, hrat⟩ := hγ
  set T : SphereMap := translate (ξ:ℂ) with hT
  have hTc : Continuous T := N30_2Trace.continuous_translate _
  have hTi : Function.Injective T := N5_2L.translate_injective _
  have hTm : MapsTo T (closure half) (closure half) :=
    N5_2L.translate_closure (Complex.ofReal_im ξ)
  have hTpt : ∀ u : ℂ, T (pt u) = pt (u + ξ) := fun u => rfl
  have hTpole : T pole = pole := rfl
  have hKc : IsCompact (closure half : Set Sph) := isClosed_closure.isCompact
  set f : SphereMap := fun z => if h : z ∈ closure half then F ⟨z, h⟩ else z with hf
  have hfK : ∀ z : K, F z = f z := fun z => by
    simp only [hf, dif_pos z.2, Subtype.coe_eta]
  have hfc : ContinuousOn f (closure half) := by
    rw [continuousOn_iff_continuous_restrict]
    have he : (closure half).domRestrict f = fun z : K => F z := funext fun z => (hfK z).symm
    rw [he]
    exact F.continuous
  set p : Curve := γ.map T with hp
  have hptr : p.trace = T '' γ.trace := N7_1C.trace_map γ hTc
  have hpcl : p.trace ⊆ closure half := by
    rw [hptr]
    exact (image_mono hcl).trans hTm.image_subset
  have h00 : realPt 0 = pt 0 := by simp [realPt]
  have hpstart : p.start = realPt ξ := by
    rw [hp, N7_4.start_map_of_continuousOn hKc hcl hTc.continuousOn]
    show T (γ.run 0) = realPt ξ
    rw [h0, hTpt, zero_add]
    rfl
  have hpfin : p.finish = pole := by
    rw [hp, N7_4.finish_map_of_continuousOn hKc hcl hTc.continuousOn]
    show T (γ.run 1) = pole
    rw [h1, hTpole]
  have hps : p.Simple :=
    (N6_4.map_simple_ends hKc hcl hTc.continuousOn hTi.injOn hsimp).1
  set L : Curve := linePiece 0 ξ with hL
  have hLcl : L.trace ⊆ closure half := N7_4.linePiece_trace_sub_closure_half 0 ξ
  have hLfin : L.finish = realPt ξ := N7_4.linePiece_finish 0 ξ
  have hLstart : L.start = pt 0 := (N7_4.linePiece_start 0 ξ).trans h00
  have hLp : L.finish = p.start := hLfin.trans hpstart.symm
  refine ⟨L.join p, ⟨hξR, p, rfl, hpstart, hpfin, hps, hpcl, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    rw [hptr] at hz
    obtain ⟨v, hv, hvz⟩ := hz
    induction v using OnePoint.rec with
    | infty => exact absurd hvz (OnePoint.infty_ne_coe z)
    | coe u =>
      have huz : u + ξ = z := OnePoint.coe_injective hvz
      have hu : u ∉ Metric.ball (((-ξ : ℝ)) : ℂ) R := fun hb => hfar ⟨u, hv, hb⟩
      rw [Metric.mem_ball, not_lt, dist_eq_norm] at hu
      rw [← huz]
      simpa [sub_neg_eq_add] using hu
  · rw [hptr, disjoint_left]
    rintro y ⟨v, hv, rfl⟩ ⟨x, hx, hxv⟩
    have hv' : v = realPt (x - ξ) := by
      apply hTi
      rw [← hxv]
      show realPt x = T (pt ((x - ξ : ℝ) : ℂ))
      rw [hTpt]
      show pt (x:ℂ) = _
      congr 1
      push_cast
      ring
    exact hpos.le_bot ⟨hv, x - ξ, mem_Ioi.2 (sub_pos.2 hx), hv'.symm⟩
  · intro t ht hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (Ioo_mem_nhds ht.1 ht.2))
    set δ : ℝ := ε / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have hI : ∀ r ∈ Icc (t - δ) (t + δ),
        p.run r ∈ Side.left.physicalRay ∧ r ∈ Ioo (0:ℝ) 1 := by
      intro r hr
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [hr.1]
      · linarith [hr.2]
    set x : ℝ → ℝ := fun r => (value (p.run r)).re with hx
    have hval : ∀ r ∈ Icc (t - δ) (t + δ), p.run r = realPt (x r) ∧ x r < 0 := by
      intro r hr
      obtain ⟨y, hy, hyr⟩ := (hI r hr).1
      have hxy : x r = y := by
        show (value (p.run r)).re = y
        rw [← hyr]
        rfl
      rw [hxy]
      refine ⟨hyr.symm, ?_⟩
      have h : 0 < (-1:ℝ) * y := hy
      linarith
    have hxξ : ∀ r ∈ Icc (t - δ) (t + δ), x r ≤ ξ := by
      intro r hr
      by_contra hc
      push Not at hc
      have hmem : p.run r ∈ p.trace :=
        ⟨r, ⟨(hI r hr).2.1.le, (hI r hr).2.2.le⟩, rfl⟩
      rw [hptr] at hmem
      obtain ⟨v, hv, hvr⟩ := hmem
      have hv' : v = realPt (x r - ξ) := by
        apply hTi
        rw [hvr, (hval r hr).1]
        show realPt (x r) = T (pt ((x r - ξ : ℝ) : ℂ))
        rw [hTpt]
        show pt (x r:ℂ) = _
        congr 1
        push_cast
        ring
      exact hpos.le_bot ⟨hv, x r - ξ, sub_pos.2 hc, hv'.symm⟩
    have hemb : Topology.IsEmbedding realPt :=
      (OnePoint.isOpenEmbedding_coe.isEmbedding).comp Complex.isometry_ofReal.isEmbedding
    have hxc : ContinuousOn x (Icc (t - δ) (t + δ)) := by
      rw [hemb.continuousOn_iff]
      exact (N17_2Window.continuous_run p).continuousOn.congr fun r hr => (hval r hr).1.symm
    have hle : t - δ ≤ t + δ := by linarith
    have hmin : t - δ ∈ Icc (t - δ) (t + δ) := left_mem_Icc.2 hle
    have hmax : t + δ ∈ Icc (t - δ) (t + δ) := right_mem_Icc.2 hle
    have hne : x (t - δ) ≠ x (t + δ) := by
      intro he
      have h2 : p.run (t - δ) = p.run (t + δ) := by
        rw [(hval _ hmin).1, (hval _ hmax).1, he]
      have := hps ⟨(hI _ hmin).2.1.le, (hI _ hmin).2.2.le⟩
        ⟨(hI _ hmax).2.1.le, (hI _ hmax).2.2.le⟩ h2
      linarith
    set a : ℝ := min (x (t - δ)) (x (t + δ)) with ha
    set b : ℝ := max (x (t - δ)) (x (t + δ)) with hb
    have hab : a < b := min_lt_max.2 hne
    have hbξ : b ≤ ξ := max_le (hxξ _ hmin) (hxξ _ hmax)
    have hIVT : ∀ y ∈ Ioo a b, realPt (y - ξ) ∈ γ.trace := by
      intro y hy
      have hu : uIcc (t - δ) (t + δ) = Icc (t - δ) (t + δ) := uIcc_of_le hle
      have hy' : y ∈ uIcc (x (t - δ)) (x (t + δ)) := Ioo_subset_Icc_self hy
      obtain ⟨r, hr, hrx⟩ := intermediate_value_uIcc (hu ▸ hxc) hy'
      rw [hu] at hr
      have hmem : p.run r ∈ p.trace :=
        ⟨r, ⟨(hI r hr).2.1.le, (hI r hr).2.2.le⟩, rfl⟩
      rw [hptr] at hmem
      obtain ⟨v, hv, hvr⟩ := hmem
      have hv' : v = realPt (y - ξ) := by
        apply hTi
        rw [hvr, (hval r hr).1, hrx]
        show realPt y = T (pt ((y - ξ : ℝ) : ℂ))
        rw [hTpt]
        show pt (y:ℂ) = _
        congr 1
        push_cast
        ring
      exact hv' ▸ hv
    obtain ⟨q₁, hq1, hq1'⟩ := exists_rat_btwn (show a - ξ < b - ξ by linarith)
    obtain ⟨q₂, hq2, hq2'⟩ := exists_rat_btwn hq1'
    have h12 : q₁ < q₂ := by exact_mod_cast hq2
    obtain ⟨q, hqa, hqb, hq⟩ := hrat q₁ q₂ h12 (by linarith)
    have hqa' : (q₁:ℝ) < q := by exact_mod_cast hqa
    have hqb' : (q:ℝ) < q₂ := by exact_mod_cast hqb
    have hmem := hIVT ((q:ℝ) + ξ) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_right] at hmem
    exact hq hmem
  · set F' : C(K,Sph) := compCode (F, translateCode ξ) with hF'
    have hF'e : ∀ z : K, F' z = (f ∘ T) z := by
      intro z
      have hg : ∀ z : K, translateCode ξ z ∈ closure half := fun z => hTm z.2
      have h := N42_1RecordOperations.compCode_eq (F := F) hg z
      rw [hF', h]
      exact hfK ⟨_, hg z⟩
    have hfT : ContinuousOn (f ∘ T) (closure half) := hfc.comp hTc.continuousOn hTm
    have e1 : mapCurve F' γ = mapCurve F p := by
      rw [N42_1RecordOperations.mapCurve_eq hfT hF'e hcl,
        N42_1RecordOperations.mapCurve_eq hfc hfK hpcl, hp,
        N17_2Chart.map_map hKc hKc hcl hTc.continuousOn hTm hfc]
    have hLpcl : (L.join p).trace ⊆ closure half :=
      (N7_4.trace_join_subset hLp).trans (union_subset hLcl hpcl)
    have e2 : mapCurve F (L.join p) = (mapCurve F L).join (mapCurve F p) := by
      rw [N42_1RecordOperations.mapCurve_eq hfc hfK hLpcl,
        N42_1RecordOperations.mapCurve_eq hfc hfK hLcl,
        N42_1RecordOperations.mapCurve_eq hfc hfK hpcl,
        N7_4.map_join_eq hKc hLcl hpcl hfc hLp]
    have hab : past.finish = (mapCurve F L).start := by
      rw [N42_1RecordOperations.mapCurve_eq hfc hfK hLcl,
        N7_4.start_map_of_continuousOn hKc hLcl hfc, hLstart, hpast]
      have h0K : pt 0 ∈ closure half := h00 ▸ hLcl ⟨0, ⟨le_rfl, zero_le_one⟩, hLstart.trans h00.symm⟩
      rw [N42_1ChartRead.eval, dif_pos h0K]
      exact hfK ⟨pt 0, h0K⟩
    have hbc : (mapCurve F L).finish = (mapCurve F p).start := by
      rw [N42_1RecordOperations.mapCurve_eq hfc hfK hLcl,
        N42_1RecordOperations.mapCurve_eq hfc hfK hpcl,
        N7_4.finish_map_of_continuousOn hKc hLcl hfc,
        N7_4.start_map_of_continuousOn hKc hpcl hfc, hLp]
    rw [e1, e2, tail_join_assoc hab hbc]

/-! ### The next stage given the held state -/

theorem tail_markov {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) {S : Set CodedCursor}
    (hS : MeasurableSet S) {G : CodedCursor × CodedCursor × HField → ℝ≥0∞} (hG : Measurable G)
    (m : ℕ) (s : HField → CodedCursor) (r : HField → CodedCursor × HField)
    (hs : ∀ h, s h = ((holdOn S k)^[m] (startState k w h)).1)
    (hr : ∀ h, r h = stepCode k .left ((holdOn S k)^[m] (startState k w h))) :
    ∫⁻ h in {h | s h ∈ S ∧ (r h).1.2.2.1 = false}, G (s h, (r h).1, (r h).2)
        ∂(passWord k .left w).field k =
      ∫⁻ h in {h | s h ∈ S ∧ (r h).1.2.2.1 = false},
        ∫⁻ y, G (s h, (r h).1, y) ∂((r h).1.2.1.field k) ∂(passWord k .left w).field k := by
  classical
  set Q : Measure HField := (passWord k .left w).field k with hQ
  have hprob : IsProbabilityMeasure Q := N7_3Base.isProbabilityMeasure_word_field hk.1 _
  set t : ℕ → HField → CodedCursor × HField :=
    fun i h => (stepCode k .left)^[i] (startState k w h) with ht
  have htm : ∀ i, Measurable (t i) := fun i =>
    ((measurable_stepCode k .left).iterate i).comp (measurable_const.prodMk measurable_id)
  set E : ℕ → Set HField := fun j => {h | (∀ i < j, (t i h).1 ∉ S) ∧ (t j h).1 ∈ S ∧
    (t (j+1) h).1.2.2.1 = false} with hE
  have hrun : ∀ j ≤ m, ∀ h ∈ E j, s h = (t j h).1 ∧ r h = t (j+1) h := by
    intro j hj h hh
    have e : (holdOn S k)^[m] (startState k w h) = t j h :=
      tail_hold_stop (p := startState k w h) hh.1 hh.2.1 hj
    refine ⟨by rw [hs, e], ?_⟩
    rw [hr, e]
    simp only [ht, Function.iterate_succ_apply']
  have hset : {h | s h ∈ S ∧ (r h).1.2.2.1 = false} = ⋃ j ∈ Finset.range (m+1), E j := by
    ext h
    simp only [mem_setOf_eq, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      have hex : ∃ j, j ≤ m ∧ (t j h).1 ∈ S := by
        by_contra hc
        push Not at hc
        have e : (holdOn S k)^[m] (startState k w h) = t m h :=
          tail_hold_run m (fun i hi => hc i hi.le)
        rw [hs, e] at h1
        exact hc m le_rfl h1
      have hex' : ∃ j, (t j h).1 ∈ S := hex.imp fun j hj => hj.2
      have hjm : Nat.find hex' ≤ m := by
        obtain ⟨i, hi, hiS⟩ := hex
        exact (Nat.find_min' hex' hiS).trans hi
      have hb : ∀ i < Nat.find hex', (t i h).1 ∉ S := fun i hi => Nat.find_min hex' hi
      have hf := Nat.find_spec hex'
      have e : (holdOn S k)^[m] (startState k w h) = t (Nat.find hex') h :=
        tail_hold_stop (p := startState k w h) hb hf hjm
      refine ⟨Nat.find hex', Nat.lt_succ_of_le hjm, hb, hf, ?_⟩
      have er : r h = t (Nat.find hex' + 1) h := by
        rw [hr, e]
        simp only [ht, Function.iterate_succ_apply']
      rwa [er] at h2
    · rintro ⟨j, hj, hh⟩
      obtain ⟨es, er⟩ := hrun j (Nat.lt_succ_iff.1 hj) h hh
      rw [es, er]
      exact ⟨hh.2.1, hh.2.2⟩
  have hdm : ∀ j, Measurable fun h => (t j h).1.2.2.1 := fun j =>
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (htm j))))
  have hEm : ∀ j, MeasurableSet (E j) := by
    intro j
    have he : E j = (⋂ i, ⋂ _ : i < j, {h | (t i h).1 ∉ S}) ∩
        ({h | (t j h).1 ∈ S} ∩ {h | (t (j+1) h).1.2.2.1 = false}) := by
      ext h
      simp only [hE, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurable_fst.comp (htm i)) hS).compl).inter
      (((measurable_fst.comp (htm j)) hS).inter ((hdm (j+1)) (measurableSet_singleton false)))
  have hdisj : (↑(Finset.range (m+1)) : Set ℕ).PairwiseDisjoint E := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro h hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hj.1 i hlt hi.2.1
    · exact hi.1 j hlt hj.2.1
  rw [hset, lintegral_biUnion_finset hdisj (fun j _ => hEm j),
    lintegral_biUnion_finset hdisj (fun j _ => hEm j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have e1 : ∫⁻ h in E j, G (s h, (r h).1, (r h).2) ∂Q =
      ∫⁻ h in E j, G ((t j h).1, (t (j+1) h).1, (t (j+1) h).2) ∂Q :=
    setLIntegral_congr_fun (hEm j) fun h hh => by
      obtain ⟨es, er⟩ := hrun j hj' h hh
      simp only [es, er]
  have e2 : ∫⁻ h in E j, ∫⁻ y, G (s h, (r h).1, y) ∂((r h).1.2.1.field k) ∂Q =
      ∫⁻ h in E j, ∫⁻ y, G ((t j h).1, (t (j+1) h).1, y) ∂((t (j+1) h).1.2.1.field k) ∂Q :=
    setLIntegral_congr_fun (hEm j) fun h hh => by
      obtain ⟨es, er⟩ := hrun j hj' h hh
      simp only [es, er]
  rw [e1, e2]
  set D : Set (ℕ → CodedCursor) := {zs | (∀ i < j, zs i ∉ S) ∧ zs j ∈ S} with hD
  have hDm : MeasurableSet D := by
    have he : D = (⋂ i, ⋂ _ : i < j, {zs : ℕ → CodedCursor | zs i ∉ S}) ∩ {zs | zs j ∈ S} := by
      ext zs
      simp only [hD, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply i) hS).compl).inter ((measurable_pi_apply j) hS)
  have hM := N8_2Chain.given_restrict_pre (code_markov hk hw (j+1)) hDm
  have hZm : Measurable fun (h : HField) (i : ℕ) =>
      ((stepCode k .left)^[min i (j+1)] (startState k w h)).1 :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (htm _)
  rw [Measure.restrict_restrict (hDm.preimage hZm)] at hM
  have hEq : (fun (h : HField) (i : ℕ) => ((stepCode k .left)^[min i (j+1)] (startState k w h)).1) ⁻¹' D ∩
      {h | ((stepCode k .left)^[j+1] (startState k w h)).1.2.2.1 = false} = E j := by
    ext h
    have hmin : ∀ i ≤ j, min i (j+1) = i := fun i hi => min_eq_left (by omega)
    simp only [hD, hE, ht, mem_inter_iff, mem_preimage, mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun i hi => ?_, ?_, h3⟩
      · have := h1 i hi
        rwa [hmin i hi.le] at this
      · rwa [hmin j le_rfl] at h2
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun i hi => ?_, ?_⟩, h3⟩
      · rw [hmin i hi.le]
        exact h1 i hi
      · rw [hmin j le_rfl]
        exact h2
  rw [hEq] at hM
  have hfm : Measurable fun p : (ℕ → CodedCursor) × HField => G (p.1 j, p.1 (j+1), p.2) :=
    hG.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      (((measurable_pi_apply (j+1)).comp measurable_fst).prodMk measurable_snd))
  have key := N7_3OnePass.lintegral_comp_of_given hM hfm
  simp only [min_eq_left (Nat.le_succ j), min_self] at key
  exact key

/-! ### The finished changed arc -/

theorem tail_ae_sample {k : ℝ} (hk : ordinary k) {u : Word} (hrdy : u.ready) (hu : u.legal)
    (hpw : PassWordOK k .left u) :
    ∀ᵐ y ∂u.field k, (sampleStage (k, u, y)).life = ⊤ ∧
      (sampleStage (k, u, y)).generated ∧
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, u, y))) ∈ tailReg := by
  have hsm : Measurable fun y : HField => sampleStage (k, u, y) := measurable_sample k u
  have h1 : ∀ᵐ y ∂u.field k, (sampleStage (k, u, y)).generated ∧
      Continuous (sampleStage (k, u, y)).W ∧ (sampleStage (k, u, y)).W 0 = 0 ∧
      (sampleStage (k, u, y)).life = ⊤ := by
    have h := N27_4.ae_coupled_stage hk hu
    rw [← N42_1Sampler.sampler_pair_law hk hrdy] at h
    exact ae_of_ae_map (hsm.prodMk measurable_id).aemeasurable h
  have hch : chordal k u = (stageLaw k u).map Stage.path :=
    N3_2.chordal_eq hk.1 hu.1 (N2_6.isStageLaw_stageLaw hk.1 hu.1)
  have h2 : ∀ᵐ c ∂chordal k u, (c.Simple ∧ halfChord c) ∧
      Disjoint c.trace Side.left.opp.physicalRay :=
    (N5_3.ae_legal_chord hk hu).and (N7_3ActiveStep.ae_disjoint_opp_ray_of_passWordOK hk hpw hrdy)
  rw [hch] at h2
  have h3 := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hu.1) h2
  rw [← map_sample hk hrdy] at h3
  have h4 := ae_of_ae_map hsm.aemeasurable h3
  filter_upwards [h1, h4] with y hy hy'
  set a := sampleStage (k, u, y) with ha
  obtain ⟨hg, hW, hW0, hl⟩ := hy
  obtain ⟨⟨hs, hstart, hfin, hcl⟩, hdis⟩ := hy'
  refine ⟨hl, hg, ?_⟩
  rw [N42_1StageCurve.path_eq a hg]
  have hnr : noRealInterval a.path .left :=
    N27_4.noRealInterval_of_simple_generated hg hW hW0 (by rw [hl]; exact ENNReal.zero_lt_top)
      hs hstart hfin .left
  have hray : realPt '' Ioi (0:ℝ) = Side.left.opp.physicalRay := by
    have : Side.left.opp.ray = Ioi (0:ℝ) := by
      ext x
      show 0 < (1:ℝ) * x ↔ 0 < x
      rw [one_mul]
    unfold Side.physicalRay
    rw [this]
  exact ⟨hs, ⟨hstart, hfin, hcl⟩, hray ▸ hdis, tail_rational_of_noInterval hnr⟩

/-- **The inner estimate**: a protected word gives a far curve except for the cap probability. -/
theorem tail_bad_stage {k : ℝ} (hk : ordinary k) {u : Word} {B : ℝ} (hu : N8_2Cap.Protected k B u)
    (hleg : u.legal) (hpw : PassWordOK k .left u) {a C : ℝ}
    (hC : ∀ w : Word, N8_2Cap.Protected k B w → ∀ X R : ℝ, 0 < R → 8 * R < X →
      (chordal k w).real (N8_2Cap.MeetsBall X R) ≤ C * (R / X)^a)
    {X R : ℝ} (hR : 0 < R) :
    (u.field k) {y | (sampleStage (k, u, y)).life ≠ ⊤ ∨
        Curve.ofRaw (PathMeasurable.raw (sampleStage (k, u, y))) ∉ tailReg ∨
        Curve.ofRaw (PathMeasurable.raw (sampleStage (k, u, y))) ∈ N8_2Cap.MeetsBall X R} ≤
      if 8 * R < X then min 1 (ENNReal.ofReal (C * (R / X)^a)) else 1 := by
  have hrdy : u.ready := hu.1
  have hprob : IsProbabilityMeasure (u.field k) := N7_3Base.isProbabilityMeasure_word_field hk.1 _
  split_ifs with hX
  swap
  · exact prob_le_one
  refine le_min prob_le_one ?_
  have hsm : Measurable fun y : HField => sampleStage (k, u, y) := measurable_sample k u
  have hae := tail_ae_sample hk hrdy hleg hpw
  have hch : chordal k u = (stageLaw k u).map Stage.path :=
    N3_2.chordal_eq hk.1 hleg.1 (N2_6.isStageLaw_stageLaw hk.1 hleg.1)
  have hfin : IsFiniteMeasure (chordal k u) := by
    rw [hch, ← map_sample hk hrdy]
    infer_instance
  have hle : (u.field k) {y | (sampleStage (k, u, y)).life ≠ ⊤ ∨
        Curve.ofRaw (PathMeasurable.raw (sampleStage (k, u, y))) ∉ tailReg ∨
        Curve.ofRaw (PathMeasurable.raw (sampleStage (k, u, y))) ∈ N8_2Cap.MeetsBall X R} ≤
      (u.field k) {y | (sampleStage (k, u, y)).path ∈ N8_2Cap.MeetsBall X R} := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with y hy
    intro h
    rcases h with h | h | h
    · exact absurd hy.1 h
    · exact absurd hy.2.2 h
    · rw [N42_1StageCurve.path_eq _ hy.2.1] at h
      exact h
  refine hle.trans ?_
  have h2 : (u.field k) {y | (sampleStage (k, u, y)).path ∈ N8_2Cap.MeetsBall X R} ≤
      chordal k u (N8_2Cap.MeetsBall X R) := by
    have h1 : (u.field k) {y | (sampleStage (k, u, y)).path ∈ N8_2Cap.MeetsBall X R} ≤
        (stageLaw k u) (Stage.path ⁻¹' N8_2Cap.MeetsBall X R) := by
      rw [← map_sample hk hrdy]
      exact Measure.le_map_apply hsm.aemeasurable (Stage.path ⁻¹' N8_2Cap.MeetsBall X R)
    rw [hch]
    exact h1.trans (Measure.le_map_apply (PathMeasurable.aemeasurable_path hk.1 hleg.1) _)
  refine h2.trans ?_
  rw [← ofReal_measureReal (measure_ne_top (chordal k u) _)]
  exact ENNReal.ofReal_le_ofReal (hC u hu X R hR hX)

/-- The word after the far connector is protected, legal and a pass word. -/
theorem tail_word {k : ℝ} (hk : ordinary k) {w : Wall} (htop : w.top < 0) {v : Word}
    (hv : PassWordOK k .left v) (hE : v.sites .left ∩ Side.left.ray = ∅)
    (h0 : v.cum .left 0 = -2 + w.top) {ξ : ℝ} (hξ : ξ < 0) (hL : ∀ p ∈ v.left, ξ ≤ p.1) :
    N8_2Cap.Protected k (max 0 (-2 - w.top))
        ((farLeft v ξ (-2 * w.top)).atNewRoot k ξ) ∧
      ((farLeft v ξ (-2 * w.top)).atNewRoot k ξ).legal ∧
      PassWordOK k .left ((farLeft v ξ (-2 * w.top)).atNewRoot k ξ) := by
  set u := (farLeft v ξ (-2 * w.top)).atNewRoot k ξ with hu
  have hav : -2 < avoid k := by
    unfold avoid
    have := hk.1
    linarith
  have hav' : avoid k ≤ 0 := by
    unfold avoid
    have := hk.2
    linarith
  have hP : N8_2Cap.Protected k (max 0 (-2 - w.top)) u :=
    N8_2FarCum.protected_far_last hk.1 hv.1 hξ hE (by rw [h0]; linarith) hv.2
      ⟨by rw [h0]; linarith, by rw [h0]; exact le_trans (by linarith) (le_max_right _ _)⟩
  have hord : u.ordered := N8_2FarCum.ordered_newRoot _ _ _
  refine ⟨hP, ⟨hord, fun s r hr => ?_⟩, hord, hP.2.2⟩
  cases s
  swap
  · exact lt_of_lt_of_le hav (hP.2.2 r hr)
  have hfv : (u.marks).Finite := N7_1H.finite_marks _
  have hfu : (farLeft v ξ (-2 * w.top)).marks.Finite := N7_1H.finite_marks _
  obtain ⟨z, h1, h2, h3, h5⟩ := ((N8_2FarCum.cum_eventually_eq u .left r).and
    ((N8_2FarCum.eventually_not_mem (hfv.preimage neg_injective.injOn) r).and
    ((N8_2FarCum.eventually_not_mem
      (hfu.preimage ((add_left_injective ξ).comp neg_injective).injOn) r).and
    (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] r, t ∈ Ioi r)))).exists
  have hz : 0 < z := lt_of_le_of_lt hr h5
  have h6 : |ξ| ≤ z - ξ := by
    rw [abs_of_neg hξ]
    linarith
  rw [← h1, hu, N8_2FarCum.cum_left_far hk.1 hv.1 hξ hL hz h2 h3,
    N8_2FarCum.cum_farLeft_beyond v h6, N8_2FarCum.cum_left_const hv.1 hE (by linarith), h0]
  linarith

theorem tail_meet_preimage {α : Type*} [MeasurableSpace α] (R : ℝ) {X : α → ℝ} {γ : α → Curve}
    (hX : Measurable X) (hγ : Measurable γ) :
    MeasurableSet {p | γ p ∈ N8_2Cap.MeetsBall (X p) R} := by
  have e : {p | γ p ∈ N8_2Cap.MeetsBall (X p) R} =
      (fun p => (X p, γ p)) ⁻¹' {q : ℝ × Curve | q.2 ∈ N8_2Cap.MeetsBall q.1 R} := by
    ext p
    simp only [Set.preimage_setOf_eq]
  rw [e]
  exact (measurableSet_tailMeetPair R).preimage (hX.prodMk hγ)

/-! ### Card 33 -/

set_option maxHeartbeats 800000 in

theorem far_tail {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) (htop : w.top < 0) {c : ℕ → ℝ}
    (hc : ∀ n, 0 < c n ∧ ∀ i, w.pos i < c n) (hc' : Tendsto c atTop atTop) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => ((passWord k .left (w.changeTop (c n))).field k) {h |
      ¬ FarTail R (c n) (farState k w (c n) w.steps.length h)
        (codedArc k .left (passWord k .left (w.changeTop (c n))) (w.steps.length + 2) h)})
      atTop (𝓝 0) := by
  classical
  set m := w.steps.length with hm
  set b : ℝ := -2 * w.top with hb
  set B : ℝ := max 0 (-2 - w.top) with hB
  set S : Set CodedCursor := {z | lastConn (dropCur z)} with hSdef
  have hS : MeasurableSet S := measurableSet_lastConn_drop
  have hav : -2 < avoid k := by
    unfold avoid
    have := hk.1
    linarith
  have h92 : N8_2Cap.N92 k := N10_1.uniform_cap_estimate k (avoid k) (avoid k) hk hav
  obtain ⟨a, ha, hC⟩ := N8_2Cap.meet_ball_le h92
  obtain ⟨C, -, hCb⟩ := hC B (le_max_left _ _)
  obtain ⟨g, Ru, hg, hRu, huniq, hgeom, hlim⟩ := exists_farUniq hk hw
  obtain ⟨δ, hδ, hfar⟩ := far_states_last hk hw htop hc hc' m
  set Q : Measure HField := (passWord k .left w).field k with hQ
  have hprobQ : IsProbabilityMeasure Q := N7_3Base.isProbabilityMeasure_word_field hk.1 _
  set G0 : Set CodedCursor := {y | lastConn y ∧ PassWordOK k .left y.2.1 ∧
    y.2.1.cum .left 0 = -2 + w.top ∧ y.2.2.2.run 1 = N42_1ChartRead.eval y.1 (pt 0) ∧ y.1 ∈ Ru}
    with hG0def
  have h0K : pt 0 ∈ closure half := by
    have h : (linePiece 0 0).trace ⊆ closure half := N7_4.linePiece_trace_sub_closure_half 0 0
    have h00 : realPt 0 = pt 0 := by simp [realPt]
    exact h00 ▸ h ⟨0, ⟨le_rfl, zero_le_one⟩, N7_4.linePiece_start 0 0⟩
  have hevm : Measurable fun y : CodedCursor => N42_1ChartRead.eval y.1 (pt 0) := by
    have he : (fun y : CodedCursor => N42_1ChartRead.eval y.1 (pt 0)) =
        fun y => y.1 ⟨pt 0, h0K⟩ := by
      funext y
      rw [N42_1ChartRead.eval, dif_pos h0K]
    rw [he]
    exact (ContinuousMap.measurable_iff_eval.1 measurable_id (⟨pt 0, h0K⟩ : K)).comp measurable_fst
  have hwm : Measurable fun y : CodedCursor => y.2.1 := measurable_fst.comp measurable_snd
  have hG0 : MeasurableSet G0 := by
    have h1 : MeasurableSet {y : CodedCursor | lastConn y} := by
      have h := measurableSet_lastConn.preimage
        (measurable_id.prodMk (measurable_const (a := (0 : HField))) :
          Measurable fun y : CodedCursor => (y, (0 : HField)))
      exact h
    have h2 : MeasurableSet {y : CodedCursor | PassWordOK k .left y.2.1} :=
      (N7_3Base.measurableSet_passWordOK k .left).preimage hwm
    have h3 : MeasurableSet {y : CodedCursor | y.2.1.cum .left 0 = -2 + w.top} :=
      (((N42_1WordReads.measurable_cum .left).comp
        ((measurable_const (a := (0:ℝ))).prodMk hwm))) (measurableSet_singleton _)
    have h4 : MeasurableSet {y : CodedCursor | y.2.2.2.run 1 = N42_1ChartRead.eval y.1 (pt 0)} :=
      measurableSet_eq_fun ((N1_1.measurable_run 1).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))) hevm
    have h5 : MeasurableSet {y : CodedCursor | y.1 ∈ Ru} := hRu.preimage measurable_fst
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hG0ae : ∀ᵐ h ∂Q, origState k w m h ∈ G0 ∧ CodeGeom k w (origState k w m h) := by
    filter_upwards [orig_last hk hw htop, orig_total hk hw htop] with h h1 h2
    obtain ⟨hl, hcg, -⟩ := h1
    refine ⟨?_, hcg⟩
    obtain ⟨h0, cur, hcur, hd, hcw, hcp, hchart⟩ := hcg
    have hpw : PassWordOK k .left (origState k w m h).2.1 := hcw ▸ hcur.word_ok
    refine ⟨hl, hpw, ?_, ?_, (hgeom _ ⟨h0, cur, hcur, hd, hcw, hcp, hchart⟩).1⟩
    · rw [N8_2Totals.cum_left_zero_of_last hpw.1 hl.2.2]
      exact h2 m
    · have hf := hcur.finish_eq
      rw [hd] at hf
      simp only [Bool.false_eq_true, if_false] at hf
      rw [← hcp]
      show cur.past.finish = _
      rw [hf, N42_1ChartRead.eval, dif_pos h0K]
      exact hchart ⟨pt 0, h0K⟩
  set bnd : ℕ → CodedCursor → ℝ≥0∞ := fun n y =>
    if 8 * R < -g (c n) y.1 then min 1 (ENNReal.ofReal (C * (R / -g (c n) y.1)^a)) else 1
    with hbnd
  have hbm : ∀ n, Measurable (bnd n) := by
    intro n
    have hgm : Measurable fun y : CodedCursor => -g (c n) y.1 := ((hg (c n)).comp measurable_fst).neg
    refine Measurable.ite (measurableSet_lt measurable_const hgm) ?_ measurable_const
    exact measurable_const.min
      (((measurable_const.div hgm).pow_const a).const_mul C).ennreal_ofReal
  have hb1 : ∀ n y, bnd n y ≤ 1 := by
    intro n y
    simp only [hbnd]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hom : Measurable (origState k w m) := (measurable_states k w 0 m).1
  set I : ℕ → ℝ≥0∞ := fun n => ∫⁻ h, bnd n (origState k w m h) ∂Q with hI
  have hI0 : Tendsto I atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := Q) (bound := fun _ => (1 : ℝ≥0∞))
      (F := fun n h => bnd n (origState k w m h)) (f := fun _ => 0)
      (fun n => (hbm n).comp hom) (fun n => ae_of_all _ fun h => hb1 n _)
      (by rw [lintegral_one]; exact measure_ne_top _ _) ?_
    · simpa using h
    filter_upwards [hG0ae] with h hh
    have hg1 : Tendsto (fun n => -g (c n) (origState k w m h).1) atTop atTop :=
      tendsto_neg_atBot_atTop.comp ((hlim _ hh.2).comp hc')
    have hdiv : Tendsto (fun n => R / -g (c n) (origState k w m h).1) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hg1
    have hpow : Tendsto (fun n => C * (R / -g (c n) (origState k w m h).1)^a) atTop (𝓝 0) := by
      have hct : ContinuousAt (fun x : ℝ => C * x^a) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 a (Or.inr ha.le))
      have h := hct.tendsto.comp hdiv
      simpa [Real.zero_rpow ha.ne', Function.comp_def] using h
    have hmin : Tendsto (fun n => min 1 (ENNReal.ofReal
        (C * (R / -g (c n) (origState k w m h).1)^a))) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min (ENNReal.tendsto_ofReal hpow)
      simpa using h
    refine hmin.congr' ?_
    filter_upwards [hg1.eventually_gt_atTop (8 * R)] with n hn
    simp only [hbnd, if_pos hn]
  have hup : Tendsto (fun n => (δ n + δ n) + ((I n + δ n) + (I n + δ n))) atTop (𝓝 0) := by
    have h := (hδ.add hδ).add ((hI0.add hδ).add (hI0.add hδ))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le)
    fun n => ?_
  set W : Wall := w.changeTop (c n) with hW
  have hWv : W.valid := N8_2Wall.changeTop_valid hw (hc n).1 (hc n).2
  set P : Measure HField := (passWord k .left W).field k with hP
  obtain ⟨hT1, -, hbad⟩ := hfar n
  set s : HField → CodedCursor := fun h => farState k w (c n) m h with hs
  set r : HField → CodedCursor × HField :=
    fun h => stepCode k .left ((holdOn S k)^[m] (startState k W h)) with hr
  have hsS : ∀ h, s h = ((holdOn S k)^[m] (startState k W h)).1 := by
    intro h
    simp only [hs, farState, holdFar_eq_holdOn, ← hSdef, ← hW]
  have hsm : Measurable s := (measurable_states k w (c n) m).2
  have hdm : Measurable fun h => dropCur (s h) := measurable_dropCur.comp hsm
  have hstart : Measurable fun h : HField => startState k W h :=
    measurable_const.prodMk measurable_id
  have hrm : Measurable r :=
    (measurable_stepCode k .left).comp (((measurable_holdOn hS k).iterate m).comp hstart)
  set Good : Set CodedCursor := {z | dropCur z ∈ G0 ∧ FarInv (c n) z ∧ LastFar b z} with hGood
  have hGoodm : MeasurableSet Good :=
    (hG0.preimage measurable_dropCur).inter (measurableSet_farGood (c n) b)
  -- the far word
  have hfacts : ∀ z ∈ Good, farOf z = g (c n) z.1 ∧ farOf z < 0 ∧ ∀ y : HField,
      ∃ y' : HField, ∃ u : Word, N8_2Cap.Protected k B u ∧ u.legal ∧ PassWordOK k .left u ∧
        stepCode k .left (z, y) =
          ((compCode (z.1, translateCode (farOf z)), u, false,
            z.2.2.2.join (mapCurve z.1 (linePiece 0 (farOf z)))), y') := by
    intro z hz
    obtain ⟨hz0, hinv, hlast⟩ := hz
    obtain ⟨hl, hpw, hcum, hfin, hRmem⟩ := hz0
    obtain ⟨hzw, hξ0, hlt⟩ := hlast
    have hg1 : farOf z = g (c n) z.1 := huniq (c n) z.1 hRmem (farOf z) hξ0 hinv
    refine ⟨hg1, hξ0, fun y => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, v = N8_2FarInv.dropFar z.2.1 := ⟨_, rfl⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = farOf z := ⟨_, rfl⟩
    rw [← hξ, ← hv] at hzw hlt
    rw [← hξ] at hξ0 ⊢
    have hl1 : ¬ v.ready := by
      rw [hv]; exact hl.2.1
    have hl2 : v.sites .left ∩ Side.left.ray = ∅ := by
      rw [hv]; exact hl.2.2
    have hpw' : PassWordOK k .left v := by
      rw [hv]; exact hpw
    have hcum' : v.cum .left 0 = -2 + w.top := by
      rw [hv]; exact hcum
    have hord : z.2.1.ordered := by
      rw [hzw]
      exact N8_2FarCum.ordered_farLeft hpw'.1 (fun p hp => (hlt p hp).le) hξ0
    have hnr : ¬ z.2.1.ready := by
      intro h
      rw [hzw] at h
      exact hl1 (N8_2Lift.ready_of_farLeft hξ0 h)
    have hsites : z.2.1.sites .left ∩ Side.left.ray = {ξ} := by
      rw [hzw, N8_2Up.connectSites_farLeft v hξ0, hl2, insert_empty_eq]
    have hne : ¬ z.2.1.sites .left ∩ Side.left.ray = ∅ := by
      rw [hsites]
      exact singleton_ne_empty _
    have hxc : ξ = connectX .left z.2.1 := by
      unfold connectX
      rw [hsites, image_singleton, csInf_singleton, abs_of_neg hξ0]
      simp only [Side.sign]
      ring
    have hstep := N7_3OnePass.stepCode_connect (k := k) (s := .left) (F := z.1) (w := z.2.1)
      (q := z.2.2.2) (h := y) hord hnr hne (x := ξ) hxc
    have hz' : (z.1, z.2.1, false, z.2.2.2) = z := by
      have hd : z.2.2.1 = false := hl.1
      rw [← hd]
    rw [hz', N42_1RecordOperations.linePiece_eq] at hstep
    obtain ⟨h1, h2, h3⟩ := tail_word hk htop hpw' hl2 hcum' hξ0 (fun p hp => (hlt p hp).le)
    rw [← hb, ← hzw] at h1 h2 h3
    exact ⟨_, _, h1, h2, h3, hstep⟩
  -- the bad stage
  set A : CodedCursor × CodedCursor × HField → Stage :=
    fun p => sampleStage (k, p.2.1.2.1, p.2.2) with hA
  set Bad : Set (CodedCursor × CodedCursor × HField) := {p | p.1 ∈ Good ∧ ((A p).life ≠ ⊤ ∨
    Curve.ofRaw (PathMeasurable.raw (A p)) ∉ tailReg ∨
    Curve.ofRaw (PathMeasurable.raw (A p)) ∈ N8_2Cap.MeetsBall (-farOf p.1) R)} with hBad
  have hfm : Measurable farOf := measurable_lastMark.fst
  have hBadm : MeasurableSet Bad := by
    have hAm : Measurable A := N7_3Base.sampler_sampleStage.1.comp
      (measurable_const.prodMk
        ((hwm.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))
    have hγm : Measurable fun p => Curve.ofRaw (PathMeasurable.raw (A p)) :=
      PathMeasurable.measurable_path'.comp hAm
    have h1 : MeasurableSet {p | (A p).life ≠ ⊤} :=
      ((PathMeasurable.measurable_life.comp hAm) (measurableSet_singleton ⊤)).compl
    have h2 : MeasurableSet {p | Curve.ofRaw (PathMeasurable.raw (A p)) ∉ tailReg} :=
      (hγm measurableSet_tailReg).compl
    have h3 : MeasurableSet {p | Curve.ofRaw (PathMeasurable.raw (A p)) ∈
        N8_2Cap.MeetsBall (-farOf p.1) R} :=
      by
        have hXm : Measurable fun p : CodedCursor × CodedCursor × HField => -farOf p.1 :=
          (hfm.comp measurable_fst).neg
        exact tail_meet_preimage R hXm hγm
    exact (hGoodm.preimage measurable_fst).inter (h1.union (h2.union h3))
  set Ev : Set HField := {h | s h ∈ S ∧ (r h).1.2.2.1 = false} with hEv
  set Φ : HField → CodedCursor × CodedCursor × HField := fun h => (s h, (r h).1, (r h).2) with hΦ
  have hΦm : Measurable Φ :=
    hsm.prodMk ((measurable_fst.comp hrm).prodMk (measurable_snd.comp hrm))
  have hbs : Measurable fun h => bnd n (dropCur (s h)) := (hbm n).comp hdm
  set J : ℝ≥0∞ := ∫⁻ h, bnd n (dropCur (s h)) ∂P with hJ
  have hJle : J ≤ I n + δ n := by
    have h := hT1 (bnd n) (hbm n) (hb1 n)
    rw [lintegral_map (hbm n) hdm, lintegral_map (hbm n) hom] at h
    exact h
  have hN1 : P {h | s h ∉ Good} ≤ δ n + δ n := by
    have hsub : {h | s h ∉ Good} ⊆ {h | ¬ (FarInv (c n) (s h) ∧ LastFar b (s h))} ∪
        (fun h => dropCur (s h)) ⁻¹' G0ᶜ := by
      intro h hh
      by_cases h1 : FarInv (c n) (s h) ∧ LastFar b (s h)
      · exact Or.inr fun h2 => hh ⟨h2, h1⟩
      · exact Or.inl h1
    have h2 : P ((fun h => dropCur (s h)) ⁻¹' G0ᶜ) ≤ δ n := by
      have h := hT1 (G0ᶜ.indicator 1) (measurable_one.indicator hG0.compl)
        (fun x => indicator_le_self' (fun _ _ => zero_le) x)
      rw [lintegral_indicator_one hG0.compl, lintegral_indicator_one hG0.compl,
        Measure.map_apply hdm hG0.compl, Measure.map_apply hom hG0.compl] at h
      have h0 : Q (origState k w m ⁻¹' G0ᶜ) = 0 :=
        measure_mono_null (fun h (hh : h ∈ origState k w m ⁻¹' G0ᶜ)
          (hc : origState k w m h ∈ G0 ∧ CodeGeom k w (origState k w m h)) => hh hc.1)
          (ae_iff.1 hG0ae)
      rw [h0, zero_add] at h
      exact h
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hbad h2))
  have hN3 : P {h | s h ∈ Good ∧ ¬ 8 * R < -g (c n) (s h).1} ≤ J := by
    have hsub : {h | s h ∈ Good ∧ ¬ 8 * R < -g (c n) (s h).1} ⊆
        {h | 1 ≤ bnd n (dropCur (s h))} := by
      rintro h ⟨-, hh⟩
      show 1 ≤ bnd n (dropCur (s h))
      have e : (dropCur (s h)).1 = (s h).1 := rfl
      simp only [hbnd, e, if_neg hh, le_refl]
    refine (measure_mono hsub).trans ?_
    have h := mul_meas_ge_le_lintegral (μ := P) hbs 1
    rwa [one_mul] at h
  have hN4 : P (Φ ⁻¹' Bad ∩ Ev) ≤ J := by
    have hEvm : MeasurableSet Ev := by
      have h1 : Measurable fun h => (r h).1.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hrm)))
      exact (hsm hS).inter (h1 (measurableSet_singleton false))
    have hmk := tail_markov hk hWv hS (G := Bad.indicator 1)
      (measurable_one.indicator hBadm) m s r hsS (fun h => rfl)
    have hl : ∫⁻ h in Ev, Bad.indicator 1 (s h, (r h).1, (r h).2) ∂P = P (Φ ⁻¹' Bad ∩ Ev) := by
      have e : (fun h => Bad.indicator (1 : CodedCursor × CodedCursor × HField → ℝ≥0∞) (s h, (r h).1, (r h).2)) =
          (Φ ⁻¹' Bad).indicator 1 := rfl
      rw [e, lintegral_indicator_one (hBadm.preimage hΦm),
        Measure.restrict_apply (hBadm.preimage hΦm)]
    rw [← hl, hmk]
    refine le_trans (setLIntegral_mono hbs fun h _ => ?_) (setLIntegral_le_lintegral _ _)
    by_cases hz : s h ∈ Good
    swap
    · have e : (fun y => Bad.indicator (1 : CodedCursor × CodedCursor × HField → ℝ≥0∞) (s h, (r h).1, y)) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem (fun hh => hz hh.1) _
      rw [e, lintegral_zero]
      exact zero_le
    obtain ⟨hg1, hξ0, hst⟩ := hfacts (s h) hz
    obtain ⟨y', u, hu1, hu2, hu3, hstep⟩ := hst ((holdOn S k)^[m] (startState k W h)).2
    have hrh : (r h).1 = (compCode ((s h).1, translateCode (farOf (s h))), u, false,
        (s h).2.2.2.join (mapCurve (s h).1 (linePiece 0 (farOf (s h))))) := by
      have e : (holdOn S k)^[m] (startState k W h) =
          (s h, ((holdOn S k)^[m] (startState k W h)).2) := Prod.ext (hsS h).symm rfl
      show (stepCode k .left ((holdOn S k)^[m] (startState k W h))).1 = _
      rw [e, hstep]
    have hu : (r h).1.2.1 = u := by rw [hrh]
    set X : ℝ := -farOf (s h) with hX
    set V : Set HField := {y | (sampleStage (k, u, y)).life ≠ ⊤ ∨
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, u, y))) ∉ tailReg ∨
      Curve.ofRaw (PathMeasurable.raw (sampleStage (k, u, y))) ∈ N8_2Cap.MeetsBall X R} with hV
    have hle : ∫⁻ y, Bad.indicator 1 (s h, (r h).1, y) ∂((r h).1.2.1.field k) ≤
        (u.field k) V := by
      rw [hu]
      refine le_trans (lintegral_mono fun y => ?_) (lintegral_indicator_one_le V)
      by_cases hy : (s h, (r h).1, y) ∈ Bad
      · have hyV : y ∈ V := by
          have h2 := hy.2
          simp only [hA, hu] at h2
          exact h2
        rw [indicator_of_mem hy, indicator_of_mem hyV]
        exact le_rfl
      · rw [indicator_of_notMem hy]
        exact zero_le
    refine hle.trans ?_
    have hbs' := tail_bad_stage hk hu1 hu2 hu3 hCb (X := X) hR
    have e : (dropCur (s h)).1 = (s h).1 := rfl
    have eX : X = -g (c n) (s h).1 := by rw [hX, hg1]
    simp only [hbnd, e, ← eX]
    exact hbs'
  have hsub : {h | ¬ FarTail R (c n) (s h)
        (codedArc k .left (passWord k .left W) (m + 2) h)} ⊆
      {h | s h ∉ Good} ∪ ({h | s h ∈ Good ∧ ¬ 8 * R < -g (c n) (s h).1} ∪ (Φ ⁻¹' Bad ∩ Ev)) := by
    intro h hh
    by_cases hz : s h ∈ Good
    swap
    · exact Or.inl hz
    by_cases h8 : 8 * R < -g (c n) (s h).1
    swap
    · exact Or.inr (Or.inl ⟨hz, h8⟩)
    refine Or.inr (Or.inr ?_)
    obtain ⟨hg1, hξ0, hst⟩ := hfacts (s h) hz
    obtain ⟨y', u, hu1, hu2, hu3, hstep⟩ := hst ((holdOn S k)^[m] (startState k W h)).2
    have e : (holdOn S k)^[m] (startState k W h) =
        (s h, ((holdOn S k)^[m] (startState k W h)).2) := Prod.ext (hsS h).symm rfl
    have hrh : r h = ((compCode ((s h).1, translateCode (farOf (s h))), u, false,
        (s h).2.2.2.join (mapCurve (s h).1 (linePiece 0 (farOf (s h))))), y') := by
      show stepCode k .left ((holdOn S k)^[m] (startState k W h)) = _
      rw [e, hstep]
    have hEvh : h ∈ Ev := by
      exact ⟨hz.1.1, by rw [hrh]⟩
    refine ⟨⟨hz, ?_⟩, hEvh⟩
    have eA : A (Φ h) = sampleStage (k, u, y') := by
      simp only [hA, hΦ, hrh]
    have efar : farOf (Φ h).1 = farOf (s h) := rfl
    rw [eA, efar]
    by_contra hc
    push Not at hc
    obtain ⟨hlife, hreg, hmeet⟩ := hc
    apply hh
    have hξR : farOf (s h) < -R := by
      rw [hg1]
      linarith
    obtain ⟨q, hq, hjoin⟩ := tail_glue (F := (s h).1) (past := (s h).2.2.2) hξ0 hR hξR hreg hmeet
      hz.1.2.2.2.1
    refine ⟨hz.1.1, hz.2.1, q, hq, ?_⟩
    rw [← hjoin]
    obtain ⟨j, hj, hidx⟩ := tail_hold_index S k (startState k W h) m
    have h2 : (stepCode k .left)^[2] ((holdOn S k)^[m] (startState k W h)) =
        ((compCode ((s h).1, translateCode (farOf (s h))), u, true,
          ((s h).2.2.2.join (mapCurve (s h).1 (linePiece 0 (farOf (s h))))).join
            (mapCurve (compCode ((s h).1, translateCode (farOf (s h))))
              (Curve.ofRaw (PathMeasurable.raw (sampleStage (k, u, y')))))), y') := by
      show stepCode k .left (stepCode k .left ((holdOn S k)^[m] (startState k W h))) = _
      have hr' : stepCode k .left ((holdOn S k)^[m] (startState k W h)) = r h := rfl
      rw [hr', hrh]
      exact N7_3OnePass.stepCode_top hu1.1 hlife
    have harc : (stepCode k .left)^[m+2] (startState k W h) =
        (stepCode k .left)^[2] ((holdOn S k)^[m] (startState k W h)) := by
      have e1 : m + 2 = (m - j) + (2 + j) := by omega
      rw [e1, Function.iterate_add_apply, Function.iterate_add_apply, ← hidx]
      exact tail_iterate_done k (by rw [h2]) _
    show ((stepCode k .left)^[m+2] (startState k W h)).1.2.2.2 = _
    rw [harc, h2]
  have h1 := measure_mono (μ := P) hsub
  refine h1.trans ((measure_union_le _ _).trans (add_le_add hN1 ?_))
  exact (measure_union_le _ _).trans (add_le_add (hN3.trans hJle) (hN4.trans hJle))

end IGBlueprint.Lib.N8_2Arc
