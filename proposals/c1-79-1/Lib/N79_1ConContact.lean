import IGBlueprint.Lib.N79_1ConMeetJoin
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_2EntryAvoid
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N27_4LocalRecMeas
import InteractingSLE.Spec.Supplement.ThresholdVisit
import InteractingSLE.Spec.Supplement.RLCGJump

/-! # Node 79.1: `ContactOffMarks`

A chordal word line passes through a fixed real point only if it ends there; so no rational edge line passes through a
fixed point of the inner edge and goes on. -/

set_option autoImplicit false
noncomputable section

namespace InteractingSLE.RLC

open MeasureTheory Filter Set Topology Finset GB7a
open scoped NNReal ENNReal
open QuantumZipper (H)

section Path

variable {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}

/-- A positive point with weight `≤ −2` up to and including it is not visited before the lifetime. -/
theorem not_visit_point_right (h : Sec2.IsForcePath xL xR ρL ρR w vL vR ζ)
    (hord : IsOrderedForceWord xL xR) (hη : IsGeneratingTrace w ζ η)
    (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ}) {y : ℝ} (hy : 0 < y)
    (hS : ∑ i ∈ univ.filter (fun i => xR i ≤ y), ρR i ≤ -2) :
    ¬ ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ∧ η t = y := by
  have hne : (univ.filter (fun i => xR i ≤ y)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e
    rw [e, Finset.sum_empty] at hS
    linarith
  set k := (univ.filter (fun i => xR i ≤ y)).max' hne with hk
  have hky : xR k ≤ y := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have hkmax : ∀ j, xR j ≤ y → j ≤ k := fun j hj => Finset.le_max' _ j (Finset.mem_filter.2 ⟨mem_univ _, hj⟩)
  have efil : univ.filter (fun i => xR i ≤ xR k) = univ.filter (fun i => xR i ≤ y) := by
    refine Finset.filter_congr fun i _ => ⟨fun hi => hi.trans hky, fun hi => ?_⟩
    exact hord.2.2.1 (hkmax i hi)
  have hne' : (insert (y+1) ((univ.filter (fun i => y < xR i)).image xR)).Nonempty := insert_nonempty _ _
  obtain ⟨a', hya, ha'⟩ : ∃ a' : ℝ, y < a' ∧ ∀ j, y < xR j → a' ≤ xR j := by
    refine ⟨(insert (y+1) ((univ.filter (fun i => y < xR i)).image xR)).min' hne', ?_, fun j hj => ?_⟩
    · rw [Finset.lt_min'_iff]
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · linarith
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
        exact (Finset.mem_filter.1 hi).2
    · exact Finset.min'_le _ (xR j) (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, rfl⟩))
  have hnext : ∀ j, xR k < xR j → a' ≤ xR j := by
    intro j hj
    rcases le_or_gt (xR j) y with h1 | h1
    · exact absurd (hord.2.2.1 (hkmax j h1)) (not_le.2 hj)
    · exact ha' j h1
  have hS' : ∑ i ∈ univ.filter (fun i => xR i ≤ xR k), ρR i ≤ -2 := by rw [efil]; exact hS
  rcases hky.lt_or_eq with hlt | heq
  · rintro ⟨t, ht, he⟩
    exact not_visit_right h hord hη hinj hnext hS' ⟨t, ht, y, ⟨hlt, hya⟩, he⟩
  · have := not_visit_mark_right h hord hη hinj (heq ▸ hy) (heq ▸ hya) hnext hS'
    rwa [heq] at this

/-- The same on the left. -/
theorem not_visit_point_left (h : Sec2.IsForcePath xL xR ρL ρR w vL vR ζ)
    (hord : IsOrderedForceWord xL xR) (hη : IsGeneratingTrace w ζ η)
    (hinj : InjOn η {t | (t : ℝ≥0∞) ≤ ζ}) {y : ℝ} (hy : 0 < y)
    (hS : ∑ i ∈ univ.filter (fun i => -y ≤ xL i), ρL i ≤ -2) :
    ¬ ∃ t : ℝ≥0, (t : ℝ≥0∞) < ζ ∧ η t = ((-y : ℝ) : ℂ) := by
  rintro ⟨t, ht, he⟩
  have hinj' : InjOn (fun t => LP.reflectC (η t)) {t | (t : ℝ≥0∞) ≤ ζ} := fun s hs t ht hst => by
    have := congrArg LP.reflectC hst
    simp only [LP.reflectC_reflectC] at this
    exact hinj hs ht this
  have e : univ.filter (fun i => (-xL) i ≤ y) = univ.filter (fun i => -y ≤ xL i) :=
    Finset.filter_congr fun i _ => by
      simp only [Pi.neg_apply]
      constructor <;> intro hh <;> linarith
  refine not_visit_point_right h.reflect (isOrderedForceWord_reflect hord) (LP.isGeneratingTrace_reflect hη) hinj'
    hy (by rw [e]; exact hS) ⟨t, ht, ?_⟩
  rw [he]
  simp [LP.reflectC]

end Path

end InteractingSLE.RLC

namespace IGBlueprint.Root79Line2

open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_4ChartLaw
open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1
  IGBlueprint.Root79Tail IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N62_7Fin
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open QuantumZipper InteractingSLE
open scoped NNReal ENNReal Real Classical

/-- A chordal word line avoids a real point beyond which the word is still above the critical value. -/
theorem word_avoid' {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) (s : Side) {R : ℝ} (hR : 0 < R)
    (hc : crit k < w.cum s R) : ∀ᵐ c ∂chordal k w, realPt (s.sign*R) ∉ c.trace := by
  have hw' := N6_3.ordered_more hw
  have hc' : crit k < (N6_3.seeded w).cum s R := by rwa [N6_3.cum_more]
  rw [← N6_3.chordal_more hk.1 hw]
  cases s
  · have := N5_2.ae_chordal_avoid_left_mark hk hw' hR ⟨⟨0, by simp [N6_3.seeded]⟩, by
      simpa [N6_3.seeded, Word.xL] using hR⟩ hc'
    simpa [Side.sign] using this
  · have := N5_2.ae_chordal_avoid_right_mark hk hw' hR ⟨⟨0, by simp [N6_3.seeded]⟩, by
      simpa [N6_3.seeded, Word.xR] using hR⟩ hc'
    simpa [Side.sign] using this

/-- A chordal word line passes through a fixed real point only if it ends there. -/
theorem chordal_end {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) (s : Side) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ c ∂chordal k w, c.Simple ∧ (realPt (s.sign*R) ∈ c.trace → c.finish = realPt (s.sign*R)) := by
  refine (N5_2.ae_chordal_simple_ready hk hw).and ?_
  by_cases hc : crit k < w.cum s R
  · filter_upwards [word_avoid' hk hw.1 s hR hc] with c h1 h2
    exact absurd h2 h1
  have hcum : w.cum s R ≤ -2 := by
    have : crit k < -2 := by
      unfold crit
      linarith [hk.2]
    linarith [not_lt.1 hc]
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hXm := hRun.1
  have hInj := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hRun
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hk.1 hw.1
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal k w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hk.1 hw.1) hXm.aemeasurable
  rw [he]
  have hfm : Measurable fun c : Curve => c.finish :=
    IGBlueprint.Lib.N27_4.measurable_curve_run_uncurry.comp (measurable_const.prodMk measurable_id (f := fun _ => (1:ℝ)))
  have hms : MeasurableSet {c : Curve | realPt (s.sign*R) ∈ c.trace → c.finish = realPt (s.sign*R)} := by
    have : {c : Curve | realPt (s.sign*R) ∈ c.trace → c.finish = realPt (s.sign*R)}
        = {c : Curve | realPt (s.sign*R) ∈ c.trace}ᶜ ∪ (fun c : Curve => c.finish) ⁻¹' {realPt (s.sign*R)} := by
      ext c
      simp [imp_iff_not_or]
    rw [this]
    exact (N15_3.measurableSet_mem_trace' _).compl.union (hfm (measurableSet_singleton _))
  apply (ae_map_iff hX hms).2
  obtain ⟨-,⟨F,B,hP,hE⟩,hgen⟩ := hRun
  have hord := hw.1
  filter_upwards [hInj,hgen,hE.2.2.2.2] with ω hi hg hp hmem
  obtain ⟨t,ht,he'⟩ := N5_2.finite_point_of_stage_trace hg.2 hmem
  have hnot : ¬ (t:ℝ≥0∞) < (X ω).life := by
    intro hlt
    cases s
    · have hS : ∑ i ∈ Finset.univ.filter (fun i => -R ≤ w.xL i), w.ρL i ≤ -2 := by
        change (∑ i : Fin w.left.length, if |w.xL i| ≤ R then w.ρL i else 0) ≤ -2 at hcum
        rw [Finset.sum_filter]
        refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hcum
        have : -R ≤ w.xL i ↔ |w.xL i| ≤ R := by
          rw [abs_of_nonpos (hord.2.1 i)]
          constructor <;> intro hh <;> linarith
        simp only [this]
      refine InteractingSLE.RLC.not_visit_point_left hp.isForcePath hord hg.2.1 hi hR hS ⟨t, hlt, ?_⟩
      simpa [Side.sign] using he'
    · have hS : ∑ i ∈ Finset.univ.filter (fun i => w.xR i ≤ R), w.ρR i ≤ -2 := by
        change (∑ i : Fin w.right.length, if |w.xR i| ≤ R then w.ρR i else 0) ≤ -2 at hcum
        simp_rw [abs_of_nonneg (hord.2.2.2 _)] at hcum
        rw [Finset.sum_filter]
        exact hcum
      refine InteractingSLE.RLC.not_visit_point_right hp.isForcePath hord hg.2.1 hi hR hS ⟨t, hlt, ?_⟩
      simpa [Side.sign] using he'
  have htl : (t:ℝ≥0∞) = (X ω).life := le_antisymm ht (not_lt.1 hnot)
  have hlife : (X ω).life ≠ ⊤ := by rw [← htl]; exact ENNReal.coe_ne_top
  have htn : (X ω).life.toNNReal = t := by rw [← htl, ENNReal.toNNReal_coe]
  show (X ω).path.finish = _
  rw [N6_3Fin.path_finish_eq hg.2]
  unfold Stage.endPoint
  rw [if_neg hlife, htn, he']
  rfl

/-- The same for the line of a step datum, started at `x`. -/
theorem line_end {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) (x θ : ℝ) (hw : (b.word k x θ).ready)
    (s : Side) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ g ∂b.law, (b.line k x θ g).Simple ∧ (pt ((x + s.sign*R : ℝ) : ℂ) ∈ (b.line k x θ g).trace →
      (b.line k x θ g).finish = pt ((x + s.sign*R : ℝ) : ℂ)) := by
  obtain ⟨h', hlaw, e⟩ := N79Edges.line_graph hk.1 hb x θ
  have hg := N15_6.hasLawOn_graphPath hk.1 hw.1
  have h1 : ∀ᵐ f ∂(b.word k x θ).field k, (graphPath k (b.word k x θ) f).Simple ∧
      (realPt (s.sign*R) ∈ (graphPath k (b.word k x θ) f).trace →
        (graphPath k (b.word k x θ) f).finish = realPt (s.sign*R)) := by
    have := chordal_end hk hw s hR
    rw [← hg.2] at this
    exact ae_of_ae_map hg.1 this
  rw [← hlaw.2] at h1
  filter_upwards [ae_of_ae_map hlaw.1 h1] with g hg1
  rw [e g]
  set c := graphPath k (b.word k x θ) (h' g)
  have hcont : Continuous (translate x) := by
    unfold translate atInfinity
    exact (Homeomorph.addRight (x : ℂ)).onePointCongr.continuous
  have hinj : Function.Injective (translate x) := by
    unfold translate atInfinity
    exact (Homeomorph.addRight (x : ℂ)).onePointCongr.injective
  have hz : translate x (realPt (s.sign*R)) = pt ((x + s.sign*R : ℝ) : ℂ) := by
    show ((((s.sign*R : ℝ) : ℂ) + (x:ℂ) : ℂ) : Sph) = ((((x + s.sign*R : ℝ)) : ℂ) : Sph)
    push_cast
    rw [add_comm]
  refine ⟨N7_4Fin.simple_map' hg1.1 hcont.continuousOn hinj.injOn, fun hmem => ?_⟩
  rw [N30_2Trace.trace_map _ hcont] at hmem
  obtain ⟨z, hzc, ez⟩ := hmem
  have : z = realPt (s.sign*R) := hinj (by rw [ez, hz])
  rw [N62_6Fin.finish_map' hcont.continuousOn, hg1.2 (this ▸ hzc), hz]

/-- A rational edge line of line 2 is simple, and passes through a fixed point of the line other than its root only if it
ends there. -/
theorem rawLine_end (p : PairParameters) (hp : p.good) (J : AnnularCut) (hJ : J.marked) :
    ∀ᵐ h ∂J.gaussian p, ∀ c ε x : ℚ, J.refOk p true (.inr (c,ε,(x:ℝ))) →
      (J.rawLine p true c ε x h).Simple ∧ (J.rawLine p true c ε x h).run 0 = pt ((-(x:ℝ) : ℝ) : ℂ) ∧
      (∀ t ∈ unitInterval, ∃ u : ℂ, (J.rawLine p true c ε x h).run t = pt u) ∧ ∀ n : ℤ, (x:ℝ) ≠ J.force + fullTurn*n →
        pt ((-(J.force + fullTurn*n) : ℝ) : ℂ) ∈ (J.rawLine p true c ε x h).trace →
        (J.rawLine p true c ε x h).finish = pt ((-(J.force + fullTurn*n) : ℝ) : ℂ) := by
  have hF := edgeFacts_marked p J hJ
  have w := edgeWords p J hp true
  have hk : flowing p.q := hp.1
  rw [ae_all_iff]; intro c
  rw [ae_all_iff]; intro ε
  rw [ae_all_iff]; intro x
  by_cases hok : J.refOk p true (.inr (c,ε,(x:ℝ)))
  swap
  · exact Eventually.of_forall fun _ h => absurd h hok
  obtain ⟨hε, h2, hy, -, hready⟩ := id hok
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have endOne : ∀ n : ℤ, ∀ᵐ h ∂J.gaussian p, (x:ℝ) ≠ J.force + fullTurn*n →
      pt ((-(J.force + fullTurn*n) : ℝ) : ℂ) ∈ (J.rawLine p true c ε x h).trace →
      (J.rawLine p true c ε x h).finish = pt ((-(J.force + fullTurn*n) : ℝ) : ℂ) := by
    intro n
    set y0 := J.force + fullTurn*n with hy0
    by_cases hne : (x:ℝ) = y0
    · exact Eventually.of_forall fun _ h => absurd hne h
    obtain ⟨s, R, hR, hRx⟩ : ∃ (s : Side) (R : ℝ), 0 < R ∧ -(x:ℝ) + s.sign*R = -y0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨.left, y0 - x, by linarith, by simp [Side.sign]; ring⟩
      · exact ⟨.right, x - y0, by linarith, by simp [Side.sign]; ring⟩
    have hFv := Classical.epsilon_spec (w.member c ε x hok)
    set F := Classical.epsilon (J.EdgeVersion p true c ε x) with hFd
    have hb := edgeSteps_spec p J c hε'
    have hav := line_end hk hb.1 (-(x:ℝ)) (pathAngle p true) hready s hR
    rw [hRx] at hav
    refine edge_ae p J hF (m := c) (R := ε) (ρ := 2*(ε : ℝ)) hε' (by linarith) h2.le _ hb.1
      (G := ((J.edgeSteps p c ε).changes : Set ℝ)) (Finset.finite_toSet _) (fun t ht htG => ?_)
      (Q := fun f => (x:ℝ) ≠ y0 → pt ((-y0 : ℝ) : ℂ) ∈ (F f).trace → (F f).finish = pt ((-y0 : ℝ) : ℂ)) ?_
    · have h3 := abs_lt.1 ht
      rw [hb.2 t htG, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2])]
    · filter_upwards [hFv.2, hav] with g h1 h3 _ hmem
      rw [h1] at hmem ⊢
      set L := (J.edgeSteps p c ε).line p.q (-(x:ℝ)) (pathAngle p true) g with hL
      set C : Set Sph := (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ+((c:ℝ):ℂ)‖ < ((ε:ℚ):ℝ)})ᶜ with hC
      have hτ : L.firstTime C ∈ Icc (0:ℝ) 1 := N15_3G1Cut.firstTime_mem L C
      have htr : pt ((-y0 : ℝ) : ℂ) ∈ L.run '' Icc 0 (L.firstTime C) := N15_3G1Cut.trace_through_subset L C hmem
      have hfin : L.finish = pt ((-y0 : ℝ) : ℂ) :=
        h3.2 (image_mono (Icc_subset_Icc_right hτ.2) htr)
      obtain ⟨σ, hσ, eσ⟩ := htr
      have hσ1 : σ = 1 := h3.1 ⟨hσ.1, hσ.2.trans hτ.2⟩ unitInterval.one_mem (eσ.trans hfin.symm)
      have hτ1 : L.firstTime C = 1 := le_antisymm hτ.2 (hσ1 ▸ hσ.2)
      have : (L.through C).finish = L.run (L.firstTime C) := N47_3Fin.run_part_one L 0 _
      refine this.trans ?_
      rw [hτ1]
      exact hfin
  filter_upwards [line_ae p J hF true w c ε x hok, ae_all_iff.2 endOne] with h l a1 _
  refine ⟨l.1, l.2.1, fun t ht => ?_, a1⟩
  obtain ⟨u, -, eu⟩ := l.2.2 t ht
  exact ⟨u, eu.symm⟩

/-- A line of a cut does not pass through a point `i(J.force + 2πn)` of the inner edge at an interior time. -/
theorem contactOffMarks (p : PairParameters) (hp : p.good) : ContactOffMarks p := by
  intro J hJ _
  filter_upwards [rawLine_end p hp J hJ] with h hq K hK t ht hbase n _ him
  set y0 := J.force + fullTurn*n with hy0
  have et : K.run t = pt ((y0:ℂ)*Complex.I) := by
    obtain ⟨z, hz, ez⟩ := id hbase
    rw [← ez] at him ⊢
    change z.im = y0 at him
    have hz' : z.re = 0 := hz
    have : z = (y0:ℂ)*Complex.I := by
      apply Complex.ext
      · simp [hz']
      · simp [him]
    rw [this]
  have htI : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨c, ε, y, a, b, hε, h2, hyc, hcase, hready, htb, hb1, hsub⟩ := hK.2.2.2.2.2 t htI hbase
  rcases hcase with ⟨h', -, -⟩ | ⟨ha, hat, x, rfl⟩
  · exact ht.1.ne' h'
  have ok : J.refOk p true (.inr (c,ε,(x:ℝ))) := ⟨hε, h2, hyc, Or.inr ⟨x, rfl⟩, hready⟩
  obtain ⟨hs, hstart, hfinite, hend⟩ := hq c ε x ok
  set E := J.rawLine p true c ε x h with hE
  set g : Sph → Sph := fun z => pt (-Complex.I*value z) with hg
  have hEd : J.edgeLine p true c ε x h = E.map g := rfl
  have hfin : ∀ z ∈ E.trace, ∃ w : ℂ, z = pt w := by
    rintro _ ⟨s, hs', rfl⟩
    exact hfinite s hs'
  have hgc : ContinuousOn g E.trace := by
    have : ContinuousOn value E.trace := by
      refine continuousOn_of_forall_continuousAt fun z hz => ?_
      obtain ⟨w, rfl⟩ := hfin z hz
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul this)
  have hgi : InjOn g E.trace := by
    intro z1 h1 z2 h2 e
    obtain ⟨w1, rfl⟩ := hfin z1 h1
    obtain ⟨w2, rfl⟩ := hfin z2 h2
    have := OnePoint.coe_injective e
    change -Complex.I*w1 = -Complex.I*w2 at this
    rw [mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) this]
  have hEs : (E.map g).Simple := N7_4Fin.simple_map' hs hgc hgi
  have htr : pt ((y0:ℂ)*Complex.I) ∈ (K.part a b).trace := by
    rw [N15_1.trace_part K ha.le (hat.trans htb).le hb1.le]
    exact ⟨t, ⟨hat.le, htb.le⟩, et⟩
  have hsubtr : (K.part a b).trace ⊆ (E.map g).trace := by
    obtain ⟨u, hu, v, hv, e⟩ := hsub
    rw [hEd] at e
    rw [← e]
    exact N30_1Subparts.trace_part_subset hu.1 hv.1 hv.2
  have hg0 : g (pt ((-y0 : ℝ) : ℂ)) = pt ((y0:ℂ)*Complex.I) := by
    show ((-Complex.I*((-y0 : ℝ) : ℂ) : ℂ) : Sph) = _
    push_cast
    rw [show -Complex.I * -(y0:ℂ) = (y0:ℂ)*Complex.I by ring]
    rfl
  by_cases hxy : (x:ℝ) = y0
  swap
  · have h1 := hsubtr htr
    rw [N62_6Fin.trace_map' hgc] at h1
    obtain ⟨z, hz, ez⟩ := h1
    obtain ⟨w, rfl⟩ := hfin z hz
    have : w = ((-y0 : ℝ) : ℂ) := by
      have h3 := OnePoint.coe_injective ez
      change -Complex.I*w = (y0:ℂ)*Complex.I at h3
      apply mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero)
      rw [h3]; push_cast; ring
    have hEfin := hend n hxy (this ▸ hz)
    have h1' : (E.map g).run 1 = pt ((y0:ℂ)*Complex.I) := by
      have h4 : (E.map g).finish = g E.finish := N62_6Fin.finish_map' hgc
      change (E.map g).run 1 = g E.finish at h4
      rw [h4, hEfin, hg0]
    obtain ⟨m, _, mi, mm, me⟩ := sub_mono hK.1 hEs ha.le (hat.trans htb) hb1.le (hEd ▸ hsub)
    have htm : t ∈ Icc a b := ⟨hat.le, htb.le⟩
    have hbm : b ∈ Icc a b := right_mem_Icc.2 (hat.trans htb).le
    have hlt := mi htm hbm htb
    have : m t = 1 := hEs (mm htm) unitInterval.one_mem (by rw [me t htm, et, h1'])
    linarith [(mm hbm).2]
  -- the line starts at the point, so `K.part a b` begins there, before `t`
  obtain ⟨u, hu, v, hv, e⟩ := hsub
  rw [hEd] at e
  have hE0 : (E.map g).run 0 = pt ((y0:ℂ)*Complex.I) := by
    have h1 : (E.map g).start = g E.start := N62_6Fin.start_map' hgc
    change (E.map g).run 0 = g (E.run 0) at h1
    rw [h1, hstart, hxy, hg0]
  have hu0 : u = 0 := by
    have h1 := htr
    rw [← e, N15_1.trace_part _ hu.1 hv.1 hv.2] at h1
    obtain ⟨s, hs', es⟩ := h1
    have : s = 0 := hEs ⟨hu.1.trans hs'.1, hs'.2.trans hv.2⟩ unitInterval.zero_mem (es.trans hE0.symm)
    exact le_antisymm (this ▸ hs'.1) hu.1
  have hab0 : (K.part a b).run 0 = K.run a := N47_3Fin.run_part_zero K a b
  have hu0' : ((E.map g).part u v).run 0 = (E.map g).run u := N47_3Fin.run_part_zero _ u v
  rw [e, hab0, hu0, hE0, ← et] at hu0'
  have := hK.1 ⟨ha.le, (hat.trans htb).le.trans hb1.le⟩ ⟨htI.1, htI.2.le⟩ hu0'
  exact hat.ne this

end IGBlueprint.Root79Line2
