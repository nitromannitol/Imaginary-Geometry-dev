import IGBlueprint.Lib.N78_1FinGeo
import IGBlueprint.Lib.N75_0Fin
import IGBlueprint.Lib.N77_1FinHeld
import IGBlueprint.Lib.N78_StubHull
import IGBlueprint.Lib.N78_RingDepth
import IGBlueprint.Lib.N78_CrossPath
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N77_5RayMeas
import IGBlueprint.Lib.N77_5Tips

/-! Root of `Observed.cuts` (`IGBlueprint.E3.cuts`, `PiecesE4.lean) of node 78.1. By s1.

Open pieces and suppliers (all us).
* `tip_off`: the second path misses the tip of the first at a fixed capacity. 27.1, 77.x.
* `cut_depth`: the stubs of large negative capacity lie in the region and their modulus is large.
    Ring moduli.
* `lift_raw`: lem:singlestub (IG.tex 34576, 35760): the crossing piece of each path has a simple
    lift to the closed
  strip from its mark. The first path from `PlaneRay.step`,
      the second from the chords in the lenses.
* `lift_land`: one turn `n` moves both lifts into their receivers,
    in the right order (IG.tex 35461-35485).
Proved here: the exit point of the region, a turn of driver and force,
    and the glue with E1 (`cut_of_stub`) and E2 (`crossing_of_lifts`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_CrossPath

/-- A cut with driver and force moved `n` turns. -/
def cutTurn (I : AnnularCut) (n : ℤ) : AnnularCut :=
  { I with driver := I.driver + n * fullTurn, force := I.force + n * fullTurn }

/-- What E1 gives. -/
def E1Cut (o : OuterObservation) (x : DirectedPair) (s : ℝ) (I : AnnularCut) : Prop :=
  I.outer = o ∧ I.stub = orderedPrefix x.1 s ∧ I.time = s ∧ I.marked ∧ I.separated ∧ I.stubMark

/-- Lifts of both crossing pieces from the marks of `I`, landing in the receivers and ordered. -/
def Lifts (I : AnnularCut) (x : DirectedPair) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : ℝ, ∃ β₁ β₂ : ℝ → ℂ,
    Lifted I false x.1 a₁ a₂ β₁ ∧ Lifted I true x.2 b₁ b₂ β₂ ∧
    (∀ u ∈ Ioc (0:ℝ) 1, ∀ y ∈ Icc (I.force - fullTurn) I.force, β₁ u ≠ (y : ℂ) * Complex.I) ∧
    Ordering I β₁ β₂

/-- E2. -/
theorem crossProp_of_lifts {I : AnnularCut} (hm : 0 < I.modulus)
    (hmk : I.logPoint (I.driver * Complex.I) = I.stub.finish) {x : DirectedPair} (h : Lifts I x) :
    ∃ B, crossProp I x B := by
  obtain ⟨a₁, a₂, b₁, b₂, β₁, β₂, h₁, h₂, hb, ho⟩ := h
  exact crossing_of_lifts hm hmk h₁ h₂ hb ho

/-- A cut with lifts gives `CutGood`, once the exit point is known. -/
theorem cutGood_of_lifts {o : OuterObservation} {x : DirectedPair} {s : ℝ} {I : AnnularCut}
    (h : E1Cut o x s I) (hl : Lifts I x) (hs : singleTip x.1 s)
    (ht : (orderedPrefix x.1 s).finish ∉ x.2.trace)
    (he : x.1.run (x.1.firstTime (frontier o.region)) ∈ o.paths.1.trace)
    (hp : x.1.run (x.1.firstTime (frontier o.region)) ≠ pole) : CutGood o x s := by
  obtain ⟨hIo, hIs, hIt, hmk, hsep, hst⟩ := h
  have hmk' := hmk
  obtain ⟨-, -, -, hm, -, hd, -⟩ := hmk'
  obtain ⟨B, hB⟩ := crossProp_of_lifts hm hd hl
  exact ⟨hs, ht, ⟨I, hIo, hIs, hIt, hmk, hsep, hst, B, hB⟩, he, hp⟩

/-- The first path leaves the region where it joins the observed line. -/
theorem exit_point {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray} (hB : Base e x γ)
    (hM : (obs e δ x γ).good) :
    x.1.run (x.1.firstTime (frontier (obs e δ x γ).region)) ∈ (obs e δ x γ).paths.1.trace ∧
      x.1.run (x.1.firstTime (frontier (obs e δ x γ).region)) ≠ pole := by
  obtain ⟨hp1, -, -, -, -, -, hj, -⟩ := hB
  obtain ⟨-, -, ⟨y, -, hfin⟩, -, -, -, -, htr, -, -, -, hU, -⟩ := hj false
  set a := aux e x γ false with ha
  set z := a.finish with hz
  set τ := x.1.firstTime {z} with hτ
  have harr : arrive e x γ false = τ := rfl
  have hpr : pr x false = x.1 := rfl
  rw [harr, hpr] at hU
  rw [hpr] at htr
  have hline : (obs e δ x γ).paths.1 = a.join (x.1.part τ 1) := rfl
  set U : Set Sph := (obs e δ x γ).region with hUdef
  have hU' : x.1.run '' Ico 0 τ ⊆ U := hU
  have hcont := IGBlueprint.Lib.N17_2Window.continuous_run x.1
  have hS : IsClosed {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)} :=
    isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  have hSne : {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)}.Nonempty := by
    obtain ⟨t, ht, h⟩ := htr
    exact ⟨t, ht, h⟩
  have hbdd : BddBelow {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)} :=
    ⟨0, fun t ht => ht.1.1⟩
  have hτS : τ ∈ {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)} := by
    have h := hS.csInf_mem hSne hbdd
    have : τ = sInf {t : ℝ | t ∈ unitInterval ∧ x.1.run t ∈ ({z} : Set Sph)} := by
      refine (csInf_insert hbdd hSne).trans ?_
      exact inf_eq_right.2 h.1.2
    rwa [this]
  have hrτ : x.1.run τ = z := hτS.2
  have hpaths : z ∈ (obs e δ x γ).paths.1.trace := by
    rw [hline, IGBlueprint.Lib.N42_1JoinGeometry.trace_join]
    · exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · rw [IGBlueprint.Lib.N1_1J.part_start, hrτ]
  have hzU : z ∉ U := fun h =>
    connectedComponentIn_subset _ _ h (Or.inl hpaths)
  have h0U : pt 0 ∈ U := by
    have hu := hM.2.2.2.1.1
    have h0 : pt 0 ∈ disc := ⟨0, Metric.mem_ball_self one_pos, rfl⟩
    have := hu.2.2.1.mapsTo h0
    rwa [hM.2.2.1] at this
  have hUo : IsOpen U := by
    have : LocallyConnectedSpace Sph := inferInstance
    have hc : IsClosed ((obs e δ x γ).paths.1.trace ∪ (obs e δ x γ).paths.2.trace) :=
      ((isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)).union
        (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _))).isClosed
    exact hc.isOpen_compl.connectedComponentIn
  have h0 : x.1.run 0 = pt 0 := hp1.1
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτS.1.1 fun h => hzU ?_
    rw [← hrτ, ← h, h0]
    exact h0U
  have hcl : z ∈ closure U := by
    rw [← hrτ]
    have hm : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτ0.ne]
      exact ⟨hτ0.le, le_rfl⟩
    exact closure_mono hU' (image_closure_subset_closure_image hcont ⟨τ, hm, rfl⟩)
  have hzf : z ∈ frontier U := by
    rw [hUo.frontier_eq]
    exact ⟨hcl, hzU⟩
  have hF : x.1.firstTime (frontier U) = τ := by
    refine IsLeast.csInf_eq ⟨Or.inr ⟨hτS.1, hrτ ▸ hzf⟩, ?_⟩
    rintro t (rfl | ⟨ht, hf⟩)
    · exact hτS.1.2
    · by_contra hlt
      rw [hUo.frontier_eq] at hf
      exact hf.2 (hU' ⟨t, ⟨ht.1, not_le.1 hlt⟩, rfl⟩)
  rw [hF, hrτ]
  refine ⟨hpaths, ?_⟩
  rw [hfin]
  exact OnePoint.coe_ne_infty _

/-- The second path misses the tip of the first. -/
theorem tip_off (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (s : ℝ) (hs1 : ∀ᵐ x ∂P, singleTip x.1 s) :
    ∀ᵐ x ∂P, (orderedPrefix x.1 s).finish ∉ x.2.trace := by
  have hgeo := geometry_ae p P hp hP u hu
  have hm : Measurable fun A : Curve => pt (IGBlueprint.Lib.N77_5RayMeas.rayη A s) :=
    OnePoint.continuous_coe.measurable.comp
      ((continuous_eval_const s).measurable.comp
        IGBlueprint.Lib.N77_5RayMeas.measurable_rayη)
  have htip : ∀ᵐ x ∂P, x.1 ∈ properCurves → stubGeometry x.1 →
      (orderedPrefix x.1 s).finish = pt (IGBlueprint.Lib.N77_5RayMeas.rayη x.1 s) :=
    Eventually.of_forall fun x hA hg => by
      rw [IGBlueprint.Lib.N77_5RayMeas.rayη_eq hA hg]
      exact IGBlueprint.Lib.N27_1.PrefixState.finish_prefixTo hg.2.1 s
  have h := IGBlueprint.Lib.N77_5Tips.tip_notMem p hp P hP hm.aemeasurable
    (fun A => singleTip A s) (by
      filter_upwards [hgeo, htip] with x hx e hs
      obtain ⟨z, hz, hfin, htimes⟩ := IGBlueprint.Lib.N77_5Tips.tip_data hx.1.1 hx.2.1 hs
      have hmem : (coordinateRay x.1).capTime x.1 s ∈ x.1.times (pt z) := by
        rw [htimes]; rfl
      exact ⟨z, hz, (e hx.1 hx.2.1).symm.trans hfin, ⟨_, hmem.1, hmem.2⟩,
        IGBlueprint.Lib.N77_5Tips.once_of_times htimes⟩)
  filter_upwards [h, hgeo, htip, hs1] with x hx hg e hs
  rw [e hg.1 hg.2.1]
  exact hx hs

/-- A turn keeps the cut. -/
theorem shift_marked {o : OuterObservation} {x : DirectedPair} {s : ℝ} {I : AnnularCut}
    (h : E1Cut o x s I) (n : ℤ) : E1Cut o x s (cutTurn I n) := by
  obtain ⟨ho, hs, ht, hmk, hsep, hst⟩ := h
  set c : ℂ := ((n * fullTurn : ℝ) : ℂ) * Complex.I with hc
  have hper : ∀ z : ℂ, I.logPoint (z + c) = I.logPoint z := by
    intro z
    have h1 : Complex.exp c = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨n, ?_⟩
      simp only [hc, fullTurn]
      push_cast
      ring
    unfold AnnularCut.logPoint
    rw [add_sub_right_comm, Complex.exp_add, h1, mul_one]
  have hdr : ((I.driver + n * fullTurn : ℝ) : ℂ) * Complex.I = (I.driver : ℂ) * Complex.I + c := by
    simp only [hc]; push_cast; ring
  have hsub : I.force + n * fullTurn - (I.driver + n * fullTurn) = I.force - I.driver := by ring
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨e, he, hpre, hr⟩, hfit⟩ := hmk
  have hmk' : (cutTurn I n).marked := by
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ⟨e, he, hpre, ?_⟩, hfit⟩
    · change I.logPoint (((I.driver + n * fullTurn : ℝ) : ℂ) * Complex.I) = I.stub.finish
      rw [hdr, hper]; exact h6
    · change I.force + n * fullTurn - (I.driver + n * fullTurn) ∈ Icc 0 fullTurn
      rw [hsub]; exact h7
    · change Tendsto (fun w => value (e.j I.time (I.logPoint w)))
        (𝓝[I.openStrip] (((I.driver + n * fullTurn : ℝ) : ℂ) * Complex.I)) (𝓝 (cis (e.w I.time)))
      rw [hdr]
      have htr : Tendsto (fun w => w - c) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I + c))
          (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun w => w - c) (𝓝 ((I.driver : ℂ) * Complex.I + c))
              (𝓝 ((I.driver : ℂ) * Complex.I + c - c)) := tendsto_id.sub_const c
          rw [add_sub_cancel_right] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          change (w - c).re ∈ Ioo 0 I.modulus
          have hre : (w - c).re = w.re := by simp [hc]
          rw [hre]; exact hw
      refine (hr.comp htr).congr fun w => ?_
      simp only [Function.comp_apply]
      rw [← hper (w - c), sub_add_cancel]
  refine ⟨ho, hs, ht, hmk', ?_, ?_⟩
  · change I.force + n * fullTurn - (I.driver + n * fullTurn) ∈ Ioo 0 fullTurn
    rw [hsub]; exact hsep
  · obtain ⟨m₁, m₂, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, d⟩ := hst
    have hy : ∀ y : ℝ, I.logPoint ((y : ℂ) * Complex.I) =
        I.logPoint (((y - n * fullTurn : ℝ) : ℂ) * Complex.I) := by
      intro y
      rw [← hper (((y - n * fullTurn : ℝ) : ℂ) * Complex.I)]
      congr 1
      simp only [hc]; push_cast; ring
    have M1 : MapsTo (fun y : ℝ => y - n * fullTurn)
        (Icc (I.driver + n * fullTurn) (I.force + n * fullTurn)) (Icc I.driver I.force) :=
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have M2 : MapsTo (fun y : ℝ => y - n * fullTurn)
        (Icc (I.force + n * fullTurn) (I.driver + n * fullTurn + fullTurn))
        (Icc I.force (I.driver + fullTurn)) :=
      fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have e1 : I.driver + n * fullTurn - n * fullTurn = I.driver := by ring
    have e2 : I.driver + n * fullTurn + fullTurn - n * fullTurn = I.driver + fullTurn := by ring
    have e3 : I.force + n * fullTurn - n * fullTurn = I.force := by ring
    refine ⟨fun y => m₁ (y - n * fullTurn), fun y => m₂ (y - n * fullTurn),
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact a1.comp (continuousOn_id.sub continuousOn_const) M1
    · exact fun u hu v hv huv => a2 (M1 hu) (M1 hv) (sub_le_sub_right huv _)
    · change m₁ (I.driver + n * fullTurn - n * fullTurn) = 1
      rw [e1]; exact a3
    · intro y hym
      obtain ⟨hm, hl⟩ := a4 _ (M1 hym)
      exact ⟨hm, (hy y).trans hl⟩
    · exact b1.comp (continuousOn_id.sub continuousOn_const) M2
    · exact fun u hu v hv huv => b2 (M2 hu) (M2 hv) (sub_le_sub_right huv _)
    · change m₂ (I.driver + n * fullTurn + fullTurn - n * fullTurn) = 1
      rw [e2]; exact b3
    · intro y hym
      obtain ⟨hm, hl⟩ := b4 _ (M2 hym)
      exact ⟨hm, (hy y).trans hl⟩
    · change (m₁ (I.force + n * fullTurn - n * fullTurn) ≠
        m₂ (I.force + n * fullTurn - n * fullTurn)) ∨ _
      simp only [cutTurn, e3]
      exact d

section
open Metric

/-- A stub inside a small disk has its holes inside the disk. -/
theorem stubHull_small {A : Curve} {a : ℝ} (ha : 0 ≤ a) (h : A.trace ⊆ pt '' closedBall (0 : ℂ) a) :
    stubHull A ⊆ pt '' closedBall (0 : ℂ) a := by
  set W : Set ℂ := {z | ‖z‖ ∈ Ioi a} with hW
  have hWc : IsPreconnected (pt '' W) :=
    (IGBlueprint.Lib.N78_StubHull.preconnected_norm isPreconnected_Ioi
      (Ioi_subset_Ioi ha)).image _ OnePoint.continuous_coe.continuousOn
  have hcl : pole ∈ closure (pt '' W) := by
    have ht : Tendsto pt (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    refine mem_closure_of_tendsto ht ?_
    have : ∀ᶠ z in cocompact ℂ, z ∈ W := by
      filter_upwards [(isCompact_closedBall (0 : ℂ) a).compl_mem_cocompact] with z hz
      show a < ‖z‖
      simpa using hz
    exact this.mono fun z hz => mem_image_of_mem _ hz
  have hbig : IsPreconnected (insert pole (pt '' W)) :=
    hWc.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have hsub : insert pole (pt '' W) ⊆ A.traceᶜ := by
    rintro x (rfl | ⟨z, hz, rfl⟩) hx
    · obtain ⟨y, -, hy⟩ := h hx
      exact OnePoint.coe_ne_infty y hy
    · obtain ⟨y, hy, e⟩ := h hx
      rw [OnePoint.coe_injective e, mem_closedBall_zero_iff] at hy
      exact absurd hz (not_lt.2 hy)
  have hin := hbig.subset_connectedComponentIn (mem_insert _ _) hsub
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact absurd (hin (mem_insert _ _)) hx
  | coe z =>
    refine ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 fun hz => ?_), rfl⟩
    exact hx (hin (mem_insert_of_mem _ (mem_image_of_mem _ hz)))

/-- The disk of radius `rootRadius o` about 0 is in the region. -/
theorem rootRadius_spec {o : OuterObservation} (hM : o.good) : 0 < rootRadius o ∧ ball (0 : ℂ) (rootRadius o) ⊆ pt ⁻¹' o.region := by
  have hRo : IsOpen o.region := by
    have hc : IsClosed (o.paths.1.trace ∪ o.paths.2.trace) :=
      ((isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run o.paths.1)).union
        (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run o.paths.2))).isClosed
    exact hc.isOpen_compl.connectedComponentIn
  have h0U : (0 : ℂ) ∈ pt ⁻¹' o.region := by
    have := IGBlueprint.Lib.N78_CutMap.chart_mem hM (u := 0) (mem_ball_self one_pos)
    rwa [hM.2.2.1] at this
  have hS : IsOpen (pt ⁻¹' o.region ∩ ball (0 : ℂ) 1) := (hRo.preimage OnePoint.continuous_coe).inter isOpen_ball
  have hne : (pt ⁻¹' o.region ∩ ball (0 : ℂ) 1)ᶜ.Nonempty := ⟨1, fun h => by simpa using h.2⟩
  exact ⟨(hS.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h ⟨h0U, mem_ball_self one_pos⟩,
    (ball_infDist_compl_subset).trans inter_subset_left⟩

/-- What the level of the cut gives. -/
theorem cutLevel_spec {o : OuterObservation} (hR : 0 < rootRadius o) (u D : ℝ) :
    4 * Real.exp (u - (cutLevel u D o : ℝ)) ≤ rootRadius o / 32 ∧
      4 * Real.exp (u - (cutLevel u D o : ℝ)) ≤ rootRadius o * Real.exp (-D) ^ 2 / 2048 := by
  have h : u - Real.log (rootRadius o) + max (Real.log 128) (2 * D + Real.log 8192) ≤ (cutLevel u D o : ℝ) := Nat.le_ceil _
  have h1 := le_max_left (Real.log 128) (2 * D + Real.log 8192)
  have h2 := le_max_right (Real.log 128) (2 * D + Real.log 8192)
  constructor
  · have : Real.exp (u - (cutLevel u D o : ℝ)) ≤ Real.exp (Real.log (rootRadius o) - Real.log 128) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_sub (Real.log _), Real.exp_log hR, Real.exp_log (by norm_num)] at this
    linarith
  · have : Real.exp (u - (cutLevel u D o : ℝ)) ≤ Real.exp (Real.log (rootRadius o) + (-D + -D) - Real.log 8192) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_sub (Real.log _ + _), Real.exp_add, Real.exp_add, Real.exp_log hR, Real.exp_log (by norm_num)] at this
    rw [pow_two]
    linarith

/-- At the level `cutLevel u D` of the observation the stub lies in the region and the cut is deeper than `D`. The ring estimate is that of `cut_depth` in
`Cuts.lean`; the radius of the stub is Koebe's `4 e^s`. -/
theorem cut_depth {o : OuterObservation} (hM : o.good) {A : Curve} (hg : stubGeometry A) (u D : ℝ) :
    let s := u - (cutLevel u D o : ℝ)
    stubHull (orderedPrefix A s) ⊆ o.region ∧
      ∀ I : AnnularCut, I.outer = o → I.stub = orderedPrefix A s → I.marked → D < I.modulus := by
  intro s
  obtain ⟨hR, hball⟩ := rootRadius_spec hM
  obtain ⟨ha1, ha2⟩ := cutLevel_spec hR u D
  change 4 * Real.exp s ≤ _ at ha1
  change 4 * Real.exp s ≤ _ at ha2
  set R := rootRadius o
  set a : ℝ := 4 * Real.exp s with ha
  have ha0 : 0 < a := by positivity
  have htr : (orderedPrefix A s).trace
      = pt '' (coordinateRay A).trace s :=
    IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg.2.1 _
  have hsmall : (orderedPrefix A s).trace ⊆ pt '' closedBall (0 : ℂ) a := by
    rw [htr]
    refine image_mono (insert_subset (mem_closedBall_self ha0.le) ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact mem_closedBall_zero_iff.2 ((IGBlueprint.Lib.N75_0Fin.norm_tip_le hg.2.1 t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht) (by norm_num)))
  have hfill := stubHull_small ha0.le hsmall
  have hcl : ∀ z : ℂ, ‖z‖ < R → pt z ∈ o.region := fun z hz =>
    hball (mem_ball_zero_iff.2 hz)
  have hin : stubHull (orderedPrefix A s) ⊆ o.region := by
    refine hfill.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hcl z (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) (by linarith))
  refine ⟨hin, fun I hIo hIs hmk => ?_⟩
  obtain ⟨-, -, -, hm, hext, -⟩ := hmk
  have hfillI : I.fill = stubHull (orderedPrefix A s) := by rw [← hIs]; rfl
  have hreg : I.region = o.region \ stubHull (orderedPrefix A s) := by
    rw [← hfillI, ← hIo]; rfl
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, -⟩ := hext
  set Ω : Set ℂ := pt ⁻¹' I.region with hΩ
  set F : ℂ → ℂ := fun z => value (I.map (pt z)) with hF
  have hpole : pole ∉ I.region := fun h => by
    rw [hreg] at h
    exact IGBlueprint.Lib.N78_CutMap.pole_notMem_region hM h.1
  have hmem : ∀ z ∈ IGBlueprint.Lib.N78_RingDepth.ann I.modulus,
      I.map (pt z) ∈ I.region := fun z hz => hbij.mapsTo (mem_image_of_mem _ hz)
  have hne : ∀ z ∈ IGBlueprint.Lib.N78_RingDepth.ann I.modulus, I.map (pt z) ≠ pole :=
    fun z hz h => hpole (h ▸ hmem z hz)
  have hptF : ∀ z ∈ IGBlueprint.Lib.N78_RingDepth.ann I.modulus, pt (F z) = I.map (pt z) := by
    intro z hz
    have h := hne z hz
    show pt (value (I.map (pt z))) = I.map (pt z)
    induction hx : I.map (pt z) using OnePoint.rec with
    | infty => exact absurd hx h
    | coe w => rfl
  have hFd : DifferentiableOn ℂ F (IGBlueprint.Lib.N78_RingDepth.ann I.modulus) := fun z hz =>
    (hdiff z (mem_image_of_mem _ hz) (hne z hz)).differentiableWithinAt
  have hFb : BijOn F (IGBlueprint.Lib.N78_RingDepth.ann I.modulus) Ω := by
    refine ⟨fun z hz => ?_, fun x hx y hy e => ?_, fun w hw => ?_⟩
    · show pt (F z) ∈ I.region
      rw [hptF z hz]; exact hmem z hz
    · have : I.map (pt x) = I.map (pt y) := by rw [← hptF x hx, ← hptF y hy, e]
      exact OnePoint.coe_injective
        (hbij.injOn (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) this)
    · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hbij.surjOn (show pt w ∈ I.region from hw)
      refine ⟨z, hz, ?_⟩
      show value (I.map (pt z)) = w
      rw [e]; rfl
  have h0Ω : (0 : ℂ) ∉ Ω := by
    intro h
    have h' : pt 0 ∈ I.region := h
    rw [hreg] at h'
    have htr0 : pt 0 ∈ (orderedPrefix A s).trace := by
      rw [htr]; exact mem_image_of_mem _ (mem_insert _ _)
    exact h'.2 fun hc => connectedComponentIn_subset _ _ hc htr0
  refine IGBlueprint.Lib.N78_RingDepth.depth (F := F) (Ω := Ω) (r1 := 2 * a) (r2 := R / 2)
    hm hFd hFb h0Ω (by linarith) (by linarith) (fun z h1 h2 => ?_) ?_
  · show pt z ∈ I.region
    rw [hreg]
    refine ⟨hcl z (by linarith), fun hc => ?_⟩
    obtain ⟨y, hy, e⟩ := hfill hc
    rw [OnePoint.coe_injective e, mem_closedBall_zero_iff] at hy
    linarith
  · have hq : 2 * a / (R / 2) ≤ (Real.exp (-D) / 20) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ R * Real.exp (-D) ^ 2 := by positivity
      nlinarith [ha2]
    have := (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq (by positivity))
    have he := Real.exp_pos (-D)
    linarith

end

end IGBlueprint.E3
