import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr10

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 19672 to 20080. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_Grow
set_option autoImplicit false

noncomputable section

/-! ### Uniqueness of the grown cut, taken from the remainder file of block 79 -/
section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.QGrow
open IGBlueprint

theorem isCompact_trace79 (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)
open Metric Complex IGBlueprint.Lib.N79_1RingEdge

theorem trace_map'_g (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace79 c) subset_rfl hg, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  refine Eq.trans ?_ (congrArg (g '' ·) (IGBlueprint.Lib.N15_3G1Cut.trace_eq_range c).symm)
  exact range_comp g c.rep

theorem line_facts_g (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) :
    ContinuousOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      InjOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 T).run u = pt (value ((A.part 0 T).run u))) ∧
      value ((A.part 0 T).run 0) = I.driver * Complex.I ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ∈ Ico 0 I.modulus) ∧
      value ((A.part 0 T).run 1) = value (A.part 0 T).finish ∧
      (A.part 0 T).start = pt (I.driver * Complex.I) ∧
      J.stub.trace = I.stub.trace ∪ (fun u => I.logPoint (value ((A.part 0 T).run u))) '' Icc 0 1 ∧
      ContinuousOn (I.logPoint ∘ value) (A.part 0 T).trace ∧
      I.stub.finish = ((A.part 0 T).map (I.logPoint ∘ value)).start := by
  set B := A.part 0 T with hB
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hBs : B.Simple := IGBlueprint.Lib.N4_5B.simple_part hA.1 le_rfl hT.1 hT.2.le
  have hBstart : B.start = pt (I.driver * Complex.I) := by
    rw [hB, IGBlueprint.Lib.N31_6.start_part]
    exact hA.2.1.trans (by rfl)
  have hBt : B.trace = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hstr : ∀ p ∈ B.trace, ∃ z : ℂ, p = pt z ∧ z.re ∈ Ico 0 I.modulus := by
    intro p hp
    rw [hBt] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    have : A.run u ∈ A.trace := ⟨u, ⟨hu.1, hu.2.trans hT.2.le⟩, rfl⟩
    rcases hA.2.2.2 this with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, e.symm, hz.1.le, hz.2⟩
    · exact ⟨z, e.symm, by rw [hz]; exact ⟨le_rfl, hm⟩⟩
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, B.run u = pt z ∧ z.re ∈ Ico 0 I.modulus := fun u hu =>
    hstr _ ⟨u, hu, rfl⟩
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)) := by
    intro u hu
    obtain ⟨z, e, -⟩ := hrun u hu
    rw [e]; rfl
  have hfin1 : value (B.run 1) = value B.finish := rfl
  have sI := strip_facts I hI
  have hK : IsCompact B.trace := (isCompact_trace79 B)
  have hfc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    refine sI.cont.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨z, rfl, -⟩ := hstr p hp
      exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
    · obtain ⟨z, rfl, hz⟩ := hstr p hp
      exact Ico_subset_Icc_self hz
  have hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start := by
    rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, hBstart]
    exact hI.2.2.2.2.2.1.symm
  refine ⟨?_, ?_, hpt, ?_, ?_, hfin1, hBstart, ?_, hfc, hjoin⟩
  · have h1 : ContinuousOn (fun u => B.run u) (Icc 0 1) := (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn
    intro u hu
    have h2 : ContinuousAt value (B.run u) := by
      rw [hpt u hu]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt (h1 u hu)
  · intro a ha b hb e
    refine hBs ha hb ?_
    rw [hpt a ha, hpt b hb]
    exact congrArg pt e
  · show value B.start = _
    rw [hBstart]; rfl
  · intro u hu
    obtain ⟨z, e, hz⟩ := hrun u hu
    rw [e]; exact hz
  · rw [hs, stubAfter, IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjoin, trace_map'_g B _ hfc]
    congr 1
    rw [Curve.trace, image_image]
    rfl

/-- PIECE 2. The tip of the new stub is read at one height of the inner edge of the new strip only. -/
theorem tip_one_g (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (y y' : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hJ : J.marked) (ho : J.outer = I.outer)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hy : Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 (value (A.part 0 T).finish)))
    (hy' : Tendsto Φ (𝓝[J.openStrip] (y' * Complex.I)) (𝓝 (value (A.part 0 T).finish))) : y = y' := by
  have h := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨αc, αi, hpt, h0, hre, h1, -, htr, -, -⟩ := line_facts_g I J A T hI hA hT hs
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  have contP : ∀ y : ℝ, Tendsto (fun w => value (J.logPoint w)) (𝓝[strip J.modulus] (y * Complex.I))
      (𝓝 (value (J.logPoint (y * Complex.I)))) := by
    intro y
    have hre0 : ((y : ℂ) * Complex.I).re = 0 := by simp
    have h2 : ContinuousAt value (J.logPoint (y * Complex.I)) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sJ.fin _ ⟨hre0.ge, by rw [hre0]; exact h.posJ⟩)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    have h3 := sJ.cont (y * Complex.I) ⟨hre0.ge, by rw [hre0]; exact h.posJ.le⟩
    exact h2.tendsto.comp (h3.mono fun a ha => Ioo_subset_Icc_self ha)
  refine h.height_unique contQ contP (T := (fun p => value p) '' J.stub.trace) (fun y => ?_) (fun w hw h' => ?_)
    αc αi (by rw [hα]; show (value ((A.part 0 T).run 0)).re = 0; rw [h0]; simp) hre (fun z hz h' => ?_)
    (fun u hu n h' => ?_) (by rw [hα]; show Tendsto Φ _ (𝓝 (value ((A.part 0 T).run 1))); rw [h1]; exact hy)
    (by rw [hα]; show Tendsto Φ _ (𝓝 (value ((A.part 0 T).run 1))); rw [h1]; exact hy')
  · exact mem_image_of_mem _ (sJ.edge _ (by simp))
  · obtain ⟨p, hp, e⟩ := h'
    have hr := sJ.mem w hw
    obtain ⟨S, hS, -⟩ := stub_facts J hJ
    rw [hS] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (sJ.fin w ⟨hw.1.le, hw.2⟩)
    have hxz : z = x := by
      have e' : z = value (J.logPoint w) := e
      rw [e', ← hx]; rfl
    refine hr.2 fun h'' => ?_
    have : J.logPoint w ∈ J.stub.trace := by
      rw [← hx, hS]
      exact ⟨z, hz, by rw [hxz]; rfl⟩
    exact connectedComponentIn_subset _ _ h'' this
  · obtain ⟨p, hp, e⟩ := h'
    have hfin := sI.fin z ⟨hz.1.le, hz.2⟩
    have hr := sI.mem z hz
    obtain ⟨S, hS, -⟩ := stub_facts J hJ
    have hzJ : I.logPoint z ∈ J.stub.trace := by
      rw [hS] at hp ⊢
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨x', hx'⟩ := OnePoint.ne_infty_iff_exists.1 hfin
      have : x = x' := by
        have e' : x = value (I.logPoint z) := e
        rw [e', ← hx']; rfl
      exact ⟨x, hx, by rw [this]; exact hx'⟩
    have hznI : I.logPoint z ∉ I.stub.trace := fun h'' =>
      hr.2 fun h3 => connectedComponentIn_subset _ _ h3 h''
    rw [htr] at hzJ
    rcases hzJ with h'' | ⟨u, hu, e2⟩
    · exact absurd h'' hznI
    have e3 : I.logPoint (α u) = I.logPoint z := e2
    rcases (hre u hu).1.lt_or_eq with hpos | hzero
    · obtain ⟨n, hn⟩ := (sI.inj (α u) ⟨hpos, (hre u hu).2⟩ z hz).1 (congrArg value e3)
      exact ⟨u, hu, n, hn⟩
    · exact absurd (e3 ▸ sI.edge _ hzero.symm) hznI
  · obtain ⟨w, hw, e⟩ := h'
    have hzw : J.logPoint w = I.logPoint (α u) := by
      rw [← (hv w hw).2, e, sI.per]
    have hr := sJ.mem w hw
    refine hr.2 fun h3 => connectedComponentIn_subset _ _ h3 ?_
    rw [hzw, htr]
    exact Or.inr ⟨u, hu, rfl⟩

/-- A representative of the stub joined with a line, and the parameters of the line in it. -/
theorem joined_moves_g (I : AnnularCut) (B : Curve) (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) :
    ∃ j : RawCurve, Curve.ofRaw j = stubAfter I B ∧ ∀ u : unitInterval, ∃ σ : unitInterval,
      j σ = I.logPoint (value (B.run u)) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (value (B.run t))) '' Icc (0 : ℝ) u := by
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  set g : Sph → Sph := I.logPoint ∘ value with hg
  set b : Curve := B.map g with hb
  have hab : I.stub.finish = b.start := hjoin
  set q := IGBlueprint.Lib.N17_2Chart.comp g B.rep hfc
    (fun u => IGBlueprint.Lib.N17_2Chart.rep_mem_trace B u) with hq
  have hbq : b = Curve.ofRaw q := IGBlueprint.Lib.N17_2Chart.map_eq (isCompact_trace79 B) subset_rfl hfc
  have hmc : matchCost q b.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hbq.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep b).symm)
  set j := IGBlueprint.Lib.WindSwap.pj hab with hj
  have hgα : ∀ u : unitInterval, q u = I.logPoint (α u) := by
    intro u
    show I.logPoint (value (B.rep u)) = I.logPoint (value (B.run u))
    rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  have hqr : ∀ u : unitInterval, q '' Iic u = (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨v.2.1, hv⟩, (hgα v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1, ht.2.trans u.2.2⟩, ht.2, hgα _⟩
  have hmove : ∀ u : unitInterval, ∃ σ : unitInterval, j σ = I.logPoint (α u) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    obtain ⟨s, e1, e2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc u
    have hb1 : ∀ w : unitInterval, b.run w = b.rep w := fun w => IGBlueprint.Lib.N17_2Chart.run_coe b w
    have s0 := s.2.1
    have s1 := s.2.2
    let σ : unitInterval := ⟨(1 + (s : ℝ)) / 2, by linarith, by linarith⟩
    have hup : ∀ w : unitInterval, ∀ v : unitInterval, (v : ℝ) = (1 + (w : ℝ)) / 2 → j v = b.rep w := by
      intro w v hv
      show IGBlueprint.Lib.WindSwap.gj I.stub b v = _
      unfold IGBlueprint.Lib.WindSwap.gj
      rcases w.2.1.lt_or_eq with h0 | h0
      · rw [if_neg (by rw [hv]; linarith), show 2 * (v : ℝ) - 1 = w by rw [hv]; ring, hb1]
      · rw [if_pos (by rw [hv, ← h0]; norm_num), show 2 * (v : ℝ) = 1 by rw [hv, ← h0]; norm_num]
        have h5 : I.stub.run 1 = b.run 0 := hab
        have h6 : b.run 0 = b.rep w := by
          have : w = 0 := Subtype.ext h0.symm
          rw [this]
          exact hb1 0
        exact h5.trans h6
    refine ⟨σ, ?_, ?_⟩
    · rw [hup s σ rfl, ← e1, hgα]
    · rw [← hqr, e2]
      apply Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : (v : ℝ) ≤ (1 + (s : ℝ)) / 2 := hv
        by_cases h2 : (v : ℝ) ≤ 1 / 2
        · refine Or.inl ⟨2 * v, ⟨by linarith [v.2.1], by linarith⟩, ?_⟩
          show _ = IGBlueprint.Lib.WindSwap.gj I.stub b v
          unfold IGBlueprint.Lib.WindSwap.gj
          rw [if_pos h2]
        · push Not at h2
          have hw : 2 * (v : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [v.2.2]⟩
          refine Or.inr ⟨⟨_, hw⟩, ?_, (hup ⟨_, hw⟩ v (by push_cast; ring)).symm⟩
          show 2 * (v : ℝ) - 1 ≤ s
          linarith
      · rintro p (⟨t, ht, rfl⟩ | ⟨w, hw, rfl⟩)
        · refine ⟨⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
          · show t / 2 ≤ (1 + (s : ℝ)) / 2
            linarith [ht.2]
          · show IGBlueprint.Lib.WindSwap.gj I.stub b (t / 2) = _
            unfold IGBlueprint.Lib.WindSwap.gj
            rw [if_pos (by linarith [ht.2]), show 2 * (t / 2) = t by ring]
        · have hw' : (w : ℝ) ≤ s := hw
          have w0 := w.2.1
          have w1 := w.2.2
          refine ⟨⟨(1 + (w : ℝ)) / 2, by linarith, by linarith⟩, ?_, hup w _ rfl⟩
          show (1 + (w : ℝ)) / 2 ≤ (1 + (s : ℝ)) / 2
          linarith
  refine ⟨j, ?_, hmove⟩
  exact (IGBlueprint.Lib.WindSwap.join_eq hab).symm

/-- PIECE 3. The arm conditions hold for one force mark only. -/
theorem force_one_g (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (F F' : ℝ) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hJ : J.marked) (ho : J.outer = I.outer)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hd : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 (value (A.part 0 T).finish)))
    (hF : F ∈ Icc J.driver (J.driver + fullTurn)) (hF' : F' ∈ Icc J.driver (J.driver + fullTurn))
    (h : Arms I J (A.part 0 T) Φ F) (h' : Arms I J (A.part 0 T) Φ F') : F = F' := by
  have hR := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  obtain ⟨αc, αi, hpt, h0, hre, h1, hBstart, htr, hfc, hjoin⟩ := line_facts_g I J A T hI hA hT hs
  set B := A.part 0 T with hB
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hdf : I.driver ≤ I.force := by
    have := hI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + fullTurn := by
    have := hI.2.2.2.2.2.2.1.2
    linarith
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  have hval : ∀ z : ℂ, pt z ∈ B.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    show z = value (B.run u)
    rw [e]; rfl
  -- the two arms
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces B true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
      rw [hfl, hBstart]
    have e : (I.pieces B true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ B.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge hdf] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces B true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) B.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift B 1).start := by
      rw [hfl]
      show _ = (B.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (isCompact_trace79 B) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces B true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift B 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le hfd] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map'_g B _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  -- two different force marks give a retraced interval
  have key : ∀ F F' : ℝ, F < F' → J.driver ≤ F → F' ≤ J.driver + fullTurn → Arms I J B Φ F → Arms I J B Φ F' →
      False := by
    intro F F' hlt hF hF' h h'
    have hne : ∀ y : ℝ, (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := by
      intro y
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have e : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hR.posJ.ne]
      exact ⟨by simp, by simpa using hR.posJ.le⟩
    have both : ∀ y ∈ Icc F F', ∃ z, Tendsto Φ (𝓝[strip J.modulus] (y * Complex.I)) (𝓝 z) ∧
        ((∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u) ∧
        ((∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ) := by
      intro y hy
      obtain ⟨z1, m1, t1⟩ := h'.1 y ⟨hF.trans hy.1, hy.2⟩
      obtain ⟨z2, m2, t2⟩ := h.2 y ⟨hy.1, hy.2.trans hF'⟩
      haveI := hne y
      have e : z1 = z2 := tendsto_nhds_unique t1 t2
      exact ⟨z1, t1, arm1 z1 m1, arm2 z1 (e ▸ m2)⟩
    choose! φ hφ using both
    have φc : ContinuousOn φ (Icc F F') := hR.continuousOn_edge fun y hy => (hφ y hy).1
    obtain ⟨u1, u2, hu, hsub, hr⟩ := retrace_interval αc αi (d := I.driver) (f := I.force) hlt φc
      (fun c c' hcc hsub b hb => hR.edge_not_const hcc (fun y hy => (hφ y (hsub hy)).1) hb)
      (fun y hy => (hφ y hy).2.1) (fun y hy => (hφ y hy).2.2)
    -- the parameters of the line carried to the joined stub
    obtain ⟨j, hjs, hmove⟩ := joined_moves_g I B hfc hjoin
    obtain ⟨e, heg, he⟩ := hJ.2.2.2.2.2.2.2.1
    have hjr : Curve.ofRaw j = e.prefixTo J.time := by rw [hjs, ← he.1, hs]
    have hu1 : u1 ∈ Icc (0 : ℝ) 1 := hsub ⟨le_rfl, hu.le⟩
    have hconst : ∀ u ∈ Icc u1 u2, I.logPoint (α u) = I.logPoint (α u1) := by
      intro u huu
      have huI := hsub huu
      obtain ⟨σ1, v1, i1⟩ := hmove ⟨u1, hu1⟩
      obtain ⟨σ, v, i⟩ := hmove ⟨u, huI⟩
      have heq : j '' Iic σ = j '' Iic σ1 := by
        rw [i, i1]
        apply Subset.antisymm
        · refine union_subset subset_union_left ?_
          rintro _ ⟨t, ht, rfl⟩
          rcases le_or_gt t u1 with h3 | h3
          · exact Or.inr ⟨t, ⟨ht.1, h3⟩, rfl⟩
          · have ht2 : t ∈ Icc u1 u2 := ⟨h3.le, le_trans ht.2 huu.2⟩
            rcases hr t ht2 with h4 | ⟨v, hv, n, h4⟩
            · exact Or.inl (sI.edge _ h4)
            · refine Or.inr ⟨v, hv, ?_⟩
              show I.logPoint (α v) = I.logPoint (α t)
              rw [h4, sI.per]
        · exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl huu.1))
      have := IGBlueprint.Lib.N79_1RingEdge.no_retrace heg hjr heq
      rw [v1, v] at this
      exact this.symm
    refine hR.q_not_const_arc contQ hu (αc.mono hsub) (αi.mono hsub) (fun u huu => hre u (hsub huu))
      (b := value (I.logPoint (α u1))) fun u huu => ?_
    show value (I.logPoint (α u)) = value (I.logPoint (α u1))
    rw [hconst u huu]
  rcases lt_trichotomy F F' with hlt | hlt | hlt
  · exact (key F F' hlt hF.1 hF'.2 h h').elim
  · exact hlt
  · exact (key F' F hlt hF'.1 hF.2 h' h).elim

end IGBlueprint.QGrow

end

end

end Part_Grow

end
