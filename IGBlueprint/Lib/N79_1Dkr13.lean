import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr12

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 15174 to 15593. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_CutStopModulus
set_option autoImplicit false

/-! ### ModulusAlong: part End -/
section

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

section

namespace IGBlueprint.QGrown
open IGBlueprint

section
open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- PIECE ring. The ring map of the disc minus the grown hull extends to the closed ring, outer circle one to one, and a
rotation makes it send `1` to `1`. (`goalBoundary_full` on the two complementary discs; local connectivity of the hull.) -/
theorem piece_ring_end (I : AnnularCut) (A : Curve) (T s : ℝ) (f : ℂ → ℂ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioc (0 : ℝ) 1) (hH : Hull (hullAt I A T)) (hf : RingMap (hullAt I A T) s f) : ∃ g, ClosedRing (hullAt I A T) s g := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  have hK0c : IsConnected (closedBall (0 : ℂ) (q I)) :=
    (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : (closedBall (0 : ℂ) (q I)).Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, -, -, -⟩ := goalFill (closedBall 0 (q I)) (lineProj I A) (fun t => hullAt I A t)
    (isCompact_closedBall _ _) hK0c hK0n (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le)
    (hcont.mono Ico_subset_Icc_self) (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := Lib.GrownRing.exists_closed (q I) T s (lineProj I A) f hq0 hq1 hT.1.le
    (hcont.mono hsub) (fun t ht => hball t (hsub ht)) h0 hH hf
  exact ⟨g, ⟨h1, h2, h3, h4, h5⟩⟩

/-- PIECE region. The new fill lies in the outer region, and the new region is the image of the disc minus the hull. -/
theorem piece_region_end (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A) (hD : Driven I A)
    (hT : T ∈ Ioc (0 : ℝ) 1) (ho : J.outer = I.outer) (hs : J.stub = stubAfter I (A.part 0 T)) :
    J.fill ⊆ J.outer.region ∧ IsCompact J.fill ∧ J.region = I.map '' (pt '' (ball 0 1 \ hullAt I A T)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  set M : ℂ → Sph := fun y => I.map (pt y) with hM
  obtain ⟨-, hαre, hαc, -, hfc⟩ := line_carried I A hI hA
  set G : Sph → Sph := I.logPoint ∘ value with hG
  set γ : ℝ → ℂ := lineProj I A with hγ
  set P0 : Set ℂ := closedBall 0 (q I) ∪ γ '' Icc 0 T with hP0
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hsurj : ∀ p ∈ I.region, ∃ y ∈ Ann (q I) 1, M y = p := by
    intro p hp
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hext.1.2.2.1.surjOn hp
    exact ⟨y, hy, e⟩
  have hfinne : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hMo : ∀ V ⊆ Ann (q I) 1, IsOpen V → IsOpen (M '' V) := by
    intro V hV hVo
    have h := Lib.GrownTip.open_of_inj hq0 hq1 hFd
      (fun x hx y hy h => hFi hx hy (by
        show M x = M y
        rw [← Lib.GrownTip.pt_value (hfinne x hx), ← Lib.GrownTip.pt_value (hfinne y hy)]; exact congrArg pt h)) V hV hVo
    have e : M '' V = pt '' ((fun y => value (M y)) '' V) := by
      rw [image_image]
      exact image_congr fun y hy => (Lib.GrownTip.pt_value (hfinne y (hV hy))).symm
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h
  -- the old stub and the new one
  set SI : Set Sph := I.stub.trace with hSI
  have hstubfill : SI ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : SI ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2⟩
  have hBt : (A.part 0 T).trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2
  have hBA : (A.part 0 T).trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2)
  have hjoin : I.stub.finish = ((A.part 0 T).map G).start := by
    have hst' : (A.part 0 T).start = pt (I.driver * Complex.I) := by
      rw [Lib.N31_6.start_part]; exact hA.2.1
    rw [Lib.N7_4.start_map_of_continuousOn (Lib.N19_2.isCompact_trace A) hBA hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  have hJt : J.stub.trace = SI ∪ M '' (γ '' Icc 0 T) := by
    rw [hs]
    show (I.stub.join ((A.part 0 T).map G)).trace = _
    rw [Lib.N42_1JoinGeometry.trace_join hjoin, piece_trace_map _ G (hfc.mono hBA), hBt, image_image, image_image]
    rfl
  -- the line in the ring
  have hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t _
    rw [hγ, lineProj, Complex.norm_exp]
    simp
  have hγr : ∀ t ∈ Icc (0 : ℝ) 1, q I ≤ ‖γ t‖ ∧ ‖γ t‖ < 1 := by
    intro t ht
    have h := hαre t ht
    rw [hγn t ht]
    refine ⟨?_, ?_⟩
    · rw [q]; exact Real.exp_le_exp.2 (by linarith [h.1])
    · rw [Real.exp_lt_one_iff]; linarith [h.2]
  have hγT : ∀ t ∈ Icc (0 : ℝ) T, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hT.2⟩
  have hγc : IsCompact (γ '' Icc 0 T) := by
    refine isCompact_Icc.image_of_continuousOn ?_
    exact Complex.continuous_exp.comp_continuousOn
      ((hαc.mono fun t ht => hγT t ht).sub continuousOn_const)
  have hP0c : IsClosed P0 := isClosed_closedBall.union hγc.isClosed
  have hMγ : ∀ t ∈ Icc (0 : ℝ) 1, M (γ t) ∈ SI ∨ (M (γ t) ∈ I.region ∧ γ t ∈ Ann (q I) 1) := by
    intro t ht
    rcases (hγr t ht).1.lt_or_eq with h | h
    · exact Or.inr ⟨hFm ⟨h, (hγr t ht).2⟩, h, (hγr t ht).2⟩
    · exact Or.inl (piece_edge I hI _ h.symm)
  have hJsub : J.stub.trace ⊆ I.outer.region := by
    rw [hJt]
    refine union_subset hstubreg ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases hMγ t (hγT t ht) with h | h
    exacts [hstubreg h, h.1.1]
  have hJc : IsClosed J.stub.trace := (Lib.N19_2.isCompact_trace _).isClosed
  set CJ : Set Sph := connectedComponentIn J.stub.traceᶜ pole with hCJ
  have hpoleout : pole ∉ I.outer.region := pole_notin_region I hI
  have hpoleJ : pole ∈ CJ := mem_connectedComponentIn fun h => hpoleout (hJsub h)
  have hCJo : IsOpen CJ := hJc.isOpen_compl.connectedComponentIn
  have hCJJ : CJ ⊆ J.stub.traceᶜ := connectedComponentIn_subset _ _
  have hCJI : CJ ⊆ connectedComponentIn SIᶜ pole := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hpoleJ (hCJJ.trans ?_)
    exact compl_subset_compl.2 (hJt ▸ subset_union_left)
  -- the outside of the outer region lies in the new outer component
  have hAnnne : (Ann (q I) 1).Nonempty := by
    obtain ⟨x, hx, -⟩ := Lib.GrownTip.ann_nontrivial hq0 hq1
    exact ⟨x, hx⟩
  set P : Set Sph := I.outer.paths.1.trace ∪ I.outer.paths.2.trace with hP
  have hregP : I.outer.region = connectedComponentIn Pᶜ (pt 0) := rfl
  have h0P : pt 0 ∈ Pᶜ := by
    obtain ⟨y, hy⟩ := hAnnne
    have h : (connectedComponentIn Pᶜ (pt 0)).Nonempty := ⟨M y, hregP ▸ (hFm hy).1⟩
    exact connectedComponentIn_nonempty_iff.1 h
  have hPc : IsClosed P :=
    (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
  have hPconn : IsConnected P := by
    have htr : ∀ c : Curve, IsConnected c.trace := fun c =>
      (isConnected_Icc zero_le_one).image _ (Lib.N17_2Window.continuous_run c).continuousOn
    refine IsConnected.union ⟨pole, ?_, ?_⟩ (htr _) (htr _)
    · exact hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace _
    · exact hI.1.2.1 ▸ Lib.N8_2Arc.finish_mem_trace _
  have houtside : I.outer.regionᶜ ⊆ CJ := by
    have h1 : IsPreconnected I.outer.regionᶜ := by
      rw [hregP]; exact Lib.GrownTip.isPreconnected_compl_component hPconn hPc (pt 0) h0P
    exact h1.subset_connectedComponentIn hpoleout (compl_subset_compl.2 hJsub)
  have hfillsub : J.fill ⊆ J.outer.region := by
    rw [ho]
    intro p hp
    by_contra h
    exact hp (houtside h)
  have hfillc : IsCompact J.fill := hCJo.isClosed_compl.isCompact
  refine ⟨hfillsub, hfillc, ?_⟩
  have hJreg : J.region = I.outer.region ∩ CJ := by
    show J.outer.region \ CJᶜ = _
    rw [ho, diff_compl]
  have hH : ball (0 : ℂ) 1 \ hullAt I A T = Lib.RingGrowth.outer (ball 0 1) P0 := by
    show ball (0 : ℂ) 1 \ (ball 0 1 \ Lib.RingGrowth.outer (ball 0 1) P0) = _
    exact sdiff_sdiff_eq_self fun x hx => hx.1.1
  have hout : ∀ x ∈ ball (0 : ℂ) 1 \ P0, x ∈ Ann (q I) 1 := by
    intro x hx
    refine ⟨?_, mem_ball_zero_iff.1 hx.1⟩
    by_contra h
    exact hx.2 (Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hcompsub : ∀ z, connectedComponentIn (ball (0 : ℂ) 1 \ P0) z ⊆ Ann (q I) 1 := fun z x hx =>
    hout x (connectedComponentIn_subset _ _ hx)
  have hMS : ∀ y ∈ ball (0 : ℂ) 1 \ P0, M y ∉ J.stub.trace := by
    intro y hy h
    have hyA := hout y hy
    have hMy : M y ∈ I.region := hFm hyA
    have hnS : M y ∉ SI := fun h => hMy.2 (hstubfill h)
    rw [hJt] at h
    rcases h with h | ⟨_, ⟨t, ht, rfl⟩, e⟩
    · exact hnS h
    rcases hMγ t (hγT t ht) with h | h
    · exact hnS (e ▸ h)
    · have h2 : γ t = y := hFi h.2 hyA e
      exact hy.2 (Or.inr ⟨t, ht, h2⟩)
  rw [hJreg, hH]
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hpo, hpC⟩
    have hpreg : p ∈ I.region := ⟨hpo, fun h => h (hCJI hpC)⟩
    obtain ⟨z, hz, rfl⟩ := hsurj p hpreg
    refine ⟨pt z, ⟨z, ?_, rfl⟩, rfl⟩
    have hzP : z ∈ ball (0 : ℂ) 1 \ P0 := by
      refine ⟨mem_ball_zero_iff.2 hz.2, ?_⟩
      rintro (h | ⟨t, ht, e⟩)
      · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz.1)
      · exact hCJJ hpC (hJt ▸ Or.inr ⟨z, ⟨t, ht, e⟩, rfl⟩)
    refine ⟨hzP, fun C hC hCD hZC => ?_⟩
    set Z : Set ℂ := connectedComponentIn (ball (0 : ℂ) 1 \ P0) z with hZ
    have hzZ : z ∈ Z := mem_connectedComponentIn hzP
    have hZo : IsOpen Z := (isOpen_ball.sdiff hP0c).connectedComponentIn
    have hZA : Z ⊆ Ann (q I) 1 := hcompsub z
    have hclC : closure Z ⊆ C := closure_minimal hZC hC.isClosed
    have hclA : closure Z ⊆ cAnn (q I) := by
      refine closure_minimal (hZA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hclc : IsCompact (closure Z) := hC.of_isClosed_subset isClosed_closure hclC
    have hMc : IsClosed (M '' closure Z) := (hclc.image_of_continuousOn (hFc.mono hclA)).isClosed
    have hclos : closure (M '' Z) ∩ CJ ⊆ M '' Z := by
      rintro x ⟨hx, hxC⟩
      obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure) hMc hx
      have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hCD (hclC hy))
      have hynS : M y ∉ J.stub.trace := hCJJ hxC
      have hyq : q I < ‖y‖ := by
        refine (hclA hy).1.lt_of_ne fun h => hynS ?_
        rw [hJt]; exact Or.inl (piece_edge I hI y h.symm)
      have hyP : y ∈ ball (0 : ℂ) 1 \ P0 := by
        refine ⟨mem_ball_zero_iff.2 hy1, ?_⟩
        rintro (h | h)
        · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hyq)
        · exact hynS (hJt ▸ Or.inr ⟨y, h, rfl⟩)
      refine ⟨y, ?_, rfl⟩
      -- a component is closed in the open set
      have h1 : IsPreconnected (insert y Z) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hy subset_closure)
      exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hzZ)
        (insert_subset hyP (connectedComponentIn_subset _ _)) (mem_insert _ _)
    have hsubC : CJ ⊆ M '' Z := by
      have h := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (hMo Z hZA hZo)
        (s := CJ) (by exact ⟨M z, hpC, z, hzZ, rfl⟩) (by exact hclos)
      exact h
    obtain ⟨y, hy, e⟩ := hsubC hpoleJ
    exact hfinne y (hZA hy) e
  · rintro _ ⟨_, ⟨z, ⟨hzP, hzC⟩, rfl⟩, rfl⟩
    have hzA := hout z hzP
    refine ⟨(hFm hzA).1, ?_⟩
    set Z : Set ℂ := connectedComponentIn (ball (0 : ℂ) 1 \ P0) z with hZ
    have hzZ : z ∈ Z := mem_connectedComponentIn hzP
    have hZA : Z ⊆ Ann (q I) 1 := hcompsub z
    have hclA : closure Z ⊆ cAnn (q I) := by
      refine closure_minimal (hZA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hclc : IsCompact (closure Z) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      isClosed_closure (hclA.trans fun x hx => mem_closedBall_zero_iff.2 hx.2)
    obtain ⟨y, hy, hy1⟩ : ∃ y ∈ closure Z, y ∉ ball (0 : ℂ) 1 := by
      by_contra h
      push Not at h
      exact hzC (closure Z) hclc h subset_closure
    have hy1' : ‖y‖ = 1 := le_antisymm (hclA hy).2 (not_lt.1 fun h => hy1 (mem_ball_zero_iff.2 h))
    have hMy : M y ∈ CJ := houtside (outer_out I hI y hy1')
    have hcl : M y ∈ closure (M '' Z) := by
      have h1 : ContinuousWithinAt M Z y := (hFc y (hclA hy)).mono (subset_closure.trans hclA)
      exact h1.mem_closure_image hy
    obtain ⟨p, hpC, hpZ⟩ := mem_closure_iff.1 hcl CJ hCJo hMy
    have hZS : M '' Z ⊆ J.stub.traceᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hMS x (connectedComponentIn_subset _ _ hx)
    have hZpre : IsPreconnected (M '' Z) :=
      isPreconnected_connectedComponentIn.image _ (hFc.mono (subset_closure.trans hclA))
    have hU : IsPreconnected (CJ ∪ M '' Z) :=
      isPreconnected_connectedComponentIn.union p hpC hpZ hZpre
    exact hU.subset_connectedComponentIn (Or.inl hpoleJ) (union_subset hCJJ hZS)
      (Or.inr ⟨z, hzZ, rfl⟩)

/-- PIECE driver. The height `d` of the new inner edge at which the ray's own driver reads the tip is read by `Φ` at the
end of the line. (The ray goes on from that corner, and what it does next is the rest of the line.) -/
theorem piece_driver_end (I : AnnularCut) (A : Curve) (T s t' t'' : ℝ) (g Φ : ℂ → ℂ) (e : PlaneRay) (hI : I.marked)
    (hA : LineData I A) (hT : T ∈ Ioc (0 : ℝ) 1) (hH : Hull (hullAt I A T)) (hs : 0 < s) (hg : ClosedRing (hullAt I A T) s g)
    (hΦ : Lifted I g s Φ) (he : e.generated) (ht' : I.time < t') (h' : stubAfter I (A.part 0 T) = e.prefixTo t')
    (ht'' : t' < t'') (hα0 : 0 < (value (A.run T)).re)
    (hend0 : pt (e.η t') = I.map (pt (Complex.exp (value (A.run T) - I.modulus)))) :
    ∃ d : ℝ, Φ (d * Complex.I) = value (A.part 0 T).finish ∧
      Tendsto (fun w => value (e.j t' (I.logPoint (Φ w)))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
        (𝓝 (cis (e.w t'))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  have hFc := (map_facts I hI).1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  have hjoin : ∀ C : Curve, C.trace ⊆ A.trace → C.start = pt (I.driver * Complex.I) →
      I.stub.finish = (C.map (I.logPoint ∘ value)).start := by
    intro C hC hst
    rw [Lib.N27_4.start_map_eq (Lib.N19_2.isCompact_trace A) hC hfc, hst]
    exact hI.2.2.2.2.2.1.symm
  set B := A.part 0 T with hB
  have hBt : B.trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2
  have hBA : B.trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2)
  have hBs : B.start = pt (I.driver * Complex.I) := by
    rw [hB, Lib.N31_6.start_part]; exact hAs
  have hBf : value B.finish = α T := by rw [hB, Lib.N31_6.finish_part]
  have hZ : pt '' e.trace t' = I.stub.trace ∪ (fun u => I.map (pt (Complex.exp (α u - I.modulus)))) '' Icc 0 T := by
    rw [← Lib.N27_1.PrefixState.trace_prefixTo he t', ← h', stubAfter,
      Lib.N42_1JoinGeometry.trace_join (hjoin B hBA hBs), piece_trace_map B _ (hfc.mono hBA), hBt, image_image]
    rfl
  -- the old region
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
  have hOc : IsPreconnected I.outer.regionᶜ := by
    set P : Set Sph := I.outer.paths.1.trace ∪ I.outer.paths.2.trace with hP
    have hreg : I.outer.region = connectedComponentIn Pᶜ (pt 0) := rfl
    have h0P : pt 0 ∈ Pᶜ := by
      obtain ⟨x, hx⟩ := hdisk.1.2.1.2.nonempty
      rw [hreg] at hx
      exact connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩
    have hPc : IsConnected P := by
      have h1 : pole ∈ I.outer.paths.1.trace := hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.1
      have h2 : pole ∈ I.outer.paths.2.trace := hI.1.2.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.2
      have h3 : ∀ c : Curve, IsConnected c.trace := fun c =>
        (isConnected_Icc zero_le_one).image _ (continuous_run c).continuousOn
      exact IsConnected.union ⟨pole, h1, h2⟩ (h3 _) (h3 _)
    have hPcl : IsClosed P :=
      (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
    rw [hreg]
    exact Lib.GrownTip.isPreconnected_compl_component hPc hPcl _ h0P
  have hS0 : pt 0 ∈ I.stub.trace := by
    obtain ⟨e0, hg0, hst, -⟩ := hI.2.2.2.2.2.2.2.1
    rw [hst]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, Lib.N27_1.PrefixState.start_prefixTo hg0 _⟩
  have hre : 0 < (α T).re := hα0
  have hend : pt (e.η t') = I.map (pt (Complex.exp (α T - I.modulus))) := hend0
  have htip := Lib.GrownTip.exists_tip_end (m := I.modulus) (a := Real.exp (-s)) (T := T) (t' := t') (t'' := t'')
    (M := fun y => I.map (pt y)) (S := I.stub.trace) (O := I.outer.region) (α := α) (g := g) (e := e) 
    hm hr0 hr1 hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2 hdisk.1.2.1.1 (pole_notin_region I hI) hOc
    hS0 (hstubfill.trans hI.2.1)
    (fun y hy h => ((map_facts I hI).2.1 hy).2 (hstubfill h))
    (fun y hy => ((map_facts I hI).2.1 hy).1)
    (fun p hp hc => by
      have h1 : p ∈ I.region := ⟨hp, fun h => h hc⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := hext.1.2.2.1.surjOn h1
      exact ⟨y, hy, e1⟩)
    (piece_edge I hI) (outer_out I hI) hαc hαre hαi hT hre hend hH.compact
    hH.sub hg.cont hg.diff hg.bij hg.edge he ht'' hZ
  obtain ⟨z0, hz0, hgz0, hlim⟩ := htip
  -- the height of the preimage of the tip
  set y : ℝ := Complex.arg z0 with hy
  have hyz : Complex.exp ((y : ℂ) * Complex.I - (s : ℂ)) = z0 := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z0
    rw [hz0] at h1
    rw [sub_eq_add_neg, add_comm, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact h1
  have hyS : ((y : ℂ) * Complex.I) ∈ cStrip s := by
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have h2 := hΦ.eq _ hyS
  rw [hyz, hgz0] at h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  set τ : ℂ := (fullTurn : ℂ) * Complex.I with hτ
  have hτ2 : τ = 2 * (π : ℂ) * Complex.I := by rw [hτ, fullTurn]; push_cast; ring
  have hτre : ∀ (n : ℤ) (w : ℂ), (w + n * τ).re = w.re := fun n w => by
    rw [hτ2]; simp
  have hturn : ∀ (n : ℤ) (w : ℂ), w.re ∈ Icc 0 s → Φ (w + n * τ) = Φ w + n * τ := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have h3 : w + ((n + 1 : ℤ) : ℂ) * τ = (w + ((n : ℤ) : ℂ) * τ) + τ := by push_cast; ring
      have h4 : (w + ((n : ℤ) : ℂ) * τ) ∈ cStrip s := by
        show (w + ((n : ℤ) : ℂ) * τ).re ∈ Icc 0 s
        rw [hτre]; exact hw
      rw [h3, hτ, hΦ.turn _ h4, ← hτ, ih w hw]; push_cast; ring
    | pred n ih =>
      intro w hw
      have h4 : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ) ∈ cStrip s := by
        show (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ).re ∈ Icc 0 s
        rw [hτre]; exact hw
      have h3 : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ) + τ = w + ((-(n : ℤ) : ℤ) : ℂ) * τ := by push_cast; ring
      have h5 := hΦ.turn _ h4
      rw [← hτ, h3, ih w hw] at h5
      push_cast at h5 ⊢
      linear_combination -h5
  set d : ℝ := y - k * fullTurn with hd
  have hdy : (d : ℂ) * Complex.I + (k : ℂ) * τ = (y : ℂ) * Complex.I := by
    rw [hd, hτ]; push_cast; ring
  have hdre : ((d : ℂ) * Complex.I).re = 0 := by simp
  have htipd : Φ (d * Complex.I) = α T := by
    have h3 := hturn k (d * Complex.I) (by rw [hdre]; exact ⟨le_rfl, hs.le⟩)
    rw [hdy] at h3
    rw [← hτ2] at hk
    linear_combination hk - h3
  refine ⟨d, by rw [htipd, hBf], ?_⟩
  have hdz : Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)) = z0 := by
    rw [← hyz, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-k, ?_⟩
    rw [← hτ2, ← hdy]; push_cast; ring
  have hmem : ∀ w : ℂ, w.re ∈ Ioo 0 s → Complex.exp (w - (s : ℂ)) ∈ Ann (Real.exp (-s)) 1 := by
    intro w hw
    have h : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have h3 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
      (𝓝[Ann (Real.exp (-s)) 1] z0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    have h4 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝 ((d : ℂ) * Complex.I))
        (𝓝 (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) :=
      (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto _
    rw [hdz] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine (hlim.comp h3).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  show value (InverseOn (e.inv t') disc (I.map (pt (g (Complex.exp (w - (s : ℂ)))))))
    = value (e.j t' (I.logPoint (Φ w)))
  have h5 := hΦ.eq w (show w.re ∈ Icc 0 s from Ioo_subset_Icc_self hw)
  show _ = value (e.j t' (I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))))
  rw [h5]
  rfl

end

end IGBlueprint.QGrown

end

end

end

end Part_CutStopModulus

end
