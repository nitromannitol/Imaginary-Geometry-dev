import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfGrn
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr13

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 15594 to 16106. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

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

/-- PIECE arms. With the tip read at the ray's own corner `d`, the force mark has a height `F` of `[d, d + 2π]` such that
the two parts of the new inner edge are read into the two sides of the slit. -/
theorem piece_arms_end (I : AnnularCut) (A : Curve) (T s : ℝ) (g Φ : ℂ → ℂ) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hD : Driven I A) (hT : T ∈ Ioc (0 : ℝ) 1) (hH : Hull (hullAt I A T)) (hs : 0 < s)
    (hg : ClosedRing (hullAt I A T) s g) (hΦ : Lifted I g s Φ) (e : PlaneRay) (t' d : ℝ) (he : e.generated)
    (h' : stubAfter I (A.part 0 T) = e.prefixTo t') (htip : Φ (d * Complex.I) = value (A.part 0 T).finish)
    (hread : Tendsto (fun w => value (e.j t' (I.logPoint (Φ w)))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
      (𝓝 (cis (e.w t')))) :
    ∃ F : ℝ, F - d ∈ Icc 0 fullTurn ∧ Arms I (A.part 0 T) Φ d F := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  set M : ℂ → Sph := fun y => I.map (pt y) with hM
  set β : ℝ → ℂ := fun u => Complex.exp (α u - I.modulus) with hβ
  set G : Sph → Sph := I.logPoint ∘ value with hG
  have hfinne : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2⟩
  have hsubT : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : I.stub.trace ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  have hAc : IsCompact A.trace := Lib.N19_2.isCompact_trace A
  have hBt : ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 u).trace = A.run '' Icc 0 u := fun u hu =>
    Lib.N15_1.trace_part A le_rfl hu.1 hu.2
  have hBA : ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 u).trace ⊆ A.trace := fun u hu => by
    rw [hBt u hu]; exact image_mono (Icc_subset_Icc_right hu.2)
  have hjoin : ∀ u ∈ Icc (0 : ℝ) 1, I.stub.finish = ((A.part 0 u).map G).start := by
    intro u hu
    have hst' : (A.part 0 u).start = pt (I.driver * Complex.I) := by
      rw [Lib.N31_6.start_part]; exact hAs
    rw [Lib.N7_4.start_map_of_continuousOn hAc (hBA u hu) hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, (stubAfter I (A.part 0 u)).finish = M (β u) := by
    intro u hu
    show (I.stub.join ((A.part 0 u).map G)).finish = M (β u)
    rw [Lib.N1_1.join_finish _ _ (hjoin u hu), Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc]
    show G (A.part 0 u).finish = M (β u)
    rw [Lib.N31_6.finish_part]
    rfl
  have htr : ∀ u ∈ Icc (0 : ℝ) 1, (stubAfter I (A.part 0 u)).trace
      = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u := by
    intro u hu
    rw [stubAfter, Lib.N42_1JoinGeometry.trace_join (hjoin u hu), piece_trace_map _ _ (hfc.mono (hBA u hu)),
      hBt u hu, image_image]
    rfl
  -- the points of the line
  have hβn : ∀ u, ‖β u‖ = Real.exp ((α u).re - I.modulus) := fun u => by
    simp only [hβ, Complex.norm_exp]; simp
  have hMfin : ∀ u ∈ Icc (0 : ℝ) 1, M (β u) ≠ pole := by
    intro u hu h
    have hnp := pole_notin_region I hI
    rcases (hαre u hu).1.lt_or_eq with h0 | h0
    · have hring : β u ∈ Ann (q I) 1 := by
        refine ⟨?_, ?_⟩
        · rw [hβn, q]; exact Real.exp_lt_exp.2 (by linarith)
        · rw [hβn, Real.exp_lt_one_iff]; linarith [(hαre u hu).2]
      exact hfinne _ hring h
    · have hn : ‖β u‖ = q I := by rw [hβn, q, ← h0, zero_sub]
      exact hnp (h ▸ hstubreg (piece_edge I hI _ hn))
  have hmoves : ∀ u1 ∈ Icc (0 : ℝ) T, ∀ u2 ∈ Icc (0 : ℝ) T, u1 < u2 →
      ∃ u ∈ Icc u1 u2, M (β u) ≠ M (β u1) := by
    intro u1 h1 u2 h2 h12
    by_contra h
    push Not at h
    have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h1.1 (h2.2.trans hT.2)
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := α) hm hFc hFi hFd
      (fun y hy h => hfinne y hy h) h12 (hαc.mono hsub) (hαi.mono hsub) (fun u hu => hαre u (hsub hu))
      (hMfin u1 (hsubT h1)) h
  -- the stub is not a point
  have hstub0 : ¬ I.stub.trace ⊆ {pt 0} := by
    intro h1
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => h1 (piece_edge I hI y hy)
    set γ : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hγ
    have hγre : ∀ u : ℝ, (γ u).re = 0 := fun u => by simp [hγ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := γ) (T := 0) (τ := 1) (c := pt 0) hm
      hFc hFi hFd (fun y hy h => hfinne y hy h) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hγ] using this)
      (fun u _ => by rw [hγre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hγ]))
  -- every cut of the line up to `T` is a prefix of the given ray
  have hC : (e.prefixTo t').trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 T := by
    rw [← h']; exact htr T hTI
  have hC0 : ¬ (e.prefixTo t').trace ⊆ {pt 0} := fun h =>
    hstub0 (subset_union_left.trans (hC ▸ h))
  have hpre : ∀ D : Curve, D.Prefix (e.prefixTo t') → ¬ D.trace ⊆ {pt 0} → ∃ s, D = e.prefixTo s := by
    rintro D ⟨x, hx, hxD⟩ hD0
    have hx0 : 0 < x := by
      refine hx.1.lt_of_ne fun h => hD0 ?_
      rw [← hxD, ← h, Lib.N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
      have h3 : (e.prefixTo t').run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo he t'
      rw [h3]
    obtain ⟨s, -, hsx⟩ := ray_cut' he t' x ⟨hx0, hx.2⟩ hC0
    exact ⟨s, hxD.symm.trans hsx⟩
  have hcut : ∀ u ∈ Icc (0 : ℝ) T, ∃ s, pt '' e.trace s = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧
      pt (e.η s) = M (β u) ∧ (u = T → s = t') := by
    intro u hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := hsubT hu
    have of : ∀ D : Curve, ∀ s, D = e.prefixTo s → D.trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u →
        D.finish = M (β u) → pt '' e.trace s = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧
          pt (e.η s) = M (β u) := by
      intro D s h1 h2 h3
      rw [h1] at h2 h3
      rw [Lib.N27_1.PrefixState.trace_prefixTo he s] at h2
      rw [Lib.N27_1.PrefixState.finish_prefixTo he s] at h3
      exact ⟨h2, h3⟩
    rcases hu.1.eq_or_lt with h0 | h0
    · -- the stub itself
      subst h0
      have h00 : I.stub.finish = M (β 0) := by
        have hα0 : α 0 = I.driver * Complex.I := by
          have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
          show value (A.run 0) = _
          rw [h1]; rfl
        rw [← hI.2.2.2.2.2.1]
        show I.map (pt (Complex.exp (I.driver * Complex.I - I.modulus))) = I.map (pt (Complex.exp (α 0 - I.modulus)))
        rw [hα0]
      have hstub : I.stub.trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem]
        show M (β 0) ∈ I.stub.trace
        rw [← h00]; exact Lib.N8_2Arc.finish_mem_trace I.stub
      obtain ⟨s0, hs0⟩ := hpre I.stub (by rw [← h']; exact Lib.N10_9Fin.prefix_join (hjoin T hTI)) hstub0
      obtain ⟨h1, h2⟩ := of I.stub s0 hs0 hstub h00
      exact ⟨s0, h1, h2, fun h => absurd h (ne_of_lt hT.1)⟩
    · have hpref : (stubAfter I (A.part 0 u)).Prefix (e.prefixTo t') := by
        rw [← h']
        rcases hu.2.eq_or_lt with h | huv'
        · rw [h]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, Lib.StrongMarkov.part_zero_one' _⟩
        set R : Curve := A.part u T with hR
        have hRA : R.trace ⊆ A.trace := by
          rw [hR, Lib.N15_1.trace_part A h0.le hu.2 hT.2]; exact image_mono (Icc_subset_Icc h0.le hT.2)
        have hBR : (A.part 0 u).finish = R.start := by
          rw [hR, Lib.N31_6.finish_part, Lib.N31_6.start_part]
        have hsplit : A.part 0 T = (A.part 0 u).join R := (Lib.N14_1.join_prefix_tail hA.1 h0 huv' hT.2).symm
        have hGBR : ((A.part 0 u).map G).finish = (R.map G).start := by
          rw [Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu1) hfc,
            Lib.N7_4.start_map_of_continuousOn hAc hRA hfc, hBR]
        have hsj : stubAfter I (A.part 0 T) = (stubAfter I (A.part 0 u)).join (R.map G) := by
          show I.stub.join ((A.part 0 T).map G) = (I.stub.join ((A.part 0 u).map G)).join (R.map G)
          rw [hsplit, Lib.N7_4.map_join_eq hAc (hBA u hu1) hRA hfc hBR,
            ← Lib.N8_2Arc.join_assoc (hjoin u hu1) hGBR]
        rw [hsj]
        exact Lib.N10_9Fin.prefix_join (by
          show (I.stub.join ((A.part 0 u).map G)).finish = _
          rw [Lib.N1_1.join_finish _ _ (hjoin u hu1)]; exact hGBR)
      obtain ⟨su, hsu⟩ := hpre _ hpref fun h => hstub0 (subset_union_left.trans (htr u hu1 ▸ h))
      obtain ⟨h1, h2⟩ := of _ su hsu (htr u hu1) (hfin u hu1)
      refine ⟨su, h1, h2, fun h => ray_time he ?_⟩
      rw [← hsu, h]; exact h'
  have hcut' : ∀ u : ℝ, ∃ s, u ∈ Icc (0 : ℝ) T → pt '' e.trace s
      = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧ pt (e.η s) = M (β u) ∧ (u = T → s = t') := by
    intro u
    by_cases h : u ∈ Icc (0 : ℝ) T
    · obtain ⟨su, hsu⟩ := hcut u h; exact ⟨su, fun _ => hsu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose σ hσ using hcut'
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.1.le
  have hTT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 hT.1.le
  have hσT : σ T = t' := (hσ T hTT).2.2 rfl
  have hK0 : pt '' e.trace (σ 0) = I.stub.trace := by
    rw [(hσ 0 h0T).1, Icc_self, image_singleton, union_singleton, insert_eq_of_mem]
    have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
    have h2 : M (β 0) = I.stub.finish := by
      rw [← hI.2.2.2.2.2.1]
      show I.map (pt (Complex.exp (value (A.run 0) - I.modulus))) = I.map (pt (Complex.exp (I.driver * Complex.I - I.modulus)))
      rw [h1]; rfl
    rw [h2]; exact Lib.N8_2Arc.finish_mem_trace I.stub
  have hKt : pt '' e.trace t' = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 T := by
    rw [← hσT]; exact (hσ T hTT).1
  -- the ring map of the grown hull
  set K0T : Set ℂ := closedBall 0 (q I) ∪ lineProj I A '' Icc 0 T with hK0T
  have hHK := hH
  have hK0H : K0T ∩ ball 0 1 ⊆ hullAt I A T := fun x hx => ⟨hx.2, fun h => h.1.2 hx.1⟩
  have hgring : MapsTo g (Ann (Real.exp (-s)) 1) (Ann (q I) 1) := by
    intro z hz
    have h1 := hg.bij.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK0H ⟨Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)), h1.1⟩)
  have hcAc : ∀ r : ℝ, closure (Ann r 1) ⊆ cAnn r := fun r =>
    closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hgcl : MapsTo g (cAnn (Real.exp (-s))) (cAnn (q I)) := by
    intro z hz
    have h1 := hgring.closure_of_continuousOn (hg.cont.mono (hcAc _)) (Lib.GrownRing.subset_closure_ann hr0 hr1 hz)
    exact hcAc _ h1
  set J : AnnularCut := { I with stub := stubAfter I (A.part 0 T) } with hJ
  have hJr := (piece_region_end I J A T hI hA hD hT rfl rfl).2.2
  have hU1 : MapsTo (fun z => M (g z)) (Ann (Real.exp (-s)) 1) (unboundedComp (e.trace t')) := by
    intro z hz
    have h1 : M (g z) ∈ J.region := by
      rw [hJr]; exact ⟨pt (g z), ⟨g z, hg.bij.mapsTo hz, rfl⟩, rfl⟩
    have h2 : M (g z) ∈ connectedComponentIn J.stub.traceᶜ pole := not_not.1 h1.2
    have h3 : J.stub.trace = pt '' e.trace t' := by
      show (stubAfter I (A.part 0 T)).trace = _
      rw [h', Lib.N27_1.PrefixState.trace_prefixTo he t']
    rw [h3] at h2
    exact h2
  have hβc : ContinuousOn (lineProj I A) (Icc 0 T) :=
    Complex.continuous_exp.comp_continuousOn ((hαc.mono hsubT).sub continuousOn_const)
  have hin1 : ∀ z : ℂ, ‖z‖ = Real.exp (-s) → M (g z) ∉ unboundedComp (e.trace t') := by
    intro z hz hU
    have hzc : z ∈ cAnn (Real.exp (-s)) := ⟨hz.ge, hz.le.trans hr1.le⟩
    obtain ⟨h1, h2⟩ := Lib.GrownTip.inner_to_hull hr0 hr1 hHK.compact hg.cont hg.diff hg.bij hg.edge hz
    have h3 : g z ∈ K0T := by
      by_contra h3
      have hW : g z ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHK.sub h1, h3⟩
      have hK0Tc : IsClosed K0T :=
        isClosed_closedBall.union (isCompact_Icc.image_of_continuousOn hβc).isClosed
      have hVo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) (g z)) :=
        (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      obtain ⟨w, hwV, hwH⟩ := mem_closure_iff.1 h2 _ hVo (mem_connectedComponentIn hW)
      exact hwH.2 (Lib.GrownTip.comp_sub_fill hW h1 hwV)
    have h4 : M (g z) ∈ pt '' e.trace t' := by
      rw [hKt]
      rcases h3 with h3 | ⟨u, hu, h3⟩
      · refine Or.inl (piece_edge I hI _ (le_antisymm (mem_closedBall_zero_iff.1 h3) (hgcl hzc).1))
      · exact Or.inr ⟨u, hu, congrArg M h3⟩
    exact connectedComponentIn_subset _ _ hU h4
  -- the lift on the inner edge
  have hΦr : ∀ y : ℝ, (Φ (y * Complex.I)).re ∈ Ico 0 I.modulus := by
    intro y
    have hyS : ((y : ℂ) * Complex.I) ∈ cStrip s := by
      show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
      simp [hs.le]
    have h1 := hΦ.eq _ hyS
    have hz : ‖Complex.exp ((y : ℂ) * Complex.I - s)‖ = Real.exp (-s) := by
      rw [Complex.norm_exp]; simp
    have h2 := (Lib.GrownTip.inner_to_hull hr0 hr1 hHK.compact hg.cont hg.diff hg.bij hg.edge hz).1
    have h3 := hgcl (show Complex.exp ((y : ℂ) * Complex.I - s) ∈ cAnn (Real.exp (-s)) from
      ⟨hz.ge, hz.le.trans hr1.le⟩)
    have h4 := mem_ball_zero_iff.1 (hHK.sub h2)
    have h5 : ‖g (Complex.exp ((y : ℂ) * Complex.I - s))‖ = Real.exp ((Φ (y * Complex.I)).re - I.modulus) := by
      rw [← h1, Complex.norm_exp]; simp
    rw [h5, Real.exp_lt_one_iff] at h4
    have h6 := h3.1
    rw [h5, q, Real.exp_le_exp] at h6
    exact ⟨by linarith, by linarith⟩
  have hread' : Tendsto (fun w => value (InverseOn (e.inv t') disc (M (g (Complex.exp (w - s))))))
      (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I)) (𝓝 (cis (e.w t'))) := by
    refine hread.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have h5 := hΦ.eq w (show w.re ∈ Icc 0 s from Ioo_subset_Icc_self hw)
    show value (e.j t' (I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ)))))) = _
    rw [h5]
    rfl
  have htip' : Φ (d * Complex.I) = α T := by
    rw [htip, Lib.N31_6.finish_part]
  have hα0 : α 0 = I.driver * Complex.I := by
    have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
    show value (A.run 0) = _
    rw [h1]; rfl
  have hf : I.force - I.driver ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hsep
  obtain ⟨F, hF, h1, h2⟩ := Lib.N79_Arms.arms e he (σ 0) t' I.modulus s T I.driver I.force d M g Φ α σ hm hs hT.1
    hFc hFi hFd hfinne
    (fun z hz => by
      show M z ∈ connectedComponentIn (pt '' e.trace (σ 0))ᶜ pole
      rw [hK0]; exact not_not.1 (hFm hz).2)
    (fun z hz => by rw [hK0]; exact piece_edge I hI z hz)
    hg.cont hg.diff hg.bij.injOn hgring hgcl hU1 hin1 hΦ.cont (fun w hw => hΦ.eq w hw) hΦr hread' htip'
    (hαc.mono hsubT) (fun u hu => hαre u (hsubT hu)) hα0 rfl hσT
    (fun u hu => by rw [hK0]; exact (hσ u hu).1)
    (fun u hu => (hσ u hu).2.1) hmoves hf
  -- the two arms
  refine ⟨F, hF, ?_⟩
  set B := A.part 0 T with hB
  have hBs : B.start = pt (I.driver * Complex.I) := by rw [hB, Lib.N31_6.start_part]; exact hAs
  have hBpt : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    intro p hp
    rw [hBt T hTI] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨α u, hpt u (hsubT hu)⟩
  have hBmem : ∀ u ∈ Icc (0 : ℝ) T, pt (α u) ∈ B.trace := fun u hu => by
    rw [hBt T hTI, ← hpt u (hsubT hu)]
    exact mem_image_of_mem _ hu
  have hdc : Continuous (deck 1) := by
    unfold deck; fun_prop
  have hdB : ContinuousOn (atInfinity (deck 1)) B.trace := contOn_atInf hdc hBpt
  have hj1 : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
    rw [hBs]; exact (edge_line _ _).2
  have hj2 : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
      = (AnnularCut.liftShift B 1).start := by
    rw [(edge_line _ _).2, AnnularCut.liftShift, Lib.N7_4.start_map_of_continuousOn (Lib.N19_2.isCompact_trace B)
      Subset.rfl hdB, hBs]
    show pt _ = pt (deck 1 (I.driver * Complex.I))
    congr 1
    unfold deck; push_cast; ring
  have hp1 : (I.pieces B true).1
      = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).join B := rfl
  have hp2 : (I.pieces B true).2
      = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).join
        (AnnularCut.liftShift B 1) := rfl
  have ht1 := Lib.N42_1JoinGeometry.trace_join hj1
  have ht2 := Lib.N42_1JoinGeometry.trace_join hj2
  constructor
  · intro y hy
    refine ⟨Φ (y * Complex.I), ?_, rfl⟩
    rw [hp1, ht1]
    rcases h1 y hy with ⟨u, hu, h⟩ | ⟨x, hx, h⟩
    · rw [h]; exact Or.inr (hBmem u hu)
    · rw [h]; exact Or.inl (edge_mem (Icc_subset_uIcc' hx))
  · intro y hy
    refine ⟨Φ (y * Complex.I), ?_, rfl⟩
    rw [hp2, ht2]
    rcases h2 y hy with ⟨u, hu, h⟩ | ⟨x, hx, h⟩
    · refine Or.inr ?_
      rw [AnnularCut.liftShift, trace_map' _ _ hdB]
      refine ⟨pt (α u), hBmem u hu, ?_⟩
      show pt (deck 1 (α u)) = pt (Φ (y * Complex.I))
      congr 1
      rw [h]; unfold deck fullTurn; push_cast; ring
    · rw [h]; exact Or.inl (edge_mem (Icc_subset_uIcc hx))

theorem piece_stub_end (I : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A) (hD : Driven I A)
    (hT : T ∈ Ioc (0 : ℝ) 1) : ∃ t' > I.time,
      (∃ e : PlaneRay, e.generated ∧ stubAfter I (A.part 0 T) = e.prefixTo t') ∧
      I.stub.StrictPrefix (stubAfter I (A.part 0 T)) ∧
      (stubAfter I (A.part 0 T)).finish = I.logPoint (value (A.part 0 T).finish) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  obtain ⟨e, hg, hst, t'', ht'', h''⟩ := hD
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  set G : Sph → Sph := I.logPoint ∘ value with hG
  have hFc := (map_facts I hI).1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  set B : ℝ → Curve := fun u => A.part 0 u with hB
  have hBt : ∀ u ∈ Icc (0 : ℝ) 1, (B u).trace = A.run '' Icc 0 u := fun u hu =>
    Lib.N15_1.trace_part A le_rfl hu.1 hu.2
  have hBA : ∀ u ∈ Icc (0 : ℝ) 1, (B u).trace ⊆ A.trace := fun u hu => by
    rw [hBt u hu]; exact image_mono (Icc_subset_Icc_right hu.2)
  have hAc : IsCompact A.trace := Lib.N19_2.isCompact_trace A
  have hjoin : ∀ u ∈ Icc (0 : ℝ) 1, I.stub.finish = ((B u).map G).start := by
    intro u hu
    have hst' : (B u).start = pt (I.driver * Complex.I) := by
      show (A.part 0 u).start = _
      rw [Lib.N31_6.start_part]; exact hAs
    rw [Lib.N7_4.start_map_of_continuousOn hAc (hBA u hu) hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  set M : ℝ → Sph := fun u => I.map (pt (Complex.exp (α u - I.modulus))) with hM
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, (I.stub.join ((B u).map G)).finish = M u := by
    intro u hu
    rw [Lib.N1_1.join_finish _ _ (hjoin u hu),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc]
    show G (A.part 0 u).finish = M u
    rw [Lib.N31_6.finish_part]
    rfl
  -- where the points of the line go
  have hring : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (α u).re → Complex.exp (α u - I.modulus) ∈ Ann (q I) 1 := by
    intro u hu h
    have hn : ‖Complex.exp (α u - I.modulus)‖ = Real.exp ((α u).re - I.modulus) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [hn, q]; exact Real.exp_lt_exp.2 (by linarith)
    · rw [hn, Real.exp_lt_one_iff]; linarith [(hαre u hu).2]
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : I.stub.trace ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hMfin : ∀ u ∈ Icc (0 : ℝ) 1, M u ≠ pole := by
    intro u hu h
    have hnp := pole_notin_region I hI
    rcases (hαre u hu).1.lt_or_eq with h0 | h0
    · exact hnp (h ▸ ((map_facts I hI).2.1 (hring u hu h0)).1)
    · have hn : ‖Complex.exp (α u - I.modulus)‖ = q I := by
        rw [Complex.norm_exp, q]; congr 1; rw [Complex.sub_re, Complex.ofReal_re, ← h0, zero_sub]
      exact hnp (h ▸ hstubreg (piece_edge I hI _ hn))
  have hmoves : ∀ u1 u2 : ℝ, 0 ≤ u1 → u1 < u2 → u2 ≤ 1 → ∀ c : Sph, c ≠ pole → ∃ u ∈ Icc u1 u2, M u ≠ c := by
    intro u1 u2 h1 h12 h2 c hc
    by_contra h
    push Not at h
    have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h1 h2
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := α) hm hFc
      (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) h12 (hαc.mono hsub)
      (hαi.mono hsub) (fun u hu => hαre u (hsub hu)) hc h
  -- the whole line, and the order of the cuts
  have hX1 : I.stub.join ((B 1).map G) = e.prefixTo t'' := by
    have : B 1 = A := Lib.StrongMarkov.part_zero_one' A
    rw [this]; exact h''
  set C : Curve := e.prefixTo t'' with hCdef
  have hCne : C.start ≠ C.finish := by
    have h1 : C.start = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
    have h2 : C.finish = M 1 := by rw [← hX1]; exact hfin 1 (right_mem_Icc.2 zero_le_one)
    have h3 : (0 : ℝ) < (α 1).re := by
      have hfs : A.finish ∈ I.strip := hA.2.2.1
      obtain ⟨w, hw, ew⟩ := hfs
      have : α 1 = w := by
        show value A.finish = w
        rw [← ew]; rfl
      rw [this]; exact hw.1
    have h4 : M 1 ∈ I.region := (map_facts I hI).2.1 (hring 1 (right_mem_Icc.2 zero_le_one) h3)
    have h5 : pt 0 ∈ I.stub.trace := by
      rw [hst]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, Lib.N27_1.PrefixState.start_prefixTo hg _⟩
    rw [h1, h2]
    intro h
    exact h4.2 (h ▸ hstubfill h5)
  have hLcC : 0 < Lib.N1_1.Lc C := Lib.N1_1.Lc_pos_of_ne hCne
  have hmono : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 →
      (I.stub.join ((B u).map G)).Prefix (I.stub.join ((B v).map G)) := by
    intro u v h0 huv h1
    rcases huv.eq_or_lt with rfl | huv'
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Lib.StrongMarkov.part_zero_one' _⟩
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨h0.le, huv.trans h1⟩
    set R : Curve := A.part u v with hR
    have hRA : R.trace ⊆ A.trace := by
      rw [hR, Lib.N15_1.trace_part A h0.le huv h1]; exact image_mono (Icc_subset_Icc h0.le h1)
    have hBR : (B u).finish = R.start := by
      rw [hR]; show (A.part 0 u).finish = _; rw [Lib.N31_6.finish_part, Lib.N31_6.start_part]
    have hsplit : B v = (B u).join R := (Lib.N14_1.join_prefix_tail hA.1 h0 huv' h1).symm
    have hGBR : ((B u).map G).finish = (R.map G).start := by
      rw [Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc, Lib.N7_4.start_map_of_continuousOn hAc hRA hfc, hBR]
    have hsj : I.stub.join ((B v).map G) = (I.stub.join ((B u).map G)).join (R.map G) := by
      rw [hsplit, Lib.N7_4.map_join_eq hAc (hBA u hu) hRA hfc hBR,
        ← Lib.N8_2Arc.join_assoc (hjoin u hu) hGBR]
    rw [hsj]
    exact Lib.N10_9Fin.prefix_join (by rw [Lib.N1_1.join_finish _ _ (hjoin u hu)]; exact hGBR)
  have hcut : ∀ u ∈ Ioc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) := by
    intro u hu
    have h := hmono u 1 hu.1 hu.2 le_rfl
    rw [hX1] at h
    exact h
  have hstubC : I.stub.Prefix C := by
    have h := Lib.N10_9Fin.prefix_join (hjoin 1 (right_mem_Icc.2 zero_le_one))
    rw [hX1] at h
    exact h
  obtain ⟨x0, hx0, ex0⟩ := hstubC
  have hstubne : I.stub.start ≠ I.stub.finish ∨ 0 < x0 := by
    refine Or.inr (hx0.1.lt_of_ne fun h => ?_)
    -- a stub of one point would make the old map constant on its inner circle
    have h1 : I.stub.trace = {pt 0} := by
      have h2 : I.stub.trace = C.run '' Icc 0 0 := by
        rw [← ex0, ← h]; exact Lib.N15_1.trace_part C le_rfl le_rfl zero_le_one
      have h3 : C.run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
      rw [h2, Icc_self, image_singleton, h3]
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => by
      have := piece_edge I hI y hy
      rw [h1] at this
      exact this
    set β : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hβ
    have hβre : ∀ u : ℝ, (β u).re = 0 := fun u => by simp [hβ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := β) (T := 0) (τ := 1) (c := pt 0) hm
      hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hβ] using this)
      (fun u _ => by rw [hβre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hβ]))
  have hx0pos : 0 < x0 := by
    refine hx0.1.lt_of_ne fun h => ?_
    have h1 : I.stub.trace = {pt 0} := by
      have h2 : I.stub.trace = C.run '' Icc 0 0 := by
        rw [← ex0, ← h]; exact Lib.N15_1.trace_part C le_rfl le_rfl zero_le_one
      have h3 : C.run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
      rw [h2, Icc_self, image_singleton, h3]
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => by
      have := piece_edge I hI y hy
      rw [h1] at this
      exact this
    set β : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hβ
    have hβre : ∀ u : ℝ, (β u).re = 0 := fun u => by simp [hβ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := β) (T := 0) (τ := 1) (c := pt 0) hm
      hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hβ] using this)
      (fun u _ => by rw [hβre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hβ]))
  obtain ⟨x1, hx1, ex1⟩ := hcut T ⟨hT.1, hT.2⟩
  have hfinC : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) → (C.part 0 x).finish = M u :=
    fun x u hu h => by rw [h]; exact hfin u hu
  -- the stub is a strict part of the lengthened stub
  have h01 : x0 < x1 := by
    have h1 : I.stub.finish ≠ pole := fun h => by
      have h2 : I.stub.finish ∈ I.stub.trace := Lib.N8_2Arc.finish_mem_trace I.stub
      exact pole_notin_region I hI (h ▸ hstubreg h2)
    obtain ⟨u, hu, hne⟩ := hmoves (T / 2) T (by linarith [hT.1]) (by linarith [hT.1]) hT.2 _ h1
    have hu0 : 0 < u := lt_of_lt_of_le (by linarith [hT.1]) hu.1
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu.2.trans hT.2⟩
    obtain ⟨x, hx, ex⟩ := hcut u ⟨hu0, hu1.2⟩
    have hx0x : x0 ≤ x := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx0 hx ?_
      rw [ex0, ex]
      have h := Lib.N10_9Fin.prefix_join (hjoin u hu1)
      exact h
    have hxx1 : x ≤ x1 := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx hx1 ?_
      rw [ex, ex1]
      exact hmono u T hu0 hu.2 hT.2
    refine lt_of_lt_of_le (hx0x.lt_of_ne fun h => hne ?_) hxx1
    have h2 : C.part 0 x0 = C.part 0 x := by rw [h]
    rw [← hfinC x u hu1 ex, ← h2, ex0]
  have hx1pos : 0 < x1 := hx0pos.trans h01
  obtain ⟨s0, s1, hs01, -, es0, es1⟩ := ray_cut hg t'' hCne ⟨hx0pos, hx0.2⟩ ⟨hx1pos, hx1.2⟩ h01
  have hIt : I.time = s0 := ray_time hg (hst.symm.trans (ex0.symm.trans es0))
  have hXT : stubAfter I (A.part 0 T) = e.prefixTo s1 := ex1.symm.trans es1
  refine ⟨s1, by rw [gt_iff_lt, hIt]; exact hs01, ⟨e, hg, hXT⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Lib.N10_9Fin.prefix_join (hjoin T ⟨hT.1.le, hT.2⟩)
  · intro h
    have h1 : I.time = s1 := ray_time hg (hst.symm.trans (h.trans hXT))
    rw [hIt] at h1
    exact (ne_of_lt hs01) h1
  · show (I.stub.join ((B T).map G)).finish = I.logPoint (value (A.part 0 T).finish)
    rw [Lib.N1_1.join_finish _ _ (hjoin T ⟨hT.1.le, hT.2⟩),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA T ⟨hT.1.le, hT.2⟩) hfc]
    rfl

end

end IGBlueprint.QGrown

end

end

end

end Part_CutStopModulus

end
