import IGBlueprint.Lib.N81_2FinGmkA

/-!
# The mark of the grown cut, 2: the stub, the map and the region of the grown cut (`QGrown`, second half)
Taken over from the other group (`OP81_2_GrownMark`, 81.2), texts and names unchanged.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.QGrown
open IGBlueprint

/-- PIECE stub. The stub lengthened by the line up to time `T` is a longer prefix of the driving ray, and the whole line
is a still longer prefix of the same ray. -/
theorem piece_stub (I : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A) (hD : Driven I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) : ∃ t' > I.time,
      (∃ e : PlaneRay, e.generated ∧ stubAfter I (A.part 0 T) = e.prefixTo t' ∧
        ∃ t'' > t', stubAfter I A = e.prefixTo t'') ∧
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
  obtain ⟨x1, hx1, ex1⟩ := hcut T ⟨hT.1, hT.2.le⟩
  have hfinC : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) → (C.part 0 x).finish = M u :=
    fun x u hu h => by rw [h]; exact hfin u hu
  -- the stub is a strict part of the lengthened stub
  have h01 : x0 < x1 := by
    have h1 : I.stub.finish ≠ pole := fun h => by
      have h2 : I.stub.finish ∈ I.stub.trace := Lib.N8_2Arc.finish_mem_trace I.stub
      exact pole_notin_region I hI (h ▸ hstubreg h2)
    obtain ⟨u, hu, hne⟩ := hmoves (T / 2) T (by linarith [hT.1]) (by linarith [hT.1]) hT.2.le _ h1
    have hu0 : 0 < u := lt_of_lt_of_le (by linarith [hT.1]) hu.1
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu.2.trans hT.2.le⟩
    obtain ⟨x, hx, ex⟩ := hcut u ⟨hu0, hu1.2⟩
    have hx0x : x0 ≤ x := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx0 hx ?_
      rw [ex0, ex]
      have h := Lib.N10_9Fin.prefix_join (hjoin u hu1)
      exact h
    have hxx1 : x ≤ x1 := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx hx1 ?_
      rw [ex, ex1]
      exact hmono u T hu0 hu.2 hT.2.le
    refine lt_of_lt_of_le (hx0x.lt_of_ne fun h => hne ?_) hxx1
    have h2 : C.part 0 x0 = C.part 0 x := by rw [h]
    rw [← hfinC x u hu1 ex, ← h2, ex0]
  -- and the lengthened stub a strict part of the whole
  have h12 : x1 < 1 := by
    have hT1 : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
    obtain ⟨u, hu, hne⟩ := hmoves T 1 hT.1.le hT.2 le_rfl (M T) (hMfin T hT1)
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le.trans hu.1, hu.2⟩
    obtain ⟨x, hx, ex⟩ := hcut u ⟨lt_of_lt_of_le hT.1 hu.1, hu.2⟩
    have hx1x : x1 ≤ x := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx1 hx ?_
      rw [ex1, ex]
      exact hmono T u hT.1 hu.1 hu.2
    refine lt_of_lt_of_le (hx1x.lt_of_ne fun h => hne ?_) hx.2
    have h2 : C.part 0 x1 = C.part 0 x := by rw [h]
    rw [← hfinC x u hu1 ex, ← h2]
    exact hfinC x1 T hT1 ex1
  have hx1pos : 0 < x1 := hx0pos.trans h01
  obtain ⟨s0, s1, hs01, -, es0, es1⟩ := ray_cut hg t'' hCne ⟨hx0pos, hx0.2⟩ ⟨hx1pos, hx1.2⟩ h01
  obtain ⟨s1', s2, hs12, hs2, es1', es2⟩ := ray_cut hg t'' hCne ⟨hx1pos, hx1.2⟩ ⟨one_pos, le_rfl⟩ h12
  have hs11 : s1 = s1' := ray_time hg (es1.symm.trans es1')
  have hIt : I.time = s0 := ray_time hg (hst.symm.trans (ex0.symm.trans es0))
  have hXT : stubAfter I (A.part 0 T) = e.prefixTo s1 := ex1.symm.trans es1
  refine ⟨s1, by rw [gt_iff_lt, hIt]; exact hs01, ⟨e, hg, hXT, t'', ?_, h''⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hs11]; exact lt_of_lt_of_le hs12 hs2
  · exact Lib.N10_9Fin.prefix_join (hjoin T ⟨hT.1.le, hT.2.le⟩)
  · intro h
    have h1 : I.time = s1 := ray_time hg (hst.symm.trans (h.trans hXT))
    rw [hIt] at h1
    exact (ne_of_lt hs01) h1
  · show (I.stub.join ((B T).map G)).finish = I.logPoint (value (A.part 0 T).finish)
    rw [Lib.N1_1.join_finish _ _ (hjoin T ⟨hT.1.le, hT.2.le⟩),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA T ⟨hT.1.le, hT.2.le⟩) hfc]
    rfl


/-- PIECE map. `I.map ∘ g` is the ring map of the new cut (with `g 1 = 1` it keeps the normalisation at the outer edge). -/
theorem piece_map (I J : AnnularCut) (K : Set ℂ) (g : ℂ → ℂ) (hI : I.marked) (ho : J.outer = I.outer)
    (hs : 0 < J.modulus) (hK : closedBall 0 (q I) ⊆ K) (hKc : IsCompact K) (hKs : K ⊆ ball 0 1)
    (hg : ClosedRing K J.modulus g) (hr : J.region = I.map '' (pt '' (ball 0 1 \ K))) :
    Extended J.map (pt '' AnnularCut.ring J.modulus) J.region ∧
      (∀ z ∈ cAnn (Real.exp (-J.modulus)), J.map (pt z) = I.map (pt (g z))) ∧
      ∀ z ∉ closure (pt '' AnnularCut.ring J.modulus), J.map z = pole := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  set m := I.modulus with hmdef
  set s := J.modulus with hsdef
  set r := Real.exp (-s) with hr'
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr', Real.exp_lt_one_iff]; linarith
  have hqdef : q I = Real.exp (-m) := rfl
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [hqdef, Real.exp_lt_one_iff]; linarith
  have hringI : AnnularCut.ring m = Ann (q I) 1 := rfl
  have hringJ : AnnularCut.ring s = Ann r 1 := rfl
  have hgring : MapsTo g (Ann r 1) (Ann (q I) 1) := by
    intro z hz
    have h1 := hg.bij.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hcsub : ∀ a : ℝ, closure (Ann a 1) ⊆ cAnn a := fun a => closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hgcl : MapsTo g (cAnn r) (cAnn (q I)) := by
    intro z hz
    exact hcsub _ (hgring.closure_of_continuousOn (hg.cont.mono (hcsub r))
      (Lib.GrownRing.subset_closure_ann hr0 hr1 hz))
  set F : ℂ → Sph := fun z => I.map (pt z) with hF
  have hIcl : closure (pt '' AnnularCut.ring m) = pt '' cAnn (q I) := closure_pt_ann hq0 hq1
  have hFc : ContinuousOn F (cAnn (q I)) := by
    have h1 := hext.2
    rw [hIcl] at h1
    exact h1.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _)
  have hFreg : ∀ z ∈ Ann (q I) 1, F z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hnp := pole_notin_region I hI
  have hFfin : ∀ z ∈ Ann (q I) 1, F z ≠ pole := fun z hz h => hnp (h ▸ (hFreg z hz).1)
  have hFinj : InjOn F (Ann (q I) 1) := fun x hx y hy h =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h)
  have hFd : DifferentiableOn ℂ (fun z => value (F z)) (Ann (q I) 1) := fun z hz =>
    (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hFfin z hz)).differentiableWithinAt
  set F0 : ℂ → Sph := fun z => F (g z) with hF0
  have hF0c : ContinuousOn F0 (cAnn r) := hFc.comp hg.cont hgcl
  have hF0inj : InjOn F0 (Ann r 1) := hFinj.comp hg.bij.injOn hgring
  have hF0fin : ∀ z ∈ Ann r 1, F0 z ≠ pole := fun z hz => hFfin _ (hgring hz)
  have hF0d : DifferentiableOn ℂ (fun z => value (F0 z)) (Ann r 1) := hFd.comp hg.diff hgring
  set f0 : SphereMap := fun p => if p ∈ pt '' cAnn r then F0 (value p) else pole with hf0
  have hptc : ∀ z ∈ cAnn r, f0 (pt z) = F0 z := by
    intro z hz
    rw [hf0]
    exact if_pos (mem_image_of_mem pt hz)
  have hsubc : Ann r 1 ⊆ cAnn r := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hJcl : closure (pt '' AnnularCut.ring s) = pt '' cAnn r := closure_pt_ann hr0 hr1
  have himage : f0 '' (pt '' Ann r 1) = J.region := by
    rw [hr, image_image]
    have h1 : (fun z => f0 (pt z)) '' Ann r 1 = F0 '' Ann r 1 := image_congr fun z hz => hptc z (hsubc hz)
    rw [h1, image_image]
    show (fun z => F (g z)) '' Ann r 1 = F '' (ball 0 1 \ K)
    rw [← hg.bij.image_eq, image_image]
  have hfc : ContinuousOn f0 (closure (pt '' AnnularCut.ring s)) := by
    rw [hJcl]
    have h1 : ContinuousOn (fun p => F0 (value p)) (pt '' cAnn r) := by
      refine hF0c.comp (fun p hp => ?_) ?_
      · obtain ⟨z, hz, rfl⟩ := hp
        exact (Lib.GrownTip.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt
      · rintro p ⟨z, hz, rfl⟩
        exact hz
    exact h1.congr fun p hp => by rw [hf0]; exact if_pos hp
  have hpre : IsPreconnected (Ann r 1) := Lib.RingGrowth.isPreconnected_ann hr0.le
  have hne : (Ann r 1).Nonempty := (Lib.GrownTip.ann_nontrivial hr0 hr1).nonempty
  have hUreg : IsRegion (pt '' AnnularCut.ring s) :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (Lib.RingGrowth.isOpen_ann r 1),
      hne.image pt, hpre.image pt OnePoint.continuous_coe.continuousOn⟩
  have hVreg : IsRegion J.region := by
    refine ⟨?_, ?_⟩
    · have h1 : J.region = pt '' ((fun z => value (F0 z)) '' Ann r 1) := by
        rw [← himage, image_image, image_image]
        refine image_congr fun z hz => ?_
        rw [hptc z (hsubc hz), Lib.GrownTip.pt_value (hF0fin z hz)]
      rw [h1]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _
        (Lib.GrownTip.open_of_inj hr0 hr1 hF0d (fun x hx y hy h => hF0inj hx hy (by
          rw [← Lib.GrownTip.pt_value (hF0fin x hx), ← Lib.GrownTip.pt_value (hF0fin y hy)]
          exact congrArg pt h)) _ Subset.rfl (Lib.RingGrowth.isOpen_ann r 1))
    · rw [← himage]
      exact ⟨(hne.image pt).image f0, (hUreg.2.isPreconnected).image f0 (hfc.mono subset_closure)⟩
  have hf0ext : Extended f0 (pt '' AnnularCut.ring s) J.region := by
    refine ⟨⟨hUreg, hVreg, ?_, hfc.mono subset_closure, ?_⟩, hfc⟩
    · refine ⟨fun p hp => himage ▸ mem_image_of_mem f0 hp, ?_, fun p hp => himage.symm ▸ hp⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [hptc x (hsubc hx), hptc y (hsubc hy)] at h
      rw [hF0inj hx hy h]
    · rintro z ⟨w, hw, e⟩ -
      obtain rfl : w = z := OnePoint.coe_injective e
      have h1 : localCoord f0 =ᶠ[𝓝 w] fun z => value (F0 z) :=
        ((Lib.RingGrowth.isOpen_ann r 1).eventually_mem hw).mono fun x hx => by
          show value (f0 (pt x)) = value (F0 x)
          rw [hptc x (hsubc hx)]
      exact (hF0d.differentiableAt ((Lib.RingGrowth.isOpen_ann r 1).mem_nhds hw)).congr_of_eventuallyEq h1
  -- the normalisation
  set E : SphereMap := InverseOn I.outer.diskChart disc with hE
  have hopenS : J.openStrip = {w : ℂ | w.re ∈ Ioo 0 s} := rfl
  have h1cA : (1 : ℂ) ∈ cAnn r := ⟨by rw [norm_one]; exact hr1.le, by rw [norm_one]⟩
  have hexpJ : ∀ w : ℂ, w.re ∈ Ioo 0 s → Complex.exp (w - (s : ℂ)) ∈ Ann r 1 := by
    intro w hw
    have h : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h, hr']; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have hval : ∀ p : Sph, p ≠ pole → localCoord E (value p) = value (E p) := fun p hp => by
    show value (E (pt (value p))) = value (E p)
    rw [Lib.GrownTip.pt_value hp]
  have hread := fun (ι : Type) (l : Filter ι) (v : ι → ℂ) (θ a : ℝ) =>
    read_outer I hI l v θ a
  have hfit1 : Tendsto I.diskLog (𝓝[I.openStrip] ((m : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) (𝓝 (cis 0)) := by
    have h0 : cis 0 = 1 := by simp [cis]
    rw [h0, Complex.ofReal_zero, zero_mul, add_zero]
    exact hfit.1
  have hg0 : Tendsto (fun w : ℂ => g (Complex.exp (w - (s : ℂ)))) (𝓝[J.openStrip] (s : ℂ)) (𝓝 (cis 0)) := by
    have h0 : cis 0 = g 1 := by rw [hg.one]; simp [cis]
    rw [h0]
    have h1 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝[J.openStrip] (s : ℂ)) (𝓝[cAnn r] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hsubc (hexpJ w hw)⟩
      have h2 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝 (s : ℂ)) (𝓝 (Complex.exp ((s : ℂ) - s))) :=
        (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto _
      rw [sub_self, Complex.exp_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact (hg.cont 1 h1cA).tendsto.comp h1
  have hnorm0 : Tendsto (fun w : ℂ => localCoord E (value (f0 (pt (Complex.exp (w - (s : ℂ)))))))
      (𝓝[J.openStrip] (s : ℂ)) (𝓝 1) := by
    have h1 := hread ℂ (𝓝[J.openStrip] (s : ℂ)) (fun w => g (Complex.exp (w - (s : ℂ)))) 0 0
      (eventually_nhdsWithin_of_forall fun w hw => hgring (hexpJ w hw)) hg0 hfit1
    have h0 : cis 0 = 1 := by simp [cis]
    rw [h0] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have hz := hexpJ w hw
    show value (E (F0 (Complex.exp (w - (s : ℂ))))) = localCoord E (value (f0 (pt (Complex.exp (w - (s : ℂ))))))
    rw [hptc _ (hsubc hz), hval _ (hF0fin _ hz)]
  have hpole0 : ∀ z ∉ closure (pt '' AnnularCut.ring s), f0 z = pole := by
    intro z hz
    rw [hJcl] at hz
    exact if_neg hz
  set f : SphereMap := J.map with hfdef
  set P : SphereMap → Prop := fun f => Extended f (pt '' AnnularCut.ring J.modulus) J.region ∧
    Tendsto (fun w => localCoord (InverseOn J.outer.diskChart disc)
      (value (f (pt (Complex.exp (w - (J.modulus : ℂ)))))))
      (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 1) ∧
    ∀ z ∉ closure (pt '' AnnularCut.ring J.modulus), f z = pole with hP
  have hex : ∃ f, P f := ⟨f0, hf0ext, by rw [ho]; exact hnorm0, hpole0⟩
  have hspec0 : P f := Classical.epsilon_spec hex
  have hspec : Extended f (pt '' AnnularCut.ring s) J.region ∧
      Tendsto (fun w : ℂ => localCoord E (value (f (pt (Complex.exp (w - (s : ℂ)))))))
        (𝓝[J.openStrip] (s : ℂ)) (𝓝 1) ∧
      ∀ z ∉ closure (pt '' AnnularCut.ring s), f z = pole := by
    refine ⟨hspec0.1, ?_, hspec0.2.2⟩
    have h := hspec0.2.1
    rw [ho] at h
    exact h
  obtain ⟨hfext, hfnorm, hfpole⟩ := hspec
  -- uniqueness
  have hfbij : BijOn f (pt '' Ann r 1) J.region := hfext.1.2.2.1
  set G : ℂ → ℂ := fun z => value (F0 z) with hG
  have hGinj : InjOn G (Ann r 1) := fun x hx y hy h => hF0inj hx hy (by
    rw [← Lib.GrownTip.pt_value (hF0fin x hx), ← Lib.GrownTip.pt_value (hF0fin y hy)]
    exact congrArg pt h)
  have hfm : ∀ z ∈ Ann r 1, ∃ x ∈ Ann r 1, f (pt z) = F0 x := by
    intro z hz
    have h1 := hfbij.mapsTo (mem_image_of_mem pt hz)
    rw [← himage] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
    exact ⟨x, hx, by rw [← e, hptc x (hsubc hx)]⟩
  have hffin : ∀ z ∈ Ann r 1, f (pt z) ≠ pole := by
    intro z hz
    obtain ⟨x, hx, e⟩ := hfm z hz
    rw [e]; exact hF0fin x hx
  set h : ℂ → ℂ := fun z => Function.invFunOn G (Ann r 1) (value (f (pt z))) with hh
  have hhF : ∀ z ∈ Ann r 1, h z ∈ Ann r 1 ∧ F0 (h z) = f (pt z) := by
    intro z hz
    obtain ⟨x, hx, e⟩ := hfm z hz
    have h1 : h z = x := by
      show Function.invFunOn G (Ann r 1) (value (f (pt z))) = x
      rw [e]
      exact hGinj.leftInvOn_invFunOn hx
    rw [h1]
    exact ⟨hx, e.symm⟩
  have hhb : BijOn h (Ann r 1) (Ann r 1) := by
    refine ⟨fun z hz => (hhF z hz).1, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · have h1 : f (pt x) = f (pt y) := by rw [← (hhF x hx).2, ← (hhF y hy).2, e]
      exact OnePoint.coe_injective (hfbij.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h1)
    · have h1 : F0 y ∈ J.region := by
        rw [← himage]
        exact ⟨pt y, mem_image_of_mem pt hy, hptc y (hsubc hy)⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hfbij.surjOn h1
      refine ⟨x, hx, hF0inj (hhF x hx).1 hy ?_⟩
      rw [(hhF x hx).2, e]
  have hhd : DifferentiableOn ℂ h (Ann r 1) := by
    have hGb : BijOn G (Ann r 1) (G '' Ann r 1) := hGinj.bijOn_image
    have hk := Lib.RingGrowth.differentiableOn_inv (Lib.RingGrowth.isOpen_ann r 1) hF0d hGb
    have hfd : DifferentiableOn ℂ (fun z => value (f (pt z))) (Ann r 1) := fun z hz =>
      (hfext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hffin z hz)).differentiableWithinAt
    refine hk.comp hfd fun z hz => ?_
    obtain ⟨x, hx, e⟩ := hfm z hz
    exact ⟨x, hx, by show value (F0 x) = value (f (pt z)); rw [e]⟩
  set zs : ℕ → ℂ := fun n => ((Real.exp (-(s / ((n : ℝ) + 2))) : ℝ) : ℂ) with hzs
  set ws : ℕ → ℂ := fun n => ((s - s / ((n : ℝ) + 2) : ℝ) : ℂ) with hws
  have hsn : ∀ n : ℕ, 0 < s / ((n : ℝ) + 2) ∧ s / ((n : ℝ) + 2) < s := fun n =>
    ⟨div_pos hs (by positivity), div_lt_self hs (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)⟩
  have hsn0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hwsS : ∀ n, (ws n).re ∈ Ioo 0 s := fun n => by
    simp only [hws, Complex.ofReal_re]
    exact ⟨by linarith [(hsn n).2], by linarith [(hsn n).1]⟩
  have hzsw : ∀ n, Complex.exp (ws n - (s : ℂ)) = zs n := fun n => by
    simp only [hws, hzs, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hzsA : ∀ n, zs n ∈ Ann r 1 := fun n => hzsw n ▸ hexpJ _ (hwsS n)
  have hzsn : ∀ n, ‖zs n‖ = Real.exp (-(s / ((n : ℝ) + 2))) := fun n => by
    simp only [hzs, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hzs1 : Tendsto (fun n => ‖zs n‖) atTop (𝓝 1) := by
    simp only [hzsn]
    have h1 := (Real.continuous_exp.tendsto _).comp hsn0.neg
    rwa [neg_zero, Real.exp_zero] at h1
  have hfz : Tendsto (fun n => value (E (F0 (h (zs n))))) atTop (𝓝 1) := by
    have h1 : Tendsto ws atTop (𝓝[J.openStrip] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hwsS⟩
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hsn0.const_sub s)
      rwa [sub_zero] at h2
    refine (hfnorm.comp h1).congr fun n => ?_
    show localCoord E (value (f (pt (Complex.exp (ws n - (s : ℂ)))))) = value (E (F0 (h (zs n))))
    rw [hzsw, (hhF _ (hzsA n)).2, hval _ (hffin _ (hzsA n))]
  -- `h` keeps the outer edge
  have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
  have hEreg : ∀ p ∈ I.outer.region, ContinuousAt (fun p => value (E p)) p ∧ ‖value (E p)‖ < 1 :=
    chart_inv I hI
  have hfill : I.stub.trace ⊆ I.outer.region := fun p hp =>
    hI.2.1 (fun h => connectedComponentIn_subset _ _ h hp)
  have hFout : ∀ x ∈ cAnn (q I), ‖x‖ < 1 → F x ∈ I.outer.region := by
    intro x hx hx1
    rcases hx.1.lt_or_eq with h1 | h1
    · exact (hFreg x ⟨h1, hx1⟩).1
    · exact hfill (piece_edge I hI x h1.symm)
  have hh1 : Tendsto (fun n => ‖h (zs n)‖) atTop (𝓝 1) := by
    rw [tendsto_order]
    refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (hhF _ (hzsA n)).1.2.trans hb⟩
    by_contra hcon
    have hfreq : ∃ᶠ n in atTop, ‖h (zs n)‖ ≤ b := (not_eventually.1 hcon).mono fun n hn => not_lt.1 hn
    obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop hfreq
    set T : Set ℂ := cAnn r ∩ closedBall 0 b with hT
    have hTc : IsCompact T := (isCompact_closedBall (0 : ℂ) b).inter_left
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    obtain ⟨x, hx, ψ, hψ, hxt⟩ := hTc.tendsto_subseq (x := fun n => h (zs (φ n)))
      (fun n => ⟨hsubc (hhF _ (hzsA _)).1, mem_closedBall_zero_iff.2 (hφb n)⟩)
    have hxb : ‖x‖ < 1 := (mem_closedBall_zero_iff.1 hx.2).trans_lt hb
    have hgx1 : ‖g x‖ < 1 := by
      rcases hx.1.1.lt_or_eq with h1 | h1
      · exact (hgring ⟨h1, hxb⟩).2
      · exact mem_ball_zero_iff.1 (hKs (Lib.GrownTip.inner_to_hull hr0 hr1 hKc hg.cont hg.diff hg.bij
          hg.edge h1.symm).1)
    have hp := hFout (g x) (hgcl hx.1) hgx1
    have h1 : Tendsto (fun n => F0 (h (zs (φ (ψ n))))) atTop (𝓝 (F0 x)) :=
      (hF0c x hx.1).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hxt, Eventually.of_forall fun n => hsubc (hhF _ (hzsA _)).1⟩)
    have h2 := (hEreg _ hp).1.tendsto.comp h1
    have h3 : Tendsto (fun n => value (E (F0 (h (zs (φ (ψ n))))))) atTop (𝓝 1) :=
      hfz.comp (hφ.comp hψ).tendsto_atTop
    have h4 := tendsto_nhds_unique h2 h3
    have h5 := (hEreg _ hp).2
    change value (E (F0 x)) = 1 at h4
    change ‖value (E (F0 x))‖ < 1 at h5
    rw [h4, norm_one] at h5
    exact lt_irrefl _ h5
  obtain ⟨c, hc, hrot⟩ := Lib.GrownRigid.eq_rotation hr0 hr1 hhd hhb zs hzsA hzs1 hh1
  have hc1 : c = 1 := by
    have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hc
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
    suffices g c = 1 from hg.edge.injOn hcs h1s (this.trans hg.one.symm)
    have hgc1 : ‖g c‖ = 1 := mem_sphere_zero_iff_norm.1 (hg.edge.mapsTo hcs)
    set θ : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (g c)) with hθ
    have hθm : θ ∈ Ico 0 (2 * π) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (g c))
      rwa [zero_add] at this
    have hcisθ : cis θ = g c := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (g c)
      rw [hgc1, Complex.ofReal_one, one_mul] at h1
      have h2 : Complex.arg (g c) = θ + toIcoDiv Real.two_pi_pos 0 (Complex.arg (g c)) * (2 * π) := by
        rw [hθ, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
      have h3 : cis θ = Complex.exp (Complex.arg (g c) * Complex.I) := by
        rw [cis, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (g c)), ?_⟩
        have h4 := congrArg (fun x : ℝ => (x : ℂ)) h2
        push_cast at h4 ⊢
        linear_combination (-Complex.I) * h4
      rw [h3, h1]
    rcases hθm.1.eq_or_lt with h0 | h0
    · rw [← hcisθ, ← h0]; simp [cis]
    exfalso
    have hfull : θ ∈ Ioo 0 fullTurn := ⟨h0, hθm.2⟩
    obtain ⟨a, ha, hlim⟩ := hfit.2.2 θ hfull
    have hczs : ∀ n, c * zs n ∈ Ann r 1 := fun n => by
      have := hzsA n
      exact ⟨by rw [norm_mul, hc, one_mul]; exact this.1, by rw [norm_mul, hc, one_mul]; exact this.2⟩
    have hzsT : Tendsto zs atTop (𝓝 1) := by
      have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp hzs1
      rw [Complex.ofReal_one] at h1
      refine h1.congr fun n => ?_
      show ((‖zs n‖ : ℝ) : ℂ) = zs n
      rw [hzsn]
    have hgt : Tendsto (fun n => g (c * zs n)) atTop (𝓝 (cis θ)) := by
      rw [hcisθ]
      have h1 : Tendsto (fun n => c * zs n) atTop (𝓝[cAnn r] c) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hsubc (hczs n)⟩
        simpa using hzsT.const_mul c
      exact (hg.cont c ⟨by rw [hc]; exact hr1.le, hc.le⟩).tendsto.comp h1
    have h1 := hread ℕ atTop (fun n => g (c * zs n)) θ a (Eventually.of_forall fun n => hgring (hczs n)) hgt hlim
    have h2 : Tendsto (fun n => value (E (F0 (h (zs n))))) atTop (𝓝 (cis a)) :=
      h1.congr fun n => by
        show value (E (F0 (c * zs n))) = value (E (F0 (h (zs n))))
        rw [hrot (hzsA n)]
    have h3 := tendsto_nhds_unique h2 hfz
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h3
    have h4 : a = k * (2 * π) := by
      have h5 := congrArg Complex.im hk
      simpa using h5
    have ha' : a < 2 * π := ha.2
    have hk0 : (0 : ℝ) < k := by
      have := ha.1
      rw [h4] at this
      exact pos_of_mul_pos_left this (by positivity)
    have hk1 : (k : ℝ) < 1 := by
      rw [h4] at ha'
      nlinarith [Real.pi_pos]
    have h6 : (0 : ℤ) < k := by exact_mod_cast hk0
    have h7 : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  have hfring : EqOn f f0 (pt '' AnnularCut.ring s) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Ann r 1 := hz
    rw [hptc z (hsubc hz'), ← (hhF z hz').2, hrot hz', hc1]
    simp
  have hfeq : EqOn f f0 (closure (pt '' AnnularCut.ring s)) :=
    hfring.of_subset_closure hfext.2 hfc subset_closure Subset.rfl
  refine ⟨hfext, fun z hz => ?_, hfpole⟩
  have h1 : pt z ∈ closure (pt '' AnnularCut.ring s) := by rw [hJcl]; exact mem_image_of_mem pt hz
  show f (pt z) = I.map (pt (g z))
  rw [hfeq h1, hptc z hz]


/-- PIECE region. The new fill lies in the outer region, and the new region is the image of the disc minus the hull. -/
theorem piece_region (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (ho : J.outer = I.outer) (hs : J.stub = stubAfter I (A.part 0 T)) :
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
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have hBt : (A.part 0 T).trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hBA : (A.part 0 T).trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2.le)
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
  have hγT : ∀ t ∈ Icc (0 : ℝ) T, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hT.2.le⟩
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

end IGBlueprint.QGrown
end
