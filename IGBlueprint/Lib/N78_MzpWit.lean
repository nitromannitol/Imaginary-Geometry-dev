import IGBlueprint.Lib.N78_MzpSep
import IGBlueprint.Lib.N78_MofExp

/-!
# Node 78.1, `cx_cond`: a witness knows the condition on its field

`trial_reads`: for a good trial the seeds are on the sides of the traversal, and the held auxiliary is the image of a set of the chart which leaves the open half plane only at a point
of the wall off the traversal. `held_end`: so the held line of a field with the same image ends on the wall, off the boundary line.
**`witness_reads`**: a witness of a field with `both` has the value `(rec, two)` and its field has `condF`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mof (Cnd stp)
open IGBlueprint.Lib.N78_Mxv
open IGBlueprint.Lib.N78_Mxf (Witness lensAtSeed pointAtSeed)
open IGBlueprint.Lib.N78_Mzf (both)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {e : Exp} {j : Bool} {sm sh : ℂ}

/-- The path of a ray which lands at a real point `≠ 0` is in the open half plane before its end. -/
theorem lim_run {γ : Ray} {u : ℂ} {y : ℝ} (hu : u ∈ H) (hf : N28_2Fin.Fine (around hWin u) γ) (hy : y ≠ 0) (hl : Ray.lands hWin u γ (realPt y)) :
    (∀ s ∈ Ico (0 : ℝ) 1, (Ray.limitPath hWin u γ).run s ∈ half) ∧ (Ray.limitPath hWin u γ).run 1 = realPt y := by
  have hid : atInfinity (id : ℂ → ℂ) = id := OnePoint.map_id
  obtain ⟨h1, h2, ψ, -, -, h3, h4⟩ := N78_Bax.aux_clock (π := id) hu hf hy hl (injOn_id _) (by rw [hid]; exact continuousOn_id)
  rw [hid, N72_2Fin.map_id'] at h1 h2 h4
  refine ⟨fun s hs => ?_, h2⟩
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]
    exact (show (Ray.limitPath hWin u γ).run 0 = pt u from h1) ▸ ⟨u, hu, rfl⟩
  · obtain ⟨t, ht, rfl⟩ : s ∈ ψ '' _ := by rw [h3]; exact ⟨h, hs.2⟩
    rw [h4 t ht]
    exact ⟨_, N25_6Fin.mem_around_hWin.1 (hf.walks.pos_mem ht), rfl⟩

/-- Its trace. -/
theorem trace_sub {c : Curve} {w : Sph} (h1 : ∀ s ∈ Ico (0 : ℝ) 1, c.run s ∈ half) (h2 : c.run 1 = w) : c.trace ⊆ insert w half := by
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le hs.2 with h | h
  · rw [h]; exact .inl h2
  · exact .inr (h1 s ⟨hs.1, h⟩)

theorem insert_cl {y : ℝ} (hy : y ≠ 0) : insert (realPt y) half ⊆ closure half \ {pt 0, pole} := by
  rintro q (rfl | ⟨z, hz, rfl⟩)
  · refine ⟨N9_8.realPt_mem_closure_half y, ?_⟩
    rintro (h | h)
    · exact hy (by exact_mod_cast (OnePoint.coe_injective h : (y : ℂ) = 0))
    · exact absurd h (OnePoint.coe_ne_infty _)
  · refine ⟨subset_closure ⟨z, hz, rfl⟩, ?_⟩
    rintro (h | h)
    · have h1 : z = 0 := OnePoint.coe_injective h
      rw [h1] at hz; exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hz)
    · exact absurd h (OnePoint.coe_ne_infty _)

theorem real_off (y : ℝ) : realPt y ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 : z = (y : ℂ) := OnePoint.coe_injective h
  have h2 : 0 < z.im := hz
  rw [h1, Complex.ofReal_im] at h2
  exact lt_irrefl _ h2

/-- The lens of a logarithm and its seed. -/
theorem gap_facts {q : Curve} {s : ℂ} (h : ∃ l, gapLensProp (heldLift q) s l) :
    gapLensProp (heldLift q) s (gapLens (heldLift q) s) ∧ gapSeed (heldLift q) s ∈ H ∧ (gapLens (heldLift q) s).liftMap (gapSeed (heldLift q) s) = s := by
  have g : gapLensProp (heldLift q) s (gapLens (heldLift q) s) := Classical.epsilon_spec h
  obtain ⟨u, hu, hv⟩ := g.2.2.2
  exact ⟨g, Classical.epsilon_spec (p := fun u => u ∈ H ∧ (gapLens (heldLift q) s).liftMap u = s) ⟨u, hu, hv⟩⟩

/-- **What a good trial shows.** -/
theorem trial_reads (hp : p.good) {x : DirectedPair} {γ : Ray × Ray} (hG : SeedM.Good (sj j x)) (h0 : SeedM.Good x) (hr : ROk p e (x, γ)) (hB : Base e x γ)
    (hL : Logs e j (pr x j) sm sh) :
    Cnd (near e j (!j)) (trv sm (sj j x)) (gapSeed (heldLift (pr x j)) sm) ∧ Cnd (!near e j (!j)) (trv sh (sj j x)) (gapSeed (heldLift (pr x j)) sh) ∧
      ∃ (C : Set Sph) (y : ℝ), y ≠ 0 ∧ IsClosed C ∧ C ⊆ insert (realPt y) half ∧ realPt y ∈ C ∧ realPt y ∉ (trv sh (sj j x)).trace ∧
        (aux e x γ j).trace = atInfinity (gapLens (heldLift (pr x j)) sh).project '' C := by
  have hs : e.side false ≠ e.side true := hB.2.2.2.1
  obtain ⟨-, k1, k2, -, -⟩ := (base_iff e x γ).1 hB
  have ho := good_lifts hG
  have hi := N78_Mlp.exp_inj ho
  have hz : ∀ i, e.seed i ≠ 0 := seed_ne hB
  obtain ⟨s₁, e1, l1, -, -, -, -⟩ := place hp h0 ho (k1 (!j)).1
  obtain ⟨s₂, e2, l2, u2, v2, p2, -⟩ := place hp h0 ho (k1 j).1
  rw [exp_logSeed (hz _)] at e1 e2
  obtain ⟨a1, a2, a3⟩ := (same_iff ho).1 hL.2.2
  have hg : ∀ {s : ℂ}, (∃ l, gapLensProp (heldLift (pr x j)) s l) → s ∈ (heldLift (pr x j)).gapRegion ((heldLift (pr x j)).translate 1) := fun {s} ⟨l, g⟩ => by
    obtain ⟨q, -, hq⟩ := g.1.2.1
    have := g.2.2.1
    rw [hq] at this; exact connectedComponentIn_subset _ _ this
  obtain rfl : s₁ = sm := hi (gap_hel ho l1).1 (hg a1) (e1.trans hL.1.symm)
  obtain rfl : s₂ = sh := hi (gap_hel ho l2).1 (hg a2) (e2.trans hL.2.1.symm)
  rw [near_not hs] at l2 u2 p2
  obtain ⟨g1, z1, y1⟩ := gap_facts a1
  obtain ⟨g2, z2, y2⟩ := gap_facts a2
  have hc := N77_2Fin.core_of_ordered ho
  obtain ⟨χ₁, T₁⟩ := Msc.exists_tra hc g1.1
  obtain ⟨χ₂, T₂⟩ := Msc.exists_tra hc g2.1
  have c1 := (Msc.side_chart hc g1.1 T₁ z1 y1 (near e j (!j))).1.1 l1
  have S2 := Msc.side_chart hc g2.1 T₂ z2 y2 (!near e j (!j))
  have c2 := S2.1.1 l2
  obtain ⟨b1, b2, b3⟩ := S2.2 l2
  refine ⟨c1, c2, ?_⟩
  set X := trv s₂ (sj j x) with hX
  set z := gapSeed (heldLift (pr x j)) s₂ with hzd
  have hgood : N5_3Fin.Good X := T₂.good hc.lg
  have hC : Cnd (!near e j (!j)) X z := c2
  have hof : (pocketOf X z).ofChord X := (N78_Mpk.at_spec hC.1).1
  obtain ⟨y, hy, -⟩ := k2 j
  have hy1 : if (!near e j (!j)) = true then 0 < y else y < 0 := by
    have h1 := hy.1
    by_cases h : e.side j ≠ j
    · rw [ite_eq_left h] at h1; rwa [ite_eq_left ((side_pos hs j).1 h)]
    · rw [ite_eq_right h] at h1; rwa [ite_eq_right fun h' => h ((side_pos hs j).2 h')]
  have hy0 : y ≠ 0 := by
    split_ifs at hy1
    · exact hy1.ne'
    · exact hy1.ne
  have hfine : N28_2Fin.Fine (around hWin (chartSeed e x j)) (rayOf γ j) := by rw [around_height (E3.seed_height (k1 j).1)]; exact (hr j (k1 j).1).2.2
  obtain ⟨r1, r2⟩ := lim_run v2 hfine hy0 hy.2
  set lim := Ray.limitPath hWin (chartSeed e x j) (rayOf γ j) with hlim
  have r3 : lim.trace ⊆ insert (realPt y) half := trace_sub r1 r2
  have r4 := r3.trans (insert_cl hy0)
  have hcc : ContinuousOn (pocketOf X z).chart (closure half) := hof.2.2.2.2.1.1.1.2
  obtain ⟨y', w1, w2, w3, -⟩ := Msc.base_pt hof ((ray_wall hC y).2 hy1)
  have hy' : y' ≠ 0 := fun h => by
    have h1 : 0 < (pocketOf X z).side.sign * y' := w1
    rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  refine ⟨(pocketOf X z).chart '' lim.trace, y', hy', ?_, ?_, ⟨realPt y, ⟨1, ⟨zero_le_one, le_rfl⟩, r2⟩, w2⟩, w3, ?_⟩
  · exact ((N19_2.isCompact_trace lim).image_of_continuousOn (hcc.mono fun q hq => (r4 hq).1)).isClosed
  · rintro _ ⟨q, hq, rfl⟩
    rcases r3 hq with h | h
    · rw [h, w2]; exact .inl rfl
    · obtain ⟨w, hw, e⟩ := (N7_3Pocket.dom_in hof (N9_8.image_half hof ▸ mem_image_of_mem _ h)).1
      exact .inr ⟨w, hw, e⟩
  · show (lim.map (atInfinity (lensOf e x j).project)).trace = _
    rw [N53_2Fin.trace_map_on ((N78_Bon.lens_ok h0 (k1 j).1).2.mono r4), image_image]
    refine image_congr fun w hw => ?_
    have hw1 := r4 hw
    induction w using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hw1.2
    | coe v =>
      have hv : v ∈ closure H := N29_7Fin.mem_clH.2 (show 0 ≤ v.im from N1_1.mem_closure_half hw1.1)
      have h3 := Msc.chart_ne_pole hgood.1 hgood.2.2.1 hof hv
      show pt ((lensOf e x j).project v) = atInfinity _ ((pocketOf X z).chart (pt v))
      rw [← p2 v hv, b3 v hv, IGBlueprint.E3.atInfinity_eq, ite_eq_right h3]
      rfl

/-- **The held line of the field ends on the wall.** -/
theorem held_end {q : Curve} {b : Passage} {P : DirectedPair} (ho : orderedLifts (heldLift q) b P) {s : ℂ} (hH : ∃ l, gapLensProp (heldLift q) s l) {X L : Curve}
    {y : ℝ} (hy : y ≠ 0) (r1 : ∀ s ∈ Ico (0 : ℝ) 1, L.run s ∈ half) (r2 : L.run 1 = realPt y) {C : Set Sph} {y' : ℝ} (hy' : y' ≠ 0) (hC : IsClosed C)
    (C1 : C ⊆ insert (realPt y') half) (C2 : realPt y' ∈ C) (hX : realPt y' ∉ X.trace)
    (he : ((L.through X.trace).map (atInfinity (gapLens (heldLift q) s).project)).trace = atInfinity (gapLens (heldLift q) s).project '' C) :
    (L.through X.trace).finish ∉ X.trace := by
  have g := (gap_facts hH).1
  obtain ⟨f1, f2⟩ := N78_Bon.lens_facts ho.1.1 (line_next ho) g.1 (N78_Mlp.exp_inj ho)
  set f := atInfinity (gapLens (heldLift q) s).project with hf
  set τ := L.firstTime X.trace with hτ
  have hm : τ ∈ Icc (0 : ℝ) 1 := N78_Myu.first_mem L X.trace
  have e1 : (L.through X.trace).trace = L.run '' Icc 0 τ := N60_4Fin.part_tr L le_rfl hm.1 hm.2
  have e2 : (L.through X.trace).finish = L.run τ := N47_3Fin.run_part_one _ _ _
  have hsub : (L.through X.trace).trace ⊆ insert (realPt y) half := by
    rw [e1]; exact (image_mono (Icc_subset_Icc_right hm.2)).trans (trace_sub r1 r2)
  rw [N53_2Fin.trace_map_on (f2.mono (hsub.trans (insert_cl hy)))] at he
  have hfi : InjOn f half := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [f1 hu hv (OnePoint.coe_injective h)]
  have hw : ∀ q ∈ half, f (realPt y') ≠ f q := fun q hq => wall_apart ho g.1 hy' hq
  -- the end of the whole line is reached
  have hin : realPt y ∈ (L.through X.trace).trace := by
    by_contra hn
    obtain ⟨r, r3, r4⟩ : f (realPt y') ∈ f '' (L.through X.trace).trace := by rw [he]; exact mem_image_of_mem f C2
    rcases hsub r3 with h | h
    · exact hn (h ▸ r3)
    · exact hw r h r4.symm
  have hst : L.run 0 ∈ (L.through X.trace).trace := by rw [e1]; exact ⟨0, ⟨le_rfl, hm.1⟩, rfl⟩
  have hend : realPt y = realPt y' := same_end (f := f) (isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn) hC ⟨_, hst, r1 0 ⟨le_rfl, one_pos⟩⟩ hin (real_off y) hsub C1 hfi hw he.symm
  have h1 : τ = 1 := by
    rw [e1] at hin
    obtain ⟨t, t1, t2⟩ := hin
    by_contra hn
    exact real_off y (t2 ▸ r1 t ⟨t1.1, t1.2.trans_lt (lt_of_le_of_ne hm.2 hn)⟩)
  rw [e2, h1, r2, hend]; exact hX

/-- **A witness of a field with `both`.** -/
theorem witness_reads (hp : p.good) {δ : Decor} {u D : ℝ} {G : Set (DirectedPair × (Ray × Ray))} {x x' : DirectedPair} {γ : Ray × Ray} {h : HField}
    (hG : SeedM.Good (sj j x)) (hL : Logs e j (pr x j) sm sh) (hX : (graphPath p.q (movingWord p j) h).Simple)
    (hF : N28_2Fin.Fine (around hWin (gapSeed (heldLift (pr x j)) sh)) (seedLine p.q (movingWord p j) (gapSeed (heldLift (pr x j)) sh) (turn p j (e.side j)) h))
    (hb : both p e j x h) (hG' : SeedM.Good (sj j x')) (h0 : SeedM.Good x') (hr : ROk p e (x', γ)) (hW : Witness p e δ u D j G x h x' γ) :
    val e j sm sh x' γ = (rec j sm x, two p j (near e j (!j)) sm sh (pr x j) h) ∧
      condF p j (near e j (!j)) (gapSeed (heldLift (pr x j)) sm) (gapSeed (heldLift (pr x j)) sh) h := by
  have ho := good_lifts hG
  have ho' := good_lifts hG'
  obtain ⟨-, l1, l2⟩ := logs_lens hG hL
  obtain ⟨-, hS, e1, w1, w2, w3, w4⟩ := hW
  have hsd : e.side false ≠ e.side true := hS.1.2.2.2.1
  have m1 : lensAtSeed (pr x j) (e.seed (!j)) = gapLens (heldLift (pr x j)) sm := by unfold lensAtSeed; rw [l1]
  have m2 : lensAtSeed (pr x j) (e.seed j) = gapLens (heldLift (pr x j)) sh := by unfold lensAtSeed; rw [l2]
  have m3 : pointAtSeed (pr x j) (e.seed (!j)) = gapSeed (heldLift (pr x j)) sm := by unfold pointAtSeed; rw [l1]
  have m4 : pointAtSeed (pr x j) (e.seed j) = gapSeed (heldLift (pr x j)) sh := by unfold pointAtSeed; rw [l2]
  rw [m1] at w1 w2 w3
  rw [m3] at w3
  rw [m2, m4] at w4
  obtain ⟨a1, a2, a3⟩ := (same_iff ho).1 hL.2.2
  obtain ⟨g1, z1, -⟩ := gap_facts a1
  obtain ⟨g2, z2, -⟩ := gap_facts a2
  rw [e1] at ho'
  have t1 : trv sm (sj j x') = graphPath p.q (movingWord p j) h := by
    show (gapLens (heldLift (pr x' j)) sm).traversal (relativeLift (heldLift (pr x' j)) (pr x' (!j))).packedLine = _
    rw [e1]; exact w2
  have t2 : trv sh (sj j x') = graphPath p.q (movingWord p j) h := by
    show (gapLens (heldLift (pr x' j)) sh).traversal (relativeLift (heldLift (pr x' j)) (pr x' (!j))).packedLine = _
    rw [e1, ← trav_dom ho' g1.1 g2.1 g1.2.1 g2.2.1 a3]; exact w2
  have t3 : out sm (sj j x') = out sm (sj j x) := by
    funext i
    show (if Same (pr x' j) (TopologicalSpace.denseSeq ℂ i) (TopologicalSpace.denseSeq ℂ i) ∧ ¬ Same (pr x' j) sm (TopologicalSpace.denseSeq ℂ i) then
        (gapLens (heldLift (pr x' j)) (TopologicalSpace.denseSeq ℂ i)).traversal (relativeLift (heldLift (pr x' j)) (pr x' (!j))).packedLine else Curve.const pole) =
      if Same (pr x j) (TopologicalSpace.denseSeq ℂ i) (TopologicalSpace.denseSeq ℂ i) ∧ ¬ Same (pr x j) sm (TopologicalSpace.denseSeq ℂ i) then
        (gapLens (heldLift (pr x j)) (TopologicalSpace.denseSeq ℂ i)).traversal (relativeLift (heldLift (pr x j)) (pr x (!j))).packedLine else Curve.const pole
    rw [e1]
    split_ifs with hc
    · obtain ⟨c1, c2⟩ := hc
      have c3 := ((same_iff ho).1 c1).1
      obtain ⟨g, -, -⟩ := gap_facts c3
      exact w1 _ g.1 g.2.1 fun hd => c2 ((same_iff ho).2 ⟨a1, c3, hd.symm⟩)
    · rfl
  have hL' : Logs e j (pr x' j) sm sh := by rw [e1]; exact hL
  obtain ⟨q1, q2, C, y', y1, y2, y3, y4, y5, y6⟩ := trial_reads hp hG' h0 hr hS.1 hL'
  rw [e1] at q1 q2 y6
  rw [t1] at q1
  rw [t2] at q2 y5
  rw [w4] at y6
  obtain ⟨b1, y, b2, b3, b4⟩ := hb
  have hzH : N78_Mxy.zH e j x = gapSeed (heldLift (pr x j)) sh := m4
  have hzM : N78_Mxy.zM e j x = gapSeed (heldLift (pr x j)) sm := m3
  unfold N78_Mzf.heldRay at b3 b4
  rw [hzH] at b3 b4
  have b1 : N78_Myu.Joined (graphPath p.q (movingWord p j) h) (seedCurve p.q (movingWord p j) (gapSeed (heldLift (pr x j)) sm) 0 h) := by
    have := b1
    unfold N78_Myu.JoinedAt at this
    rwa [hzM] at this
  obtain ⟨r1, r2⟩ := lim_run z2 hF b2 b3
  have hend := held_end ho a2 (X := graphPath p.q (movingWord p j) h) (L := seedCurve p.q (movingWord p j) (gapSeed (heldLift (pr x j)) sh) (turn p j (e.side j)) h)
    b2 r1 r2 y1 y2 y3 y4 y5 y6
  refine ⟨?_, ⟨q1.2, q2.2.trans (by cases near e j (!j) <;> simp)⟩, ⟨⟨hX, b1⟩, y, b2, ?_, ?_⟩, ?_⟩
  · refine Prod.ext (Prod.ext e1 t3) (Prod.ext t1 (Prod.ext w3 (Prod.ext ?_ t2)))
    show aux e x' γ j = _
    rw [w4]
    show _ = (stp p.q (movingWord p j) (turn p j (flag j (!near e j (!j)))) _ h).map _
    rw [flag_other hsd]; rfl
  · rw [flag_other hsd]; exact b3
  · rw [flag_other hsd]; exact b4
  · rw [flag_other hsd]; exact hend

end IGBlueprint.Lib.N78_Mzp
