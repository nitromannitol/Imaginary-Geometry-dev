import IGBlueprint.Lib.N69_4FinPak
import IGBlueprint.Lib.N69_1FinAsm

/-!
# Node 69.4: the assembly

`of_steps`: 69.4 from 69.1, 69.2, a part of 66.3 (`N56_9Fin.Used66_3`), 35.3 and the two steps `SideStep`, `TailStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont Bk ft ft_mem)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)

local notation "I" => unitInterval

variable {J : SlitJourney} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField}

theorem extreme_not (s : Side) : HitProgram.extreme s ∉ HitProgram.dictionary D := fun h => by
  have h1 := (h.1.2 (s.θ + π) (by simp [HitProgram.extreme, HitProgram.letters])).1
  have hp := Real.pi_pos
  cases s
  · have h2 := h1.2
    simp only [Side.θ, Side.sign] at h2
    linarith
  · have h2 := h1.1
    simp only [Side.θ, Side.sign] at h2
    linarith

/-- The source of the first copy is not its closing. -/
theorem fst_ne (hJ : J.ofAccess K w u g) : J.fst.source ≠ J.fst.closing := by
  obtain ⟨-, -, -, -, -, -, -, -, -, jc, -⟩ := hJ
  obtain ⟨⟨⟨-, h1, h2⟩, h3⟩, -⟩ := (jc ⟨0, Nat.zero_lt_succ _⟩).1
  intro e
  have h0 : realPt 0 = pt 0 := by unfold realPt; simp
  have hz : pt 0 ∈ closure half := h0 ▸ frontier_subset_closure (N47_2Fin.realPt_front 0)
  exact OnePoint.infty_ne_coe (0:ℂ) (h3 (frontier_subset_closure N17_2Far.pole_mem_frontier) hz (h2.trans (e.trans h1.symm)))

/-- The path of 69.1 before the seam and the path after the seam fit. -/
theorem fit_of (hs : properShape K w u g (geometricBanks K w u g)) {q : HitProgram} {P T : Curve} (h : TailOk J D K w u g q T)
    (hy : seam J ∈ (geometricBanks K w u g).contacts) (hP : P.Simple) (hf : P.finish = seam J)
    (hsub : P.trace ⊆ (fullLift K w u g).run '' Icc (ft (fullLift K w u g) (seam J)) 1) : Fit P T :=
  ⟨hP, h.simple, hf.trans h.start.symm, fun _ h1 h2 => (cut_unique hs.2.2.2.2.1.1 hy (h.sub h2) (hsub h1)).trans h.start.symm⟩

/-- **The paths of the dictionary, for one field.** -/
theorem dict_paths {W₁ : HitProgram → Curve} (hs : properShape K w u g (geometricBanks K w u g)) (h1 : N69_1Fin.reachCommon D K w u g W₁)
    (h2 : ∀ x ∈ commonInterior (geometricBanks K w u g), precedingRead D K w u g W₁ x) (hy : seam J ∈ (geometricBanks K w u g).contacts)
    (hy' : seam J = pt 0 ∨ seam J ∈ commonInterior (geometricBanks K w u g))
    (hT : ∀ q ∈ N69_1Fin.Pool, (∀ i l, q.tests = i::l → coverDisk u (seam J) ∉ pt '' D.tests i.2) → ∃ T, TailOk J D K w u g q T) :
    ∃ W₀ : HitProgram → Curve, (∀ p ∈ HitProgram.dictionary D, ∃ Y, Pth J D K w u g p Y ∧ Y.through {seam J} = (W₀ p).through {seam J}) ∧
      (∀ W : HitProgram → Curve, (∀ p ∈ HitProgram.dictionary D, Pth J D K w u g p (W p) ∧ (W p).through {seam J} = (W₀ p).through {seam J}) →
        precedingRead D K w u g W (seam J)) ∧
      closure (⋃ p ∈ HitProgram.dictionary D, ((W₀ p).through {seam J}).trace) =
        ((fullLift K w u g).after ((fullLift K w u g).through {seam J})).trace := by
  have hO := hs.2.2.2.2.1.1
  have hcX : ContinuousOn (coverDisk u) (fullLift K w u g).trace := hs.1.2.2.2.2.1
  rcases hy' with h0 | hc
  · have key : ∀ p ∈ HitProgram.dictionary D, ∃ T, TailOk J D K w u g p T := fun p hp =>
      hT p ⟨hp.1, hp.2.1⟩ fun i l e => by rw [h0, N57_2Fin.cov_zero]; exact hp.2.2 i l e
    choose! T hTT using key
    have hthr : ∀ p ∈ HitProgram.dictionary D, ∀ Y, Pth J D K w u g p Y → (Y.through {seam J}).start = pt 0 ∧ (Y.through {seam J}).finish = pt 0 ∧
        (Y.through {seam J}).trace = {pt 0} := fun p hp Y hY => by
      have e0 : Y.firstTime {seam J} = 0 := by rw [h0, ← hY.start]; exact N15_1.firstTime_run hY.simple ⟨le_rfl, zero_le_one⟩
      have e1 : Y.through {seam J} = Y.part 0 0 := by unfold Curve.through; rw [e0]
      rw [e1, N15_1.trace_part Y le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
      exact ⟨(N47_3Fin.run_part_zero Y 0 0).trans hY.start, (N47_3Fin.run_part_one Y 0 0).trans hY.start, congrArg _ hY.start⟩
    have hft : ft (fullLift K w u g) (seam J) = 1 := by
      have h3 : ft (fullLift K w u g) (seam J) ∈ (fullLift K w u g).times (pt 0) := ⟨ft_mem _ _, by rw [← h0]; exact first_run ((N69_1Fin.ord_bk hO).sub hy.1)⟩
      rwa [hs.2.2.1] at h3
    refine ⟨T, fun p hp => ⟨T p, pth_seed h0 hp (hTT p hp), rfl⟩, fun W hW => ⟨fun p hp => ?_, fun C hC hx => ?_⟩, ?_⟩
    · obtain ⟨e1, e2, -⟩ := hthr p hp _ (hW p hp).1
      exact ⟨((hW p hp).1.pass _).1.1, e1, e2.trans h0.symm, fun h => absurd h0 h⟩
    · have h4 := (N69_1Fin.ord_bk hO).lt hC
      have h5 : ft (fullLift K w u g) (seam J) ≤ ft (fullLift K w u g) C.enter := hx
      rw [hft] at h5
      exact absurd (h5.trans_lt h4) (not_lt.2 (ft_mem _ _).2)
    · rw [N69_1Fin.after_contact hO hy, hft, Icc_self, image_singleton, show (fullLift K w u g).run 1 = pt 0 from hs.2.1]
      have e : (⋃ p ∈ HitProgram.dictionary D, ((T p).through {seam J}).trace) = {pt 0} := by
        refine Subset.antisymm (iUnion₂_subset fun p hp => (hthr p hp _ (pth_seed h0 hp (hTT p hp))).2.2.subset) ?_
        have hd := N69_1Fin.held_dict D
        exact (hthr _ hd _ (pth_seed h0 hd (hTT _ hd))).2.2.symm.subset.trans (subset_biUnion_of_mem (u := fun p => ((T p).through {seam J}).trace) hd)
      rw [e, closure_singleton]
  · have h0 : seam J ≠ pt 0 := fun e => by
      have h3 := hc.1.2; rw [e] at h3
      have h4 : realPt 0 = pt 0 := by unfold realPt; simp
      have h5 := N47_2Fin.realPt_front 0
      rw [h4, N1_1.isOpen_half.frontier_eq] at h5; exact h5.2 h3
    have hr := h2 _ hc
    have hcl := (h1.1 _ hc).2
    refine ⟨W₁, fun p hp => ?_, fun W hW => read_congr (fun p hp => ⟨(hW p hp).2, ((hW p hp).1.pass _).1.1⟩) hr, hcl⟩
    obtain ⟨-, b1, b2, b3⟩ := hr.1 p hp
    obtain ⟨b4, -, -, b7⟩ := b3 h0
    set P := (W₁ p).through {seam J} with hP
    have hsub : P.trace ⊆ (fullLift K w u g).run '' Icc (ft (fullLift K w u g) (seam J)) 1 := by
      rw [← N69_1Fin.after_contact hO hy]
      change P.trace ⊆ ((IGBlueprint.fullLift K w u g).after ((IGBlueprint.fullLift K w u g).through {seam J})).trace
      rw [← hcl]
      exact (subset_biUnion_of_mem (u := fun p => ((W₁ p).through {seam J}).trace) hp).trans subset_closure
    have hsub' : P.trace ⊆ (fullLift K w u g).trace := hsub.trans (image_mono (Icc_subset_Icc_left (ft_mem _ _).1))
    have hPt : (P.map (coverDisk u)).finish = coverDisk u (seam J) := by
      have g1 : ContinuousOn (coverDisk u ∘ P.run) (Icc 0 1) := hcX.comp (run_cont P).continuousOn fun t ht => hsub' ⟨t, ht, rfl⟩
      exact (N11_3Fin.ends_ofFun g1).2.trans (congrArg (coverDisk u) b2)
    obtain ⟨T, hT1⟩ := hT (pending p D u P) (N69_1Fin.pool_suffix (l := p.tests) (o := p.last) ⟨hp.1, hp.2.1⟩ (pend_suffix _ _))
      fun i l e => by rw [← hPt]; exact pend_head _ _ i l e
    have hF := fit_of hs hT1 hy b4 b2 hsub
    refine ⟨glue P T, pth_glue hT1 hF hcX b1 hsub' b7, ?_⟩
    have := hF.through_y
    rwa [hT1.start] at this

/-- **69.4 from its inputs and the two steps.** -/
theorem of_steps (h1 : N69_1Fin.Statement) (h2 : N69_2Fin.Statement) (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3)
    (hS : SideStep) (hT : TailStep) : Statement := by
  intro D K w u hK hw hu hD
  filter_upwards [h1 D K w u hK hw hu hD, h2 K w u hK hw hu, (h66 K w u hK hw hu).1.2.2, (h66 K w u hK hw hu).2, contact_ae h66 h35 hK hw hu,
    hS K w u hK hw hu, hT D K w u hK hw hu hD] with g g1 g2 g3 g4 g5 g6 g7 hl
  obtain ⟨J, hJ⟩ := g2 hl
  obtain ⟨W₁, k1, k2⟩ := g1
  obtain ⟨hB, hT'⟩ := g7 J hJ
  obtain ⟨y1, y2⟩ := g5 J hJ
  have hs := g3.1
  have hO := hs.2.2.2.2.1.1
  have hbk := N69_1Fin.ord_bk hO
  have hc : seam J = pt 0 ∨ seam J ∈ commonInterior (geometricBanks K w u g) := y2.imp_right fun h => by
    refine ⟨⟨y1, h.1⟩, fun s => ?_⟩
    cases s
    · have hst : J.stem = stem K w u g := hJ.2.2.1
      have hm := hJ.2.2.2.2.2.2.2.1.2.2.2.2.2.1
      rw [hst] at hm
      exact g6 _ ⟨y1, h.1⟩ hm
    · exact h.2
  obtain ⟨W₀, m1, m2, m3⟩ := dict_paths hs k1 k2 y1 hc hT'
  choose! V hV using m1
  set W : HitProgram → Curve := fun p => if p ∈ HitProgram.dictionary D then V p else
    if p = .extreme .right then geometricBanks K w u g .right else geometricBanks K w u g .left with hW
  have w1 : ∀ p ∈ HitProgram.dictionary D, W p = V p := fun p hp => ite_eq_left hp
  have w2 : ∀ s, W (.extreme s) = geometricBanks K w u g s := fun s => by
    show (if _ then _ else _) = _
    rw [ite_eq_right (extreme_not s)]
    cases s
    · exact ite_eq_right fun h => by
        have h5 : (some (Side.left.θ + π) : Option ℝ) = some (Side.right.θ + π) := congrArg HitProgram.last h
        have h6 := Option.some.inj h5
        simp only [Side.θ, Side.sign] at h6
        linarith [Real.pi_pos]
    · exact ite_eq_left rfl
  have hD' : ∀ p ∈ HitProgram.dictionary D, Pth J D K w u g p (W p) ∧ (W p).through {seam J} = (W₀ p).through {seam J} := fun p hp => by
    rw [w1 p hp]; exact hV p hp
  have hE : ∀ s, Pth J D K w u g (.extreme s) (W (.extreme s)) := fun s => by rw [w2 s]; exact pth_bank (hB s) hs hu (g4 s)
  have hr := m2 W hD'
  have hne := fst_ne hJ
  refine ⟨J, W, gates_of hJ hs.1.2.2.1 hs.1.2.2.2.2.1 (fun p hp => ?_) (w2 .right) (hB .right), y1, hc, hr, fun p hp => ?_, ?_⟩
  · rcases hp with hp | ⟨s, rfl⟩
    exacts [(hD' p hp).1, hE s]
  · rcases hp with hp | hp
    · refine seam_of (hD' p hp).1 hs hne fun B hB hx => ?_
      obtain ⟨d, -, -, h3⟩ := hr.2 B hB hx
      exact (h3 p hp).1
    · obtain rfl : p = .extreme .left := hp
      refine seam_of (hE .left) hs hne fun B hB hx => ?_
      rw [w2 .left]
      have p1 := hB.2.2.1 Side.left
      have p2 : (geometricBanks K w u g .left).precedes B.enter J.fst.source := (hbk.prec hB.1.1 y1.1).2 hx
      set L := geometricBanks K w u g .left with hL
      have hc : L.firstTime {J.fst.source} ∈ I := N4_1.firstTime_mem _ _
      have htr : (L.through {J.fst.source}).trace = L.run '' Icc 0 (L.firstTime {J.fst.source}) := N15_1.trace_part L le_rfl hc.1 hc.2
      have q1 : B.leave ∈ (L.through {J.fst.source}).trace := by
        rw [htr]; exact ⟨_, ⟨(N4_1.firstTime_mem L _).1, p1.2.2.trans p2.2.2⟩, first_run p1.1⟩
      have q2 : B.enter ∈ (L.through {J.fst.source}).trace := by
        rw [htr]; exact ⟨_, ⟨(N4_1.firstTime_mem L _).1, p2.2.2⟩, first_run p2.1⟩
      refine ⟨q1, q2, ?_⟩
      have r1 := (N47_2Fin.prefix_first hc q1).2
      have r2 := (N47_2Fin.prefix_first hc q2).2
      have hlt : L.firstTime {B.leave} < L.firstTime {B.enter} := p1.2.2.lt_of_ne fun e => N47_2Fin.disk_ne hB (by
        rw [← first_run p1.1, ← first_run p1.2.1, e])
      by_contra h
      have h' := not_le.1 h
      have := mul_le_mul_of_nonneg_left h'.le hc.1
      change L.firstTime {B.leave} = _ * (L.through {J.fst.source}).firstTime {B.leave} at r1
      change L.firstTime {B.enter} = _ * (L.through {J.fst.source}).firstTime {B.enter} at r2
      linarith
  · change closure (⋃ p ∈ HitProgram.dictionary D, ((W p).through {seam J}).trace) =
      ((fullLift K w u g).after ((fullLift K w u g).through {seam J})).trace
    rw [← m3]
    congr 1
    exact iUnion₂_congr fun p hp => by rw [(hD' p hp).2]

end IGBlueprint.Lib.N69_4Fin
