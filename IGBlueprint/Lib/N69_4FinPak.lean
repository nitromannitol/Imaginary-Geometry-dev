import IGBlueprint.Lib.N69_4FinPth

/-!
# Node 69.4: one path with all clauses

`Pth J D K w u g p Y`: the path `Y` of the program `p` has the clauses of 69.3 and lies on the lift. `pth_seed`, `pth_glue`: from the part after the seam
(`TailOk`), for a seam at the target and for a seam inside; `pth_bank`: the two banks. `gates_of`, `seam_of`: the clauses of 69.4 for one path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont Bk ft ft_mem)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)

local notation "I" => unitInterval

variable {J : SlitJourney} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {p q : HitProgram} {Y T P : Curve}

/-- The program at the source of the copy `i` on the path `Y`. -/
abbrev att (J : SlitJourney) (D : HitBook) (u : ℂ) (p : HitProgram) (Y : Curve) (i : Fin (J.letter.natAbs+1)) : HitProgram :=
  pending p D u (Y.through {src J i})

structure Pth (J : SlitJourney) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (p : HitProgram) (Y : Curve) : Prop where
  simple : Y.Simple
  start : Y.start = pt 0
  finish : Y.finish = pole
  sub : Y.trace ⊆ (fullLift K w u g).trace
  orig : (Y.map (coverDisk u)).initialAgreement (origin p K w u g)
  pass : ∀ i, Pass J D K u g Y i (att J D u p Y i)
  last : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → (run (J.copies i) D K u (att J D u p Y i) g).state.last = (att J D u p Y j).first - π
  cross : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → ¬ (p = .extreme .right ∧ (J.copies i).closing = J.stem.finish) →
    Cross J D K w u g i j (att J D u p Y i) (att J D u p Y j)

/-- A seam at the target. -/
theorem pth_seed (h0 : seam J = pt 0) (hp : p ∈ HitProgram.dictionary D) (h : TailOk J D K w u g p T) : Pth J D K w u g p T where
  simple := h.simple
  start := h.start.trans h0
  finish := h.finish
  sub := h.sub.trans (image_mono (Icc_subset_Icc_right (ft_mem _ _).2))
  orig := h.germ h0 hp
  pass := h.pass
  last := h.last
  cross := fun i j hij _ => h.cross i j hij

/-- A seam inside. -/
theorem pth_glue (h : TailOk J D K w u g (pending p D u P) T) (hF : Fit P T) (hc : ContinuousOn (coverDisk u) (fullLift K w u g).trace)
    (h0 : P.start = pt 0) (hP : P.trace ⊆ (fullLift K w u g).trace) (ho : (P.map (coverDisk u)).initialAgreement (origin p K w u g)) :
    Pth J D K w u g p (glue P T) := by
  have hT : T.trace ⊆ (fullLift K w u g).trace := h.sub.trans (image_mono (Icc_subset_Icc_right (ft_mem _ _).2))
  have hsub : (glue P T).trace ⊆ (fullLift K w u g).trace := by rw [hF.trace]; exact union_subset hP hT
  have e : ∀ i, att J D u p (glue P T) i = rem J D u T (pending p D u P) i := fun i =>
    congrArg (fun l => (⟨l, p.last⟩ : HitProgram)) (hF.glue_pend (hc.mono hP) (hc.mono hT) (h.pass i).1.1 p.tests)
  refine ⟨hF.simple, hF.start.trans h0, hF.finish.trans h.finish, hsub, ?_, fun i => ?_, fun i j hij => ?_, fun i j hij _ => ?_⟩
  · have h1 := map_prefix (Φ := coverDisk u) (hc.mono hsub) (N4_1.firstTime_mem (glue P T) {T.start})
    rw [show (glue P T).part 0 ((glue P T).firstTime {T.start}) = P from hF.through_y] at h1
    exact agree_up ho h1
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.pass i
    have h6 := hF.between_r h1
    rw [e i]
    exact ⟨h6.1, h2, h3, h4, h5.trans h6.2.symm⟩
  · rw [e i, e j]; exact h.last i j hij
  · rw [e i, e j]; exact h.cross i j hij

theorem first_extreme (s : Side) : (HitProgram.extreme s).first - π = s.θ := by
  show s.θ + π - π = s.θ
  ring

/-- The banks. -/
theorem pth_bank {s : Side} (h : BankOk J D K w u g s) (hs : properShape K w u g (geometricBanks K w u g)) (hu : u ∈ H)
    (hst : ((geometricBanks K w u g s).map (coverOut u)).through (frontier half) = (outwardArrival K w u (s.θ + π) g).stem) :
    Pth J D K w u g (.extreme s) (geometricBanks K w u g s) := by
  obtain ⟨s1, s2, -, -, s5, s6, -⟩ := hs
  have hb := N69_1Fin.ord_bk s5.1
  have h0 : (geometricBanks K w u g s).start = pt 0 := (s5.1.1 s).2.1.trans s2
  refine ⟨hb.simple s, h0, (s5.1.1 s).2.2.trans s1.2.1, fun z hz => hb.sub hz, ?_, h.pass, fun i j hij => ?_, fun i j hij hn => ?_⟩
  · have h1 := bank_origin hu h0 (fun z hz => s1.2.2.1 (hb.sub hz)) (hb.simple s) (s6.mono (N47_2Fin.walk_closed s)) hst
    have h2 : origin (.extreme s) K w u g = ((outwardArrival K w u (s.θ + π) g).stem).map (roundOut u) := rfl
    rw [h2]; exact h1
  · exact (h.last i j hij).trans (first_extreme s).symm
  · exact h.cross i j hij fun h1 => hn ⟨by rw [h1.1], h1.2⟩

theorem Pth.lift (h : Pth J D K w u g p Y) (hX : (fullLift K w u g).trace ⊆ closure half) (hc : ContinuousOn (coverDisk u) (fullLift K w u g).trace) :
    programLift u (Y.map (coverDisk u)) Y := by
  refine ⟨h.start, h.finish, ?_, h.sub.trans hX, hc.mono h.sub, rfl⟩
  rintro ⟨t, ht, e⟩
  exact ht.1.ne' (h.simple ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h.start.symm))

/-- **The clauses of 69.3 for a family of paths.** -/
theorem gates_of {W : HitProgram → Curve} (hJ : J.ofAccess K w u g) (hX : (fullLift K w u g).trace ⊆ closure half)
    (hc : ContinuousOn (coverDisk u) (fullLift K w u g).trace) (h : ∀ p ∈ lowList D, Pth J D K w u g p (W p))
    (hr : W (.extreme .right) = geometricBanks K w u g .right) (hb : BankOk J D K w u g .right) : gates J D K w u g W := by
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11⟩ := id hJ
  refine ⟨hJ, ?_, fun p hp => ⟨(h p hp).simple, (h p hp).lift hX hc, ((h p hp).pass _).1.1, (h p hp).orig⟩, fun p hp i => ?_, fun p hp i j hij => ?_⟩
  · rw [hr]; exact j9.1
  · obtain ⟨h1, h2, h3, h4, h5⟩ := (h p hp).pass i
    exact ⟨h1, h2, h3, h4, h5⟩
  · have a1 := (h p hp).pass i
    have a2 := (h p hp).pass j
    refine ⟨(h p hp).last i j hij, ?_, ?_⟩
    · exact a1.2.2.2.1.trans ((j11 i j hij).2.trans a2.2.2.1.symm)
    · show (if p = HitProgram.extreme .right ∧ (piece J D K u g W p i).finish = J.stem.finish then _ else _)
      by_cases h3 : p = HitProgram.extreme .right ∧ (piece J D K u g W p i).finish = J.stem.finish
      · rw [ite_eq_left h3]
        obtain ⟨rfl, h4⟩ := h3
        have h5 : (J.copies i).closing = J.stem.finish := a1.2.2.2.1.symm.trans h4
        refine ⟨j5, j6.symm, by rw [hr]; exact j9, ?_⟩
        rw [hr]
        exact hb.first i j hij rfl h5
      · rw [ite_eq_right h3]
        exact (h p hp).cross i j hij fun h4 => h3 ⟨h4.1, a1.2.2.2.1.trans h4.2⟩

/-- **The clauses of the seam for one path.** -/
theorem seam_of (h : Pth J D K w u g p Y) (hs : properShape K w u g (geometricBanks K w u g)) (hne : J.fst.source ≠ J.fst.closing)
    (hd : ∀ B ∈ (geometricBanks K w u g).disks, (fullLift K w u g).firstTime {J.fst.source} ≤ B.first (fullLift K w u g) →
      (Y.through {J.fst.source}).precedes B.leave B.enter) :
    J.fst.source ∈ Y.trace ∧
    (Y.after (Y.through {J.fst.source})).initialAgreement (out J.fst D K u (pending p D u (Y.through {J.fst.source})) g) ∧
    (J.fst.source = pt 0 → ((out J.fst D K u (pending p D u (Y.through {J.fst.source})) g).map (coverDisk u)).initialAgreement (origin p K w u g)) ∧
    ∀ B ∈ (geometricBanks K w u g).disks, (fullLift K w u g).firstTime {J.fst.source} ≤ B.first (fullLift K w u g) →
      (Y.through {J.fst.source}).precedes B.leave B.enter ∧ ((Y.through {J.fst.source}).between B.leave B.enter).trace ⊆ closure B.U := by
  obtain ⟨a1, -, -, -, a5⟩ := h.pass ⟨0, Nat.zero_lt_succ _⟩
  have hcX : ContinuousOn (coverDisk u) (fullLift K w u g).trace := hs.1.2.2.2.2.1
  refine ⟨a1.1, ?_, fun h0 => ?_, fun B hB hBx => ⟨hd B hB hBx, ?_⟩⟩
  · rw [show out J.fst D K u (pending p D u (Y.through {J.fst.source})) g = _ from a5]
    exact agree_between h.simple a1 hne
  · rw [show out J.fst D K u (pending p D u (Y.through {J.fst.source})) g = _ from a5]
    have hb : Y.firstTime {J.fst.closing} ∈ I := N4_1.firstTime_mem _ _
    have e0 : Y.firstTime {J.fst.source} = 0 := by
      rw [h0, ← h.start]; exact N15_1.firstTime_run h.simple ⟨le_rfl, zero_le_one⟩
    have e1 : Y.between J.fst.source J.fst.closing = Y.part 0 (Y.firstTime {J.fst.closing}) := by unfold Curve.between; rw [e0]
    show ((Y.between J.fst.source J.fst.closing).map (coverDisk u)).initialAgreement _
    rw [e1]
    refine agree_down h.orig (map_prefix (hcX.mono h.sub) hb) ?_
    have hpos : 0 < Y.firstTime {J.fst.closing} := hb.1.lt_of_ne fun e => hne (by
      have a2 : Y.precedes J.fst.source J.fst.closing := a1
      rw [← first_run a2.1, ← first_run a2.2.1, ← e, e0])
    have hsub : (Y.part 0 (Y.firstTime {J.fst.closing})).trace = Y.run '' Icc 0 (Y.firstTime {J.fst.closing}) := N15_1.trace_part Y le_rfl hb.1 hb.2
    have hcp : ContinuousOn (coverDisk u) (Y.part 0 (Y.firstTime {J.fst.closing})).trace := hcX.mono fun z hz => by
      rw [hsub] at hz; obtain ⟨t, ht, rfl⟩ := hz; exact h.sub ⟨t, ⟨ht.1, ht.2.trans hb.2⟩, rfl⟩
    show ((Y.part 0 (Y.firstTime {J.fst.closing})).map (coverDisk u)).trace.Nontrivial
    rw [N69_1Fin.tr_map hcp, hsub]
    have hY0 : Y.run 0 = pt 0 := h.start
    refine ⟨_, ⟨_, ⟨0, ⟨le_rfl, hpos.le⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨_, ⟨hpos.le, le_rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [hY0, N57_2Fin.cov_zero]
    exact (N57_2Fin.cov_ne u fun e => hpos.ne (h.simple ⟨le_rfl, zero_le_one⟩ hb (hY0.trans e.symm))).symm
  · have hc : Y.firstTime {J.fst.source} ∈ I := N4_1.firstTime_mem _ _
    have h1 := hd B hB hBx
    have htr : (Y.through {J.fst.source}).trace = Y.run '' Icc 0 (Y.firstTime {J.fst.source}) := N15_1.trace_part Y le_rfl hc.1 hc.2
    have hpos : 0 < Y.firstTime {J.fst.source} := hc.1.lt_of_ne fun e => by
      rw [← e, Icc_self, image_singleton] at htr
      exact N47_2Fin.disk_ne hB ((htr ▸ h1.1 : _ ∈ ({Y.run 0} : Set Sph)).trans (htr ▸ h1.2.1 : _ ∈ ({Y.run 0} : Set Sph)).symm)
    refine gap_path hs.2.2.2.2.1.1 hB ?_ (fun z hz => ?_) h1
    · exact N4_5B.simple_part h.simple le_rfl hpos hc.2
    · rw [htr] at hz; obtain ⟨t, ht, rfl⟩ := hz; exact h.sub ⟨t, ⟨ht.1, ht.2.trans hc.2⟩, rfl⟩

end IGBlueprint.Lib.N69_4Fin
