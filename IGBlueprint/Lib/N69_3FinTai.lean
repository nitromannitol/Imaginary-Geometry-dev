import IGBlueprint.Lib.N69_3FinBri

/-!
# Node 69.3: the part after the seam, for one journey

`from_links`: the paths of the copies of one program, one after the other (the same proof as `N69_4Fin.from_all`, which is stated for the rational alphabet only).
`tail_one`: the path of one program of the alphabet `A` from the seam to the opening.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont ft ft_mem)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)
open IGBlueprint.Lib.N69_4Fin (src out run Clear CopyOk From Fit glue pend_none pend_suffix pend_head rem Cross agree_up map_prefix)

variable {J : SlitJourney} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField}

/-- The programs in the copies along one path. -/
structure Links (J : SlitJourney) (D : HitBook) (K : ℝ) (u : ℂ) (g : HField) (Q : Fin (J.letter.natAbs+1) → HitProgram) : Prop where
  clear : ∀ i, Clear D u (Q i) (src J i)
  next : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → Q j = N69_4Fin.nxt D K u g (J.copies i) (Q i)

theorem from_links (hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace) (hJ : J.ofAccess K w u g) {Q : Fin (J.letter.natAbs+1) → HitProgram}
    (hQ : Links J D K u g Q) (hC : ∀ i, CopyOk D K w u g (J.copies i) (Q i))
    (hM : ∀ i j, i < j → ∀ z ∈ (out (J.copies i) D K u (Q i) g).trace, z ∈ (out (J.copies j) D K u (Q j) g).trace → z = (J.copies i).closing) :
    ∀ d : ℕ, ∀ m : Fin (J.letter.natAbs+1), m.val + d = J.letter.natAbs → ∃ T, From J D K u g Q m T := by
  have hsubX : ∀ i, (out (J.copies i) D K u (Q i) g).trace ⊆ (fullLift K w u g).trace := fun i =>
    (hC i).sub.trans (image_mono (Icc_subset_Icc (ft_mem _ _).1 (ft_mem _ _).2))
  obtain ⟨-, -, -, -, -, -, -, -, -, jc, js⟩ := hJ
  have hclr : ∀ m, ∀ B : Curve, B.trace = {src J m} → pending (Q m) D u B = Q m := fun m B hB => by
    have h1 : (B.map (coverDisk u)).trace = coverDisk u '' B.trace := N69_1Fin.tr_map (by rw [hB]; exact continuousOn_singleton _ _)
    have h2 : pendingTests D (Q m).tests (B.map (coverDisk u)) = (Q m).tests := pend_none fun z hz i l' e => by
      rw [h1, hB, image_singleton] at hz
      rw [mem_singleton_iff.1 hz]; exact hQ.clear m i l' e
    unfold pending; rw [h2]
  intro d
  induction d with
  | zero =>
    intro m hm
    have hmax : ∀ i, m ≤ i → i = m := fun i hi => Fin.ext (le_antisymm (by have := i.isLt; omega) hi)
    have h := hC m
    have e0 : (out (J.copies m) D K u (Q m) g).firstTime {src J m} = 0 := by
      rw [← show _ = src J m from h.start]; exact N15_1.firstTime_run h.simple ⟨le_rfl, zero_le_one⟩
    have e1 : (out (J.copies m) D K u (Q m) g).firstTime {(J.copies m).closing} = 1 := by
      rw [← h.finish]; exact N15_1.firstTime_run h.simple ⟨zero_le_one, le_rfl⟩
    refine ⟨out (J.copies m) D K u (Q m) g, h.simple, h.start, h.finish.trans ((jc m).2.2.2.2.2.2.2.1 (by omega)), fun z hz => ⟨m, le_rfl, hz⟩,
      fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl := hmax i hi
      refine ⟨⟨(show _ = src J i from h.start) ▸ run_mem _ ⟨le_rfl, zero_le_one⟩, h.finish ▸ run_mem _ ⟨zero_le_one, le_rfl⟩, by rw [e0, e1]; exact zero_le_one⟩, ?_⟩
      unfold Curve.between; rw [e0, e1]; exact N1_1.part_zero_one _
    · obtain rfl := hmax i hi
      refine hclr _ _ ?_
      unfold Curve.through
      rw [e0, N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
      exact congrArg _ h.start
  | succ d ih =>
    intro m hm
    have hlt : m.val + 1 < J.letter.natAbs + 1 := by omega
    set m' : Fin (J.letter.natAbs+1) := ⟨m.val+1, hlt⟩ with em
    obtain ⟨T, hT⟩ := ih m' (by show m.val + 1 + d = _; omega)
    have h := hC m
    have hmm : m.val + 1 = m'.val := rfl
    have hsrc : (J.copies m).closing = src J m' := (js m m' hmm).2
    set P := out (J.copies m) D K u (Q m) g with eP
    have hF : Fit P T := by
      refine ⟨h.simple, hT.simple, h.finish.trans (hsrc.trans hT.start.symm), fun z h1 h2 => ?_⟩
      obtain ⟨i, hi, hz⟩ := hT.trace z h2
      exact (hM m i (lt_of_lt_of_le (Nat.lt_succ_self _) hi) z h1 hz).trans (hsrc.trans hT.start.symm)
    have hTX : T.trace ⊆ (fullLift K w u g).trace := fun z hz => by obtain ⟨i, -, h1⟩ := hT.trace z hz; exact hsubX i h1
    have hcase : ∀ i, m ≤ i → i = m ∨ m' ≤ i := fun i hi => by
      rcases (show m.val ≤ i.val from hi).eq_or_lt with h1 | h1
      exacts [Or.inl (Fin.ext h1.symm), Or.inr h1]
    refine ⟨glue P T, hF.simple, hF.start.trans h.start, hF.finish.trans hT.finish, fun z hz => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hF.trace] at hz
      rcases hz with hz | hz
      · exact ⟨m, le_rfl, hz⟩
      · obtain ⟨i, hi, h1⟩ := hT.trace z hz
        exact ⟨i, (Nat.le_succ _).trans hi, h1⟩
    · rcases hcase i hi with rfl | h1
      · have h2 := hF.between_l
        rwa [h.start, h.finish] at h2
      · obtain ⟨h2, h3⟩ := hT.pass i h1
        exact ⟨(hF.between_r h2).1, (hF.between_r h2).2.trans h3⟩
    · rcases hcase i hi with rfl | h1
      · refine hclr _ _ ?_
        have h2 := hF.through_l
        rwa [h.start] at h2
      · have h2 := hF.glue_pend (Φ := coverDisk u) (D := D) (hX.mono (hsubX m)) (hX.mono hTX) (hT.pass i h1).1.1 (Q m).tests
        have h3 := hT.pend i h1
        rw [hQ.next m m' hmm] at h3
        rw [← h3]
        exact congrArg (fun l => (⟨l, (Q m).last⟩ : HitProgram)) h2

/-! ### One program -/

variable {A : Set ℝ} {q : HitProgram}

theorem poolA_suffix {l' l : List (ℝ × HitName)} {o : Option ℝ} (h : (⟨l,o⟩ : HitProgram) ∈ PoolA A) (hs : l' <:+ l) : (⟨l',o⟩ : HitProgram) ∈ PoolA A := by
  obtain ⟨⟨-, h2⟩, h3⟩ := h
  refine ⟨⟨?_, fun θ hθ => h2 θ ?_⟩, h3⟩
  · obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 h3
    have : o = some θ := hθ
    subst this
    simp [HitProgram.letters]
  · unfold HitProgram.letters at hθ ⊢
    rcases List.mem_append.1 hθ with h | h
    · exact List.mem_append_left _ ((hs.map _).subset h)
    · exact List.mem_append_right _ h

theorem nxt_poolA {C : SlitCopy} (hq : q ∈ PoolA A) : N69_4Fin.nxt D K u g C q ∈ PoolA A := poolA_suffix (l := q.tests) (o := q.last) hq (pend_suffix _ _)

theorem first_mem (hq : q ∈ PoolA A) : q.first ∈ A := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hq
  refine h2 _ ?_
  unfold HitProgram.first
  cases h : q.letters with
  | nil => exact absurd h h1
  | cons x t => exact List.mem_cons_self

/-- A strict first angle is not the one of the lower extreme. -/
theorem first_ne (hA : Alphabet A) (hq : q ∈ PoolA A) : q.first ≠ Side.right.θ + π := fun e => by
  have h1 := (hA.strict (first_mem hq)).1
  rw [e] at h1
  simp only [Side.θ, Side.sign] at h1
  linarith

/-- **The path of one program after the seam**, from the clauses of its copies. -/
theorem tail_one (hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace) (hJ : J.ofAccess K w u g)
    (hC : ∀ i, ∀ q ∈ PoolA A, CopyOk D K w u g (J.copies i) q)
    (hM : ∀ i j, i < j → ∀ q ∈ PoolA A, ∀ q' ∈ PoolA A, ∀ z ∈ (out (J.copies i) D K u q g).trace, z ∈ (out (J.copies j) D K u q' g).trace → z = (J.copies i).closing)
    (hR : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → ∀ q ∈ PoolA A, ∀ q' ∈ PoolA A, (run (J.copies i) D K u q g).state.last = q'.first - π → Cross J D K w u g i j q q')
    (hZ : seam J = pt 0 → ∀ q ∈ PoolA A, q.avoids D (pt 0) → ((out J.fst D K u q g).map (coverDisk u)).initialAgreement (origin q K w u g))
    (hq : q ∈ PoolA A) (hclr : Clear D u q (seam J)) : ∃ T, TailOk J D K w u g q T ∧
      (seam J = pt 0 → q.avoids D (pt 0) → (T.map (coverDisk u)).initialAgreement (origin q K w u g)) := by
  set Q : Fin (J.letter.natAbs+1) → HitProgram := fun i => N69_4Fin.chn J D K u g q i.val with eQ
  have hs : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → Q j = N69_4Fin.nxt D K u g (J.copies i) (Q i) := fun i j hij => by
    show N69_4Fin.chn J D K u g q j.val = _
    rw [← hij]
    show (if h : i.val < J.letter.natAbs+1 then N69_4Fin.nxt D K u g (J.copies ⟨i.val, h⟩) (N69_4Fin.chn J D K u g q i.val) else q) = _
    rw [dite_eq_left i.isLt]
  have hcl : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → (J.copies i).closing = src J j := fun i j hij => (hJ.2.2.2.2.2.2.2.2.2.2 i j hij).2
  have hP : ∀ n : ℕ, ∀ i : Fin (J.letter.natAbs+1), i.val = n → Q i ∈ PoolA A ∧ Clear D u (Q i) (src J i) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
      exact ⟨hq, hclr⟩
    | succ n ih =>
      intro j hj
      have hn : n < J.letter.natAbs+1 := by have := j.isLt; omega
      have h6 := ih ⟨n, hn⟩ rfl
      have hij : (⟨n, hn⟩ : Fin (J.letter.natAbs+1)).val + 1 = j.val := hj.symm
      rw [hs _ _ hij, ← hcl _ _ hij]
      exact ⟨nxt_poolA h6.1, N69_4Fin.nxt_clear hX (hC _ _ h6.1)⟩
  have hPl : ∀ i, Q i ∈ PoolA A := fun i => (hP _ i rfl).1
  have hQ : Links J D K u g Q := ⟨fun i => (hP _ i rfl).2, hs⟩
  have hCQ : ∀ i, CopyOk D K w u g (J.copies i) (Q i) := fun i => hC i _ (hPl i)
  obtain ⟨T, hT⟩ := from_links hX hJ hQ hCQ (fun i j hij => hM i j hij _ (hPl i) _ (hPl j)) J.letter.natAbs ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_add _)
  have hr : ∀ i, rem J D u T q i = Q i := fun i => hT.pend i (Nat.zero_le _)
  have hlst : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → (run (J.copies i) D K u (Q i) g).state.last = (Q j).first - π := fun i j hij => by
    rw [hs i j hij]; exact (hCQ i).last
  -- the times of the sources go down
  have hmono : ∀ n : ℕ, ∀ i : Fin (J.letter.natAbs+1), i.val = n → ft (fullLift K w u g) (src J i) ≤ ft (fullLift K w u g) (seam J) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
      exact le_rfl
    | succ n ih =>
      intro j hj
      have hn : n < J.letter.natAbs+1 := by have := j.isLt; omega
      have hij : (⟨n, hn⟩ : Fin (J.letter.natAbs+1)).val + 1 = j.val := hj.symm
      rw [← hcl _ _ hij]
      exact (hJ.2.2.2.2.2.2.2.2.2.1 ⟨n, hn⟩).2.2.2.2.2.1.2.2.trans (ih ⟨n, hn⟩ rfl)
  have hger : seam J = pt 0 → q.avoids D (pt 0) → (T.map (coverDisk u)).initialAgreement (origin q K w u g) := fun h0 hd => by
    have h6 := hZ h0 q hq hd
    obtain ⟨h7, h8⟩ := hT.pass ⟨0, Nat.zero_lt_succ _⟩ le_rfl
    have hsub : T.trace ⊆ (fullLift K w u g).trace := fun z hz => by
      obtain ⟨i, -, h9⟩ := hT.trace z hz
      exact image_mono (Icc_subset_Icc (ft_mem _ _).1 (ft_mem _ _).2) ((hCQ i).sub h9)
    have e0 : T.firstTime {seam J} = 0 := by
      rw [← show T.start = seam J from hT.start]; exact N15_1.firstTime_run hT.simple ⟨le_rfl, zero_le_one⟩
    have e1 : out J.fst D K u q g = T.part 0 (T.firstTime {J.fst.closing}) := by
      have h9 : T.between (seam J) J.fst.closing = out J.fst D K u q g := h8
      rw [← h9]; unfold Curve.between; rw [e0]
    rw [e1] at h6
    exact agree_up h6 (map_prefix (hX.mono hsub) (N4_1.firstTime_mem _ _))
  refine ⟨T, ⟨hT.simple, hT.start, hT.finish, fun z hz => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun h0 hd => hger h0 hd.2.2⟩, hger⟩
  · obtain ⟨i, -, h6⟩ := hT.trace z hz
    exact image_mono (Icc_subset_Icc (ft_mem _ _).1 (hmono _ i rfl)) ((hCQ i).sub h6)
  · obtain ⟨h6, h7⟩ := hT.pass i (Nat.zero_le _)
    rw [hr i]
    exact ⟨h6, (hCQ i).done, (hCQ i).start, (hCQ i).finish, h7.symm⟩
  · rw [hr i, hr j]; exact hlst i j hij
  · rw [hr i, hr j]; exact hR i j hij _ (hPl i) _ (hPl j) (hlst i j hij)

end IGBlueprint.Lib.N69_3Fin
