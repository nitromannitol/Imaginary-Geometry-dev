import IGBlueprint.Lib.N69_4FinPth

/-!
# Node 69.4: the part after the seam, from the single copies

`TailStep` is split into steps on the copies (each stands alone and holds almost surely):
* `CopyStep`: every list of tests in the pool has a complete run in every copy, on the chord of the copy, and ends with the first pending angle.
* `CrossStep`: the junction of 69.3 between two consecutive copies, for each two lists where the second starts with the last angle of the first.
* `ChainStep`: the runs of one list in the copies, each with the tests pending from the one before, meet only in the junctions.
* `BankStep`: the two banks are the runs of the extreme angles, with their junctions.
* `SeedStep`: at a seam at the target the run in the first copy starts as the path from the target.
`tail_of` is the assembly.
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

section Copy

variable (J : SlitJourney) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (g : HField)

/-- The first test of `q` does not contain `x`. -/
def Clear (q : HitProgram) (x : Sph) : Prop := ∀ i l, q.tests = i::l → coverDisk u x ∉ pt '' D.tests i.2

/-- The list which is pending after the run of `q` in the copy `C`. -/
def nxt (C : SlitCopy) (q : HitProgram) : HitProgram := pending q D u (out C D K u q g)

/-- **The run of the list `q` in the copy `C`.** -/
structure CopyOk (C : SlitCopy) (q : HitProgram) : Prop where
  done : (run C D K u q g).state.done = true
  simple : (out C D K u q g).Simple
  start : (out C D K u q g).start = C.source
  finish : (out C D K u q g).finish = C.closing
  sub : (out C D K u q g).trace ⊆ (fullLift K w u g).run '' Icc (ft (fullLift K w u g) C.closing) (ft (fullLift K w u g) C.source)
  last : (run C D K u q g).state.last = (nxt D K u g C q).first - π

/-- The programs in the copies along one path. -/
def Chain (Q : Fin (J.letter.natAbs+1) → HitProgram) : Prop :=
  (∀ i, Q i ∈ N69_1Fin.Pool ∧ Clear D u (Q i) (src J i)) ∧ ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → Q j = nxt D K u g (J.copies i) (Q i)

end Copy

/-- **Every list has a complete run in every copy.** -/
def CopyStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g → ∀ i, ∀ q ∈ N69_1Fin.Pool, CopyOk D K w u g (J.copies i) q

/-- **The junction of two consecutive copies.** -/
def CrossStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g → ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val →
    ∀ q ∈ N69_1Fin.Pool, ∀ q' ∈ N69_1Fin.Pool, (run (J.copies i) D K u q g).state.last = q'.first - π → Clear D u q' (src J j) →
      Cross J D K w u g i j q q'

/-- **The runs along one path meet only in the junctions.** -/
def ChainStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g → ∀ Q, Chain J D K u g Q → ∀ i j, i < j →
    ∀ z ∈ (out (J.copies i) D K u (Q i) g).trace, z ∈ (out (J.copies j) D K u (Q j) g).trace → z = (J.copies i).closing

/-- **The banks after the seam.** -/
def BankStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g → ∀ s, BankOk J D K w u g s

/-- **A seam at the target.** -/
def SeedStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → D.forProfile w u →
  ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g → seam J = pt 0 → ∀ q ∈ HitProgram.dictionary D,
    ((out J.fst D K u q g).map (coverDisk u)).initialAgreement (origin q K w u g)

/-! ### The assembly -/

theorem pend_none {D : HitBook} {l : List (ℝ × HitName)} {B : Curve} (h : ∀ z ∈ B.trace, ∀ i l', l = i::l' → z ∉ pt '' D.tests i.2) :
    pendingTests D l B = l := by
  cases l with
  | nil => rfl
  | cons i l =>
    show (if B.run (B.firstTime (pt '' D.tests i.2)) ∈ pt '' D.tests i.2 then _ else i::l) = _
    rw [ite_eq_right]
    exact h _ (run_mem B (N4_1.firstTime_mem _ _)) i l rfl

namespace Fit

variable {P T : Curve} (h : Fit P T)
include h

/-- The first part of the glued curve. -/
theorem between_l : (glue P T).precedes P.start P.finish ∧ (glue P T).between P.start P.finish = P := by
  have h1 : (glue P T).firstTime {P.start} = 0 := by rw [← h.start]; exact N15_1.firstTime_run h.simple ⟨le_rfl, zero_le_one⟩
  have h2 := h.through_y
  rw [← h.e] at h2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h.trace]; exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · rw [h.trace]; exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · rw [h1]; exact (N4_1.firstTime_mem _ _).1
  · unfold Curve.between; rw [h1]; exact h2

theorem through_l : ((glue P T).through {P.start}).trace = {P.start} := by
  have h1 : (glue P T).firstTime {P.start} = 0 := by rw [← h.start]; exact N15_1.firstTime_run h.simple ⟨le_rfl, zero_le_one⟩
  unfold Curve.through
  rw [h1, N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
  exact congrArg _ h.start

end Fit

variable {J : SlitJourney} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField}

/-- What the path from the source of the copy `m` on has. -/
structure From (J : SlitJourney) (D : HitBook) (K : ℝ) (u : ℂ) (g : HField) (Q : Fin (J.letter.natAbs+1) → HitProgram) (m : Fin (J.letter.natAbs+1))
    (T : Curve) : Prop where
  simple : T.Simple
  start : T.start = src J m
  finish : T.finish = pole
  trace : ∀ z ∈ T.trace, ∃ i, m ≤ i ∧ z ∈ (out (J.copies i) D K u (Q i) g).trace
  pass : ∀ i, m ≤ i → T.precedes (src J i) (J.copies i).closing ∧ T.between (src J i) (J.copies i).closing = out (J.copies i) D K u (Q i) g
  pend : ∀ i, m ≤ i → pending (Q m) D u (T.through {src J i}) = Q i

theorem from_all (hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace) (hJ : J.ofAccess K w u g) {Q : Fin (J.letter.natAbs+1) → HitProgram}
    (hQ : Chain J D K u g Q) (hC : ∀ i, CopyOk D K w u g (J.copies i) (Q i))
    (hM : ∀ i j, i < j → ∀ z ∈ (out (J.copies i) D K u (Q i) g).trace, z ∈ (out (J.copies j) D K u (Q j) g).trace → z = (J.copies i).closing) :
    ∀ d : ℕ, ∀ m : Fin (J.letter.natAbs+1), m.val + d = J.letter.natAbs → ∃ T, From J D K u g Q m T := by
  have hsubX : ∀ i, (out (J.copies i) D K u (Q i) g).trace ⊆ (fullLift K w u g).trace := fun i =>
    (hC i).sub.trans (image_mono (Icc_subset_Icc (ft_mem _ _).1 (ft_mem _ _).2))
  obtain ⟨-, -, -, -, -, -, -, -, -, jc, js⟩ := hJ
  have hclr : ∀ m, ∀ B : Curve, B.trace = {src J m} → pending (Q m) D u B = Q m := fun m B hB => by
    have h1 : (B.map (coverDisk u)).trace = coverDisk u '' B.trace := N69_1Fin.tr_map (by rw [hB]; exact continuousOn_singleton _ _)
    have h2 : pendingTests D (Q m).tests (B.map (coverDisk u)) = (Q m).tests := pend_none fun z hz i l' e => by
      rw [h1, hB, image_singleton] at hz
      rw [mem_singleton_iff.1 hz]; exact (hQ.1 m).2 i l' e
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
        rw [hQ.2 m m' hmm] at h3
        rw [← h3]
        exact congrArg (fun l => (⟨l, (Q m).last⟩ : HitProgram)) h2

/-- The chain which starts with `q`. -/
def chn (J : SlitJourney) (D : HitBook) (K : ℝ) (u : ℂ) (g : HField) (q : HitProgram) : ℕ → HitProgram
  | 0 => q
  | n+1 => if h : n < J.letter.natAbs+1 then nxt D K u g (J.copies ⟨n, h⟩) (chn J D K u g q n) else q

theorem nxt_pool {C : SlitCopy} {q : HitProgram} (hq : q ∈ N69_1Fin.Pool) : nxt D K u g C q ∈ N69_1Fin.Pool :=
  N69_1Fin.pool_suffix (l := q.tests) (o := q.last) hq (pend_suffix _ _)

theorem nxt_clear {C : SlitCopy} {q : HitProgram} (hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace) (h : CopyOk D K w u g C q) :
    Clear D u (nxt D K u g C q) C.closing := fun i l e => by
  have h1 : ((out C D K u q g).map (coverDisk u)).finish = coverDisk u C.closing := by
    have g1 : ContinuousOn (coverDisk u ∘ (out C D K u q g).run) (Icc 0 1) := hX.comp (run_cont _).continuousOn fun t ht =>
      h.sub.trans (image_mono (Icc_subset_Icc (ft_mem _ _).1 (ft_mem _ _).2)) ⟨t, ht, rfl⟩
    exact (N11_3Fin.ends_ofFun g1).2.trans (congrArg (coverDisk u) h.finish)
  rw [← h1]; exact pend_head _ _ i l e

/-- **69.3 after the seam from the steps on the copies.** -/
theorem tail_of (h66 : N56_9Fin.Used66_3) (h1 : CopyStep) (h2 : CrossStep) (h3 : ChainStep) (h4 : BankStep) (h5 : SeedStep) : TailStep := by
  intro D K w u hK hw hu hD
  filter_upwards [(h66 K w u hK hw hu).1.2.2, h1 D K w u hK hw hu hD, h2 D K w u hK hw hu hD, h3 D K w u hK hw hu hD, h4 D K w u hK hw hu hD,
    h5 D K w u hK hw hu hD] with g g0 g1 g2 g3 g4 g5 J hJ
  refine ⟨g4 J hJ, fun q hq hclr => ?_⟩
  have hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace := g0.1.1.2.2.2.2.1
  have hC := g1 J hJ
  set Q : Fin (J.letter.natAbs+1) → HitProgram := fun i => chn J D K u g q i.val with eQ
  have hs : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → Q j = nxt D K u g (J.copies i) (Q i) := fun i j hij => by
    show chn J D K u g q j.val = _
    rw [← hij]
    show (if h : i.val < J.letter.natAbs+1 then nxt D K u g (J.copies ⟨i.val, h⟩) (chn J D K u g q i.val) else q) = _
    rw [dite_eq_left i.isLt]
  have hcl : ∀ i j : Fin (J.letter.natAbs+1), i.val+1 = j.val → (J.copies i).closing = src J j := fun i j hij => (hJ.2.2.2.2.2.2.2.2.2.2 i j hij).2
  have hP : ∀ n : ℕ, ∀ i : Fin (J.letter.natAbs+1), i.val = n → Q i ∈ N69_1Fin.Pool ∧ Clear D u (Q i) (src J i) := by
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
      exact ⟨nxt_pool h6.1, nxt_clear hX (hC _ _ h6.1)⟩
  have hQ : Chain J D K u g Q := ⟨fun i => hP _ i rfl, hs⟩
  have hCQ : ∀ i, CopyOk D K w u g (J.copies i) (Q i) := fun i => hC i _ (hQ.1 i).1
  obtain ⟨T, hT⟩ := from_all hX hJ hQ hCQ (g3 J hJ Q hQ) J.letter.natAbs ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_add _)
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
  refine ⟨T, hT.simple, hT.start, hT.finish, fun z hz => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun h0 hd => ?_⟩
  · obtain ⟨i, -, h6⟩ := hT.trace z hz
    exact image_mono (Icc_subset_Icc (ft_mem _ _).1 (hmono _ i rfl)) ((hCQ i).sub h6)
  · obtain ⟨h6, h7⟩ := hT.pass i (Nat.zero_le _)
    rw [hr i]
    exact ⟨h6, (hCQ i).done, (hCQ i).start, (hCQ i).finish, h7.symm⟩
  · rw [hr i, hr j]; exact hlst i j hij
  · rw [hr i, hr j]; exact g2 J hJ i j hij _ (hQ.1 i).1 _ (hQ.1 j).1 (hlst i j hij) (hQ.1 j).2
  · have h6 := g5 J hJ h0 q hd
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

end IGBlueprint.Lib.N69_4Fin
