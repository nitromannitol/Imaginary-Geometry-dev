import IGBlueprint.Lib.N7_2FinRev
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 7.2: the word with one jump on each shore

`oneV σ` keeps the first and the last value of `σ` and jumps at the first mark. Its word has the law
of the reduced word `S.red.word (redV σ)`, which has at most one separated mark on each shore, so
that the reversal theorem for such words applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ} {S : Shp}

/-! ### The exchanged word -/

theorem map_reverse_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → β) :
    (List.ofFn f).reverse.map g = List.ofFn fun i => g (f i.rev) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 2
  ext
  simp only [Fin.val_rev]
  omega

theorem checkSide_word (σ : Vals S) (t : Side) :
    (S.word σ).checkSide t.opp = S.turn.side (turnV σ) t := by
  unfold Word.checkSide
  rw [S.total_eq, S.atSide]
  have h1 : (S.side σ t.opp).filter (fun m => m.1 ≠ 0) =
      List.ofFn fun i => (S.x t.opp i, jmp (σ t.opp) i) := by
    unfold Shp.side
    rw [List.filter_cons_of_neg (by simp)]
    refine List.filter_eq_self.2 fun m hm => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm
    simpa using ray_ne (S.mem t.opp i)
  rw [h1, map_reverse_ofFn]
  unfold Shp.side
  have h2 : turnV σ t 0 = σ t.opp (Fin.last _) := by
    show σ t.opp (Fin.rev 0) = _
    rw [Fin.rev_zero]
  rw [h2]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [show jmp (turnV σ t) i = -jmp (σ t.opp) i.rev from jmp_rev (σ t.opp) i]
  rfl

/-- **The end exchange of a word.** -/
theorem check_word (σ : Vals S) : (S.word σ).check = S.turn.word (turnV σ) := by
  unfold Word.check
  rw [show (S.word σ).checkSide .right = _ from checkSide_word σ .left,
    show (S.word σ).checkSide .left = _ from checkSide_word σ .right]
  rfl

/-- **The powers of the reversal.** -/
theorem tilt_word (σ : Vals S) {c : Curve} (hs : c.Simple) (hc : halfChord c) (s : Side)
    (hN : Nrm c s ∨ IsEmpty (Fin (S.n s))) :
    sideTilt k (S.side σ s) (changeEnds c) = Real.exp (-resE k c (S.x s) (σ s)) := by
  classical
  set φ : ℝ × ℝ → ℝ := fun m => if m.1 = 0 then 1 else
    sideD (changeEnds c) (-(m.1)⁻¹) ^ reversalExponent k (-m.2) with hφ
  have h1 : sideTilt k (S.side σ s) (changeEnds c) =
      ∏ i : Fin (S.side σ s).length, φ ((S.side σ s).get i) := by
    unfold sideTilt
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hφ]
  have h2 : ∏ i : Fin (S.side σ s).length, φ ((S.side σ s).get i) =
      ∏ i, φ (S.x s i, jmp (σ s) i) := by
    have := Fin.prod_univ_fun_getElem (S.side σ s) φ
    simp only [List.get_eq_getElem]
    rw [this]
    simp [Shp.side, List.map_ofFn, List.prod_ofFn, Function.comp_def, hφ]
  rw [h1, h2]
  unfold resE
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases hN with hN | hN
  · simp only [hφ, ite_eq_right (ray_ne (S.mem s i))]
    rw [hN.turn_d hs hc (S.mem s i), Real.rpow_def_of_pos (hN.sideD_pos (S.mem s i))]
    congr 1
    unfold reversalExponent; ring
  · exact hN.elim i

/-! ### One jump -/

/-- One for a positive number of marks. -/
def cnt : ℕ → ℕ
  | 0 => 0
  | _ + 1 => 1

/-- The first mark. -/
def fstX : ∀ {n : ℕ}, (Fin n → ℝ) → Fin (cnt n) → ℝ
  | 0, x => x
  | _ + 1, x => fun _ => x 0

/-- The first value, then the last value. -/
def oneS {n : ℕ} (σ : Fin (n + 1) → ℝ) {m : ℕ} (j : Fin (m + 1)) : ℝ :=
  if j = 0 then σ 0 else σ (Fin.last n)

theorem oneS_zero {n m : ℕ} (σ : Fin (n + 1) → ℝ) : oneS σ (0 : Fin (m + 1)) = σ 0 := by simp [oneS]

theorem oneS_last {n : ℕ} (σ : Fin (n + 1) → ℝ) : oneS σ (Fin.last n) = σ (Fin.last n) := by
  cases n
  · rfl
  · simp [oneS]

theorem oneS_last' {n : ℕ} (σ : Fin (n + 1) → ℝ) : oneS σ (Fin.last (cnt n)) = σ (Fin.last n) := by
  cases n
  · rfl
  · show oneS σ (Fin.last 1) = _
    simp [oneS]

/-- Sums over the marks of the reduced word. -/
theorem sum_one {n : ℕ} (x : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ y, φ y 0 = 0) :
    ∑ i : Fin (cnt n), φ (fstX x i) (jmp (oneS σ) i) = ∑ i : Fin n, φ (x i) (jmp (oneS σ) i) := by
  cases n with
  | zero => rfl
  | succ m =>
    have h0 : ∑ i : Fin m, φ (x i.succ) (jmp (oneS σ) i.succ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : jmp (oneS σ) i.succ = 0 := by
        simp only [jmp, oneS]
        rw [ite_eq_right (Fin.succ_ne_zero _),
          ite_eq_right (by rw [← Fin.succ_castSucc]; exact Fin.succ_ne_zero _), sub_self]
      rw [this, hφ]
    rw [Fin.sum_univ_succ, h0, add_zero]
    show ∑ i : Fin 1, φ (x 0) (jmp (oneS σ) i) = _
    rw [Fin.sum_univ_one]
    simp [jmp, oneS]

theorem fstX_mem {n : ℕ} (x : Fin n → ℝ) (i : Fin (cnt n)) : ∃ j, fstX x i = x j := by
  cases n with
  | zero => exact ⟨i, rfl⟩
  | succ m => exact ⟨0, rfl⟩

theorem cnt_sub (n : ℕ) : Subsingleton (Fin (cnt n)) := by
  cases n
  · exact (inferInstance : Subsingleton (Fin 0))
  · exact (inferInstance : Subsingleton (Fin 1))

/-- The shape with the first mark of each shore. -/
def Shp.red (S : Shp) : Shp where
  n s := cnt (S.n s)
  x s := fstX (S.x s)
  mem s i := by
    obtain ⟨j, hj⟩ := fstX_mem (S.x s) i
    rw [hj]; exact S.mem s j
  mono s := fun i j h => absurd ((cnt_sub (S.n s)).elim i j) h.ne

/-- One jump at the first mark. -/
def oneV (σ : Vals S) : Vals S := fun s => oneS (σ s)
/-- The values of the reduced word. -/
def redV (σ : Vals S) : Vals S.red := fun s => oneS (σ s)

theorem one_cases (σ : Vals S) (s : Side) (j) :
    oneV σ s j = σ s 0 ∨ oneV σ s j = σ s (Fin.last _) := by
  unfold oneV oneS; split_ifs; exacts [.inl rfl, .inr rfl]

theorem red_cases (σ : Vals S) (s : Side) (j) :
    redV σ s j = σ s 0 ∨ redV σ s j = σ s (Fin.last _) := by
  unfold redV oneS; split_ifs; exacts [.inl rfl, .inr rfl]

theorem cum_red (σ : Vals S) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (S.word (oneV σ)).cum s r = (S.red.word (redV σ)).cum s r := by
  rw [S.cum_eq _ s hr, S.red.cum_eq _ s hr]
  have h := sum_one (S.x s) (σ s) (fun y b => if |y| ≤ r then b else 0) fun y => by simp
  have h1 : oneV σ s 0 = redV σ s 0 := by
    show oneS (σ s) 0 = oneS (σ s) 0
    rw [oneS_zero, oneS_zero]
  rw [h1]
  exact congrArg _ h.symm

theorem cum_turn (σ : Vals S) (t : Side) {r : ℝ} (hr : 0 ≤ r) :
    (S.turn.word (turnV σ)).cum t r = σ t.opp (Fin.last _) +
      ∑ i, if |S.x t.opp i|⁻¹ ≤ r then -jmp (σ t.opp) i else 0 := by
  rw [S.turn.cum_eq _ t hr]
  have h2 : turnV σ t 0 = σ t.opp (Fin.last _) := by
    show σ t.opp (Fin.rev 0) = _
    rw [Fin.rev_zero]
  rw [h2]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm fun i => if |S.x t.opp i|⁻¹ ≤ r then -jmp (σ t.opp) i else 0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show jmp (turnV σ t) i = -jmp (σ t.opp) i.rev from jmp_rev (σ t.opp) i]
  show (if |-(S.x t.opp i.rev)⁻¹| ≤ r then _ else _) = _
  rw [abs_neg, abs_inv]
  rfl

theorem cum_red_turn (σ : Vals S) (t : Side) {r : ℝ} (hr : 0 ≤ r) :
    (S.turn.word (turnV (oneV σ))).cum t r = (S.red.turn.word (turnV (redV σ))).cum t r := by
  rw [cum_turn _ t hr, cum_turn _ t hr]
  have h := sum_one (S.x t.opp) (σ t.opp) (fun y b => if |y|⁻¹ ≤ r then -b else 0) fun y => by simp
  have h1 : oneV σ t.opp (Fin.last _) = redV σ t.opp (Fin.last _) := by
    show oneS (σ t.opp) (Fin.last _) = oneS (σ t.opp) (Fin.last (cnt _))
    rw [oneS_last, oneS_last']
  rw [h1]
  exact congrArg _ h.symm

theorem chordal_red (hk : 0 < k) (σ : Vals S) :
    chordal k (S.word (oneV σ)) = chordal k (S.red.word (redV σ)) :=
  N14_1.chordal_eq_of_cum hk (S.ordered _) (S.red.ordered _) fun s _ hr => cum_red σ s hr

theorem chordal_red_turn (hk : 0 < k) (σ : Vals S) :
    chordal k (S.turn.word (turnV (oneV σ))) = chordal k (S.red.word (redV σ)).check := by
  rw [check_word]
  exact N14_1.chordal_eq_of_cum hk (S.turn.ordered _) (S.red.turn.ordered _)
    fun t _ hr => cum_red_turn σ t hr

theorem res_red (c : Curve) (σ : Vals S) (s : Side) :
    resE k c (S.red.x s) (redV σ s) = resE k c (S.x s) (oneV σ s) :=
  sum_one (S.x s) (σ s) (fun y b => reversalExponent k b * Real.log (sideD c y)) fun y => by
    simp [reversalExponent]

theorem red_atMostOne (σ : Vals S) : (S.red.word (redV σ)).atMostOne := by
  intro s
  have h : ∀ y ∈ (S.red.word (redV σ)).sites s \ {0}, ∃ i, y = S.red.x s i := by
    rintro y ⟨⟨b, hb⟩, hy⟩
    rw [S.red.atSide] at hb
    rcases List.mem_cons.1 hb with h | h
    · exact absurd (congrArg Prod.fst h) hy
    · obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
      exact ⟨i, (congrArg Prod.fst hi).symm⟩
  intro y hy y' hy'
  obtain ⟨i, rfl⟩ := h y hy
  obtain ⟨j, rfl⟩ := h y' hy'
  rw [(cnt_sub (S.n s)).elim i j]

/-- **The powers of the reduced word on the exchanged curve.** -/
theorem powers_red (σ : Vals S) {c : Curve} (hs : c.Simple) (hc : halfChord c)
    (hN : ∀ s, Nrm c s ∨ IsEmpty (Fin (S.n s))) :
    powers k (S.red.word (redV σ)) (changeEnds c) =
      Real.exp (-(resE k c (S.x .left) (oneV σ .left) + resE k c (S.x .right) (oneV σ .right))) := by
  have h : ∀ s, Nrm c s ∨ IsEmpty (Fin (S.red.n s)) := fun s => (hN s).imp id fun h => by
    have hn : S.n s = 0 := by
      rcases Nat.eq_zero_or_pos (S.n s) with h' | h'
      · exact h'
      · exact h.elim ⟨0, h'⟩
    show IsEmpty (Fin (cnt (S.n s)))
    rw [hn]; exact Fin.isEmpty
  unfold powers
  rw [show (S.red.word (redV σ)).right = S.red.side (redV σ) .right from rfl,
    show (S.red.word (redV σ)).left = S.red.side (redV σ) .left from rfl,
    tilt_word _ hs hc _ (h .right), tilt_word _ hs hc _ (h .left), res_red, res_red, ← Real.exp_add]
  congr 1; ring

end IGBlueprint.Lib.N7_2Fin
