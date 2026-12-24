import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N77_4StubLift

/-!
# Node 78.1, `held_trace`: the pinch of a self-touching stub

Taken over with proofs unchanged from the other group, `IGBlueprint/Lib/N78_1Pinch.lean`, commit 82fc11e9; only the name space is another one.
Deterministic plane topology over `orderedLifts`; the result is `pinch_confines`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_MxpB

open IGBlueprint

/-- The second path stays in the hull of an initial piece `c` of the first path until it first visits a double point
`q ≠ 0` of `c`.

On paper. `c.run` has no interval of constancy (constant clock speed, `c` not constant), so `c` passes through `q` at
two times of the first path. Read on the lift `a` of the first path: two times `u₁ < u₂` with
`a u₂ = a u₁ ± 2πi` (`a` is injective, and `a` and its shift by `2πi` do not cross, by the two `lower` clauses of
`orderedLifts`). The lift `b` of the second path lies in the closed strip between `a` and `a + 2πi`, which is pinched at
the contact point. The periodic line made of the translates of `a` on `[u₁, u₂]` runs along the boundary of the strip,
below on one side of the pinch and above on the other, and `b` cannot pass it except at the pinch. So `b` stays on the
side of `Re → -∞` until it reaches the pinch, and the points of that side are sent by `exp` into the hull of the loop,
which lies in the hull of `c`. In particular the second path does visit `q`. -/
theorem pc_exp_deck (i : ℤ) (y : ℂ) : Complex.exp (deck i y) = Complex.exp y := by
  rw [deck, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨i, by simp only [fullTurn]; push_cast; ring⟩

/-- A translate of a proper line by a whole number of turns is again a proper line. -/
theorem pc_proper_deck {f : ℝ → ℂ} (hf : Lib.N29_1.ProperLine f) (n : ℤ) :
    Lib.N29_1.ProperLine (deck n ∘ f) := by
  have hre : Complex.re ∘ (deck n ∘ f) = Complex.re ∘ f := by
    funext t; simp [deck, fullTurn]
  refine ⟨?_, fun a b h => hf.inj ?_, by rw [hre]; exact hf.lo, by rw [hre]; exact hf.hi⟩
  · have := hf.cont; unfold deck; fun_prop
  · simpa [deck] using h

/-- A translate of a line by a whole number of turns is again a line. -/
theorem pc_line_translate {a : Passage} (ha : a.line) (i : ℤ) : (a.translate i).line := by
  have P := pc_proper_deck (Lib.N77_4.proper_of_line ha) i
  exact ⟨ha.1, P.cont, P.inj, P.lo, P.hi⟩

/-- The translates of the first lift by whole turns are proper lines, each lying above the previous ones, and
the second lift lies between the first lift and its translate by one turn. -/
theorem pc_stack {x : DirectedPair} {a b : Passage} (hab : orderedLifts a b x) :
    a.line ∧ b.line ∧ (∀ i : ℤ, Lib.N29_1.ProperLine (deck i ∘ a.pos)) ∧
      (∀ i j : ℤ, i ≤ j → Lib.N29_1.Above (deck i ∘ a.pos) (deck j ∘ a.pos)) ∧
      Lib.N29_1.Above a.pos b.pos ∧ Lib.N29_1.Above b.pos (deck 1 ∘ a.pos) := by
  have hal : a.line := hab.1.1
  have hbl : b.line := hab.2.1.1
  have hP : ∀ i : ℤ, Lib.N29_1.ProperLine (deck i ∘ a.pos) :=
    fun i => pc_proper_deck (Lib.N77_4.proper_of_line hal) i
  have hQ : ∀ i : ℤ, Lib.N29_1.ProperLine (deck i ∘ b.pos) :=
    fun i => pc_proper_deck (Lib.N77_4.proper_of_line hbl) i
  have h1 : ∀ i : ℤ, Lib.N29_1.Above (deck i ∘ a.pos) (deck i ∘ b.pos) := fun i => by
    obtain ⟨l1, -, -⟩ := hab.2.2 i
    exact l1.2.2.2
  have h2 : ∀ i : ℤ, Lib.N29_1.Above (deck i ∘ b.pos) (deck (i + 1) ∘ a.pos) := fun i => by
    obtain ⟨-, l2, -⟩ := hab.2.2 i
    exact l2.2.2.2
  have h3 : ∀ i : ℤ, Lib.N29_1.Above (deck i ∘ a.pos) (deck (i + 1) ∘ a.pos) := fun i =>
    Lib.N29_1.Above.trans (hP i) (hQ i) (h1 i) (h2 i)
  have hA : ∀ i j : ℤ, i ≤ j → Lib.N29_1.Above (deck i ∘ a.pos) (deck j ∘ a.pos) := by
    intro i j hij
    induction j, hij using Int.le_induction with
    | base => exact (hP i).subset_closure_sides.trans inter_subset_left
    | succ k hik ih => exact Lib.N29_1.Above.trans (hP i) (hP k) ih (h3 k)
  have e0 : ∀ g : ℝ → ℂ, deck 0 ∘ g = g := fun g => by funext t; simp [deck]
  refine ⟨hal, hbl, hP, hA, ?_, ?_⟩
  · have := h1 0
    rwa [e0, e0] at this
  · have := h2 0
    rwa [e0, zero_add] at this

/-- A point on both outer lines lies on a line between them. -/
theorem pc_mem_middle {f g h : ℝ → ℂ} (hf : Lib.N29_1.ProperLine f) (hg : Lib.N29_1.ProperLine g)
    (hfg : Lib.N29_1.Above f g) (hgh : Lib.N29_1.Above g h) {z : ℂ} (z1 : z ∈ range f)
    (z2 : z ∈ range h) : z ∈ range g := by
  rw [← hg.closure_up_inter]
  exact ⟨hgh z2, Lib.N29_1.Above.dual hf hg hfg z1⟩

/-- The real part of a proper line is bounded above up to any given time. -/
theorem pc_re_bound {f : ℝ → ℂ} (hf : Lib.N29_1.ProperLine f) (x : ℝ) :
    ∃ M, ∀ u ≤ x, (f u).re ≤ M := by
  obtain ⟨R, hR⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_le_atBot (0 : ℝ)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := R) (b := x)).exists_bound_of_continuousOn
    (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨max 0 C, fun u hu => ?_⟩
  by_cases h : u ≤ R
  · exact (hR u h).trans (le_max_left _ _)
  · have h' := hC u ⟨(not_le.1 h).le, hu⟩
    rw [Real.norm_eq_abs] at h'
    exact ((le_abs_self _).trans h').trans (le_max_right _ _)

/-- Points of a line above `f` are not below `f`. -/
theorem pc_disj_down {f g : ℝ → ℂ} (hf : Lib.N29_1.ProperLine f) (h : Lib.N29_1.Above f g) :
    Disjoint (range g) (Lib.N29_1.downSet f) :=
  (hf.disjoint_closure_up.mono_right h).symm

/-- Points of a line below `g` are not above `g`. -/
theorem pc_disj_up {f g : ℝ → ℂ} (hf : Lib.N29_1.ProperLine f) (hg : Lib.N29_1.ProperLine g)
    (h : Lib.N29_1.Above f g) : Disjoint (range f) (Lib.N29_1.upSet g) :=
  (hg.disjoint_closure_down.mono_right (Lib.N29_1.Above.dual hf hg h)).symm

/-- A proper line lies weakly above itself. -/
theorem pc_above_self {f : ℝ → ℂ} (hf : Lib.N29_1.ProperLine f) : Lib.N29_1.Above f f :=
  hf.subset_closure_sides.trans inter_subset_left

/-- Two different times at which the first lift has the same image under the exponential give a common point
of the lift and of its translate by one turn, reached by both lines no later than the later of the two times. -/
theorem pc_exists_pin {a : Passage} (ha : a.line) (hP : ∀ i : ℤ, Lib.N29_1.ProperLine (deck i ∘ a.pos))
    (hA : ∀ i j : ℤ, i ≤ j → Lib.N29_1.Above (deck i ∘ a.pos) (deck j ∘ a.pos)) {s₁ s₂ : ℝ}
    (hs : s₁ ≠ s₂) (he : Complex.exp (a.pos s₁) = Complex.exp (a.pos s₂)) :
    ∃ x w : ℝ, x ≤ max s₁ s₂ ∧ w ≤ max s₁ s₂ ∧ a.pos x = deck 1 (a.pos w) ∧
      Complex.exp (a.pos x) = Complex.exp (a.pos s₁) := by
  classical
  have hf0 : Lib.N29_1.ProperLine a.pos := Lib.N77_4.proper_of_line ha
  have e0 : ∀ g : ℝ → ℂ, deck 0 ∘ g = g := fun g => by funext t; simp [deck]
  have hup : ∀ j : ℤ, 0 ≤ j → Lib.N29_1.Above a.pos (deck j ∘ a.pos) := fun j hj => by
    have := hA 0 j hj
    rwa [e0] at this
  have hdn : ∀ j : ℤ, j ≤ 0 → Lib.N29_1.Above (deck j ∘ a.pos) a.pos := fun j hj => by
    have := hA j 0 hj
    rwa [e0] at this
  have hcast : ∀ m : ℕ, 1 ≤ m → ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := fun m hm => by omega
  -- the two times differ by a nonzero number of turns
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hs (ha.2.2.1 (by simpa using hk))
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ t t' : ℝ, t ≤ max s₁ s₂ ∧ t' ≤ max s₁ s₂ ∧
      Complex.exp (a.pos t) = Complex.exp (a.pos s₁) ∧ a.pos t' = deck (n : ℤ) (a.pos t) := by
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · refine ⟨k.natAbs, Int.natAbs_pos.2 hk0, s₁, s₂, le_max_left _ _, le_max_right _ _, rfl, ?_⟩
      have e : ((k.natAbs : ℕ) : ℤ) = -k := by omega
      rw [e]
      simp only [deck, fullTurn]
      push_cast
      linear_combination -hk
    · refine ⟨k.natAbs, Int.natAbs_pos.2 hk0, s₂, s₁, le_max_right _ _, le_max_left _ _, he.symm, ?_⟩
      have e : ((k.natAbs : ℕ) : ℤ) = k := by omega
      rw [e]
      simp only [deck, fullTurn]
      push_cast
      linear_combination hk
  -- the least number of turns between two such times
  obtain ⟨n, ⟨hn0, t, t', ht, ht', het, hft⟩, hnmin⟩ : ∃ n : ℕ, (0 < n ∧ ∃ t t' : ℝ,
      t ≤ max s₁ s₂ ∧ t' ≤ max s₁ s₂ ∧ Complex.exp (a.pos t) = Complex.exp (a.pos s₁) ∧
      a.pos t' = deck (n : ℤ) (a.pos t)) ∧ ∀ m < n, ¬ (0 < m ∧ ∃ t t' : ℝ,
      t ≤ max s₁ s₂ ∧ t' ≤ max s₁ s₂ ∧ Complex.exp (a.pos t) = Complex.exp (a.pos s₁) ∧
      a.pos t' = deck (m : ℤ) (a.pos t)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  rcases (show n = 1 ∨ 2 ≤ n by omega) with h1 | h2
  · refine ⟨t', t, ht', ht, ?_, ?_⟩
    · rw [hft, h1, Nat.cast_one]
    · rw [hft, pc_exp_deck, het]
  exfalso
  -- the point `a t'` lies on the translate by one turn, at a time `w` after the given times
  obtain ⟨w, hw⟩ : a.pos t' ∈ range (deck 1 ∘ a.pos) :=
    pc_mem_middle hf0 (hP 1) (hup 1 zero_le_one) (hA 1 n (by omega)) ⟨t', rfl⟩ ⟨t, hft.symm⟩
  have hwU : max s₁ s₂ < w := by
    by_contra hc
    refine hnmin (n - 1) (by omega) ⟨by omega, t, w, ht, not_lt.1 hc, het, ?_⟩
    have hw' : deck 1 (a.pos w) = a.pos t' := hw
    rw [hcast n (by omega)]
    simp only [deck] at hw' hft ⊢
    push_cast at hw' hft ⊢
    linear_combination hw' + hft
  -- the point `a t + 2πi` lies on the first lift, at a time `w'` after the given times
  obtain ⟨w', hw'⟩ : deck 1 (a.pos t) ∈ range a.pos :=
    pc_mem_middle (hP (1 - n)) hf0 (hdn (1 - n) (by omega)) (hup 1 zero_le_one)
      ⟨t', by
        show deck (1 - (n : ℤ)) (a.pos t') = deck 1 (a.pos t)
        rw [hft]; simp only [deck]; push_cast; ring⟩ ⟨t, rfl⟩
  have hw'U : max s₁ s₂ < w' := by
    by_contra hc
    refine hnmin (n - 1) (by omega) ⟨by omega, w', t', not_lt.1 hc, ht', ?_, ?_⟩
    · rw [hw', pc_exp_deck, het]
    · rw [hcast n (by omega), hft, hw']
      simp only [deck]; push_cast; ring
  -- the cut at the pin `a t'` separates the two sides
  obtain ⟨V, W, -, -, hVW, -, hwall⟩ :=
    Lib.N29_5.exists_pin_cut_of ha (pc_line_translate ha 1) (hup 1 zero_le_one)
      ⟨t', rfl⟩ ⟨w, hw⟩
  have hdf1 : Disjoint (range a.pos) (Lib.N29_1.downSet a.pos) := pc_disj_down hf0 (pc_above_self hf0)
  have hdf2 : Disjoint (range a.pos) (Lib.N29_1.upSet (deck 1 ∘ a.pos)) :=
    pc_disj_up hf0 (hP 1) (hup 1 zero_le_one)
  have hdg1 : Disjoint (range (deck 1 ∘ a.pos)) (Lib.N29_1.downSet a.pos) :=
    pc_disj_down hf0 (hup 1 zero_le_one)
  have hdg2 : Disjoint (range (deck 1 ∘ a.pos)) (Lib.N29_1.upSet (deck 1 ∘ a.pos)) :=
    pc_disj_up (hP 1) (hP 1) (pc_above_self (hP 1))
  have hW := (hwall a.pos hf0 hdf1 hdf2 t' rfl).2 w' (lt_of_le_of_lt ht' hw'U)
  have hV := (hwall (deck 1 ∘ a.pos) (hP 1) hdg1 hdg2 w hw).1 t (lt_of_le_of_lt ht hwU)
  have e : (deck 1 ∘ a.pos) t = a.pos w' := hw'.symm
  rw [e] at hV
  exact Set.disjoint_left.1 hVW hV hW

/-- Up to its visit of a common point of the first lift and of its translate by one turn, the second lift stays
in an open region bounded on the right, of bounded height on every half-plane `Re ≥ m`, whose boundary consists
of points of the two lines before their visits of that common point. -/
theorem pc_trap {a b : Passage} (ha : a.line) (hP : ∀ i : ℤ, Lib.N29_1.ProperLine (deck i ∘ a.pos))
    (hb : Lib.N29_1.ProperLine b.pos) (hab : Lib.N29_1.Above a.pos b.pos)
    (hba : Lib.N29_1.Above b.pos (deck 1 ∘ a.pos))
    {x w : ℝ} (hz : a.pos x = deck 1 (a.pos w)) {sp : ℝ} (hsp : b.pos sp = a.pos x) :
    ∃ O : Set ℂ, IsOpen O ∧ (∃ M : ℝ, ∀ y ∈ O, y.re ≤ M) ∧
      (∀ m : ℝ, ∃ H : ℝ, ∀ y ∈ O, m ≤ y.re → |y.im| ≤ H) ∧
      (∀ y ∈ closure O, y ∉ O →
        ∃ u, (u ≤ x ∧ y = a.pos u) ∨ (u ≤ w ∧ y = deck 1 (a.pos u))) ∧
      ∀ s ≤ sp, b.pos s ∈ O ∨
        ∃ u, (u ≤ x ∧ b.pos s = a.pos u) ∨ (u ≤ w ∧ b.pos s = deck 1 (a.pos u)) := by
  have hf : Lib.N29_1.ProperLine a.pos := Lib.N77_4.proper_of_line ha
  have hg : Lib.N29_1.ProperLine (deck 1 ∘ a.pos) := hP 1
  have hfg : Lib.N29_1.Above a.pos (deck 1 ∘ a.pos) := Lib.N29_1.Above.trans hf hb hab hba
  -- the cut at the common point
  obtain ⟨V, W, hV, hW, hVW, hcov, hwall⟩ :=
    Lib.N29_5.exists_pin_cut_of ha (pc_line_translate ha 1) hfg ⟨x, rfl⟩ ⟨w, hz.symm⟩
  have wf := hwall a.pos hf (pc_disj_down hf (pc_above_self hf)) (pc_disj_up hf hg hfg) x rfl
  have wg := hwall (deck 1 ∘ a.pos) hg (pc_disj_down hf hfg)
    (pc_disj_up hg hg (pc_above_self hg)) w hz.symm
  have wb := hwall b.pos hb (pc_disj_down hf hab) (pc_disj_up hb hg hba) sp hsp
  obtain ⟨hUf, -, hdf, hcf, -⟩ := hf.sides
  obtain ⟨-, hDg, hdg, hcg, -⟩ := hg.sides
  -- a point outside `W`, not below the first line and not above the second, lies strictly between
  -- the two lines or on one of them before the common point
  have classify : ∀ y, y ∉ W → y ∉ Lib.N29_1.downSet a.pos →
      y ∉ Lib.N29_1.upSet (deck 1 ∘ a.pos) →
      y ∈ Lib.N29_1.upSet a.pos ∩ Lib.N29_1.downSet (deck 1 ∘ a.pos) ∨
        ∃ u, (u ≤ x ∧ y = a.pos u) ∨ (u ≤ w ∧ y = deck 1 (a.pos u)) := by
    intro y hyW hyd hyu
    by_cases h1 : y ∈ range a.pos
    · obtain ⟨u, rfl⟩ := h1
      exact Or.inr ⟨u, Or.inl ⟨not_lt.1 fun hu => hyW (wf.2 u hu), rfl⟩⟩
    by_cases h2 : y ∈ range (deck 1 ∘ a.pos)
    · obtain ⟨u, rfl⟩ := h2
      exact Or.inr ⟨u, Or.inr ⟨not_lt.1 fun hu => hyW (wg.2 u hu), rfl⟩⟩
    have e1 : y ∈ Lib.N29_1.upSet a.pos ∪ Lib.N29_1.downSet a.pos := by rw [hcf]; exact h1
    have e2 : y ∈ Lib.N29_1.upSet (deck 1 ∘ a.pos) ∪ Lib.N29_1.downSet (deck 1 ∘ a.pos) := by
      rw [hcg]; exact h2
    exact Or.inl ⟨e1.resolve_right hyd, e2.resolve_left hyu⟩
  -- the boundary of the region
  have hclO : ∀ y ∈ closure (V ∩ (Lib.N29_1.upSet a.pos ∩ Lib.N29_1.downSet (deck 1 ∘ a.pos))),
      y ∉ V ∩ (Lib.N29_1.upSet a.pos ∩ Lib.N29_1.downSet (deck 1 ∘ a.pos)) →
      ∃ u, (u ≤ x ∧ y = a.pos u) ∨ (u ≤ w ∧ y = deck 1 (a.pos u)) := by
    intro y hy hyO
    have hyV : y ∈ closure V := closure_mono inter_subset_left hy
    have hyU : y ∈ closure (Lib.N29_1.upSet a.pos) :=
      closure_mono (inter_subset_right.trans inter_subset_left) hy
    have hyD : y ∈ closure (Lib.N29_1.downSet (deck 1 ∘ a.pos)) :=
      closure_mono (inter_subset_right.trans inter_subset_right) hy
    have hyW : y ∉ W := fun h => Set.disjoint_left.1 (hVW.closure_left hW) hyV h
    have hyd : y ∉ Lib.N29_1.downSet a.pos := fun h => Set.disjoint_left.1 hf.disjoint_closure_up h hyU
    have hyu : y ∉ Lib.N29_1.upSet (deck 1 ∘ a.pos) := fun h =>
      Set.disjoint_left.1 hg.disjoint_closure_down h hyD
    rcases classify y hyW hyd hyu with h | h
    · exfalso
      rcases hcov h with h' | h'
      · exact hyO ⟨h', h⟩
      · exact hyW h'
    · exact h
  -- the region is bounded on the right by the points of the lines before the common point
  obtain ⟨M₁, hM₁⟩ := pc_re_bound hf x
  obtain ⟨M₂, hM₂⟩ := pc_re_bound hg w
  have hZre : ∀ y : ℂ, (∃ u, (u ≤ x ∧ y = a.pos u) ∨ (u ≤ w ∧ y = deck 1 (a.pos u))) →
      y.re ≤ max M₁ M₂ := by
    rintro y ⟨u, ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩
    · exact (hM₁ u hu).trans (le_max_left _ _)
    · exact (hM₂ u hu).trans (le_max_right _ _)
  have hupf : Lib.N29_1.upSet a.pos ⊆ (range a.pos)ᶜ := fun y hy => by
    rw [← hcf]; exact Or.inl hy
  have hMO : ∀ y ∈ V ∩ (Lib.N29_1.upSet a.pos ∩ Lib.N29_1.downSet (deck 1 ∘ a.pos)),
      y.re ≤ max M₁ M₂ := by
    intro y hy
    by_contra hlt
    have hHc : IsPreconnected {c : ℂ | max M₁ M₂ < c.re} :=
      (convex_halfSpace_re_gt (max M₁ M₂)).isPreconnected
    have hsub := hHc.subset_of_closure_inter_subset (hV.inter (hUf.inter hDg))
      ⟨y, not_le.1 hlt, hy⟩ (by
        rintro c ⟨hc1, hc2⟩
        by_contra hcO
        have hc3 : max M₁ M₂ < c.re := hc2
        exact (not_le.2 hc3) (hZre c (hclO c hc1 hcO)))
    obtain ⟨t, ht⟩ := (hf.hi.eventually (eventually_gt_atTop (max M₁ M₂))).exists
    have hmem := hsub (show a.pos t ∈ {c : ℂ | max M₁ M₂ < c.re} from ht)
    exact hupf hmem.2.1 ⟨t, rfl⟩
  -- the region has bounded height on every half-plane `Re ≥ m`
  have hIO : ∀ m : ℝ, ∃ H : ℝ, ∀ y ∈ V ∩ (Lib.N29_1.upSet a.pos ∩
      Lib.N29_1.downSet (deck 1 ∘ a.pos)), m ≤ y.re → |y.im| ≤ H := by
    intro m
    obtain ⟨H₁, hH₁⟩ := hf.exists_im_bound m (max M₁ M₂)
    obtain ⟨H₂, hH₂⟩ := hg.exists_im_bound m (max M₁ M₂)
    refine ⟨max H₁ H₂, fun y hy hmy => ?_⟩
    have hre : y.re ∈ Icc m (max M₁ M₂) := ⟨hmy, hMO y hy⟩
    rw [abs_le]
    constructor
    · by_contra hlt
      have hlt' : y.im < -max H₁ H₂ := not_le.1 hlt
      have hd : y ∈ Lib.N29_1.downSet a.pos := by
        refine hf.mem_downSet_of_ray fun t ht hmem => ?_
        obtain ⟨s, hs⟩ := hmem
        have hre' : (y - (t : ℂ) * Complex.I).re = y.re := by simp
        have him' : (y - (t : ℂ) * Complex.I).im = y.im - t := by simp
        have h1 := hH₁ s (by rw [hs, hre']; exact hre)
        rw [hs, him'] at h1
        have h2 := (abs_lt.1 h1).1
        linarith [le_max_left H₁ H₂]
      exact Set.disjoint_left.1 hdf hy.2.1 hd
    · by_contra hlt
      have hlt' : max H₁ H₂ < y.im := not_le.1 hlt
      have hu : y ∈ Lib.N29_1.upSet (deck 1 ∘ a.pos) := by
        refine hg.mem_upSet_of_ray fun t ht hmem => ?_
        obtain ⟨s, hs⟩ := hmem
        have hre' : (y + (t : ℂ) * Complex.I).re = y.re := by simp
        have him' : (y + (t : ℂ) * Complex.I).im = y.im + t := by simp
        have h1 := hH₂ s (by rw [hs, hre']; exact hre)
        rw [hs, him'] at h1
        have h2 := (abs_lt.1 h1).2
        linarith [le_max_right H₁ H₂]
      exact Set.disjoint_left.1 hdg hu hy.2.2
  refine ⟨V ∩ (Lib.N29_1.upSet a.pos ∩ Lib.N29_1.downSet (deck 1 ∘ a.pos)),
    hV.inter (hUf.inter hDg), ⟨_, hMO⟩, hIO, hclO, ?_⟩
  -- the second lift before the common point
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact Or.inr ⟨x, Or.inl ⟨le_rfl, hsp⟩⟩
  · have hV' := wb.1 s hlt
    have hbW : b.pos s ∉ W := fun h => Set.disjoint_left.1 hVW hV' h
    have hbd : b.pos s ∉ Lib.N29_1.downSet a.pos := fun h =>
      Set.disjoint_left.1 (pc_disj_down hf hab) ⟨s, rfl⟩ h
    have hbu : b.pos s ∉ Lib.N29_1.upSet (deck 1 ∘ a.pos) := fun h =>
      Set.disjoint_left.1 (pc_disj_up hb hg hba) ⟨s, rfl⟩ h
    rcases classify _ hbW hbd hbu with h | h
    · exact Or.inl ⟨hV', h⟩
    · exact Or.inr h

/-- Let `O` be an open set in a half-plane `Re ≤ M`, of bounded height on every half-plane `Re ≥ m`, whose
boundary points are sent by the exponential into a set `K` containing `0`. Then the exponential sends `O` off
the component of `∞` in the complement of `K`. -/
theorem pc_escape {O : Set ℂ} {K : Set Sph} (hO : IsOpen O) (hM : ∃ M : ℝ, ∀ y ∈ O, y.re ≤ M)
    (hI : ∀ m : ℝ, ∃ H : ℝ, ∀ y ∈ O, m ≤ y.re → |y.im| ≤ H)
    (hcl : ∀ y ∈ closure O, y ∉ O → pt (Complex.exp y) ∈ K) (hK0 : pt 0 ∈ K) :
    ∀ y ∈ O, pt (Complex.exp y) ∉ connectedComponentIn Kᶜ pole := by
  obtain ⟨M, hM⟩ := hM
  have hemb : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have hYo : IsOpen (pt '' (Complex.exp '' O)) := hemb.isOpenMap _ (Complex.isOpenMap_exp _ hO)
  -- the image of `O` is bounded, so its closure avoids `∞`
  have hbd : Complex.exp '' O ⊆ Metric.closedBall 0 (Real.exp M) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]
    exact Real.exp_le_exp.2 (hM y hy)
  have hpole : pole ∉ closure (pt '' (Complex.exp '' O)) := by
    have hc : IsClosed (pt '' Metric.closedBall (0 : ℂ) (Real.exp M)) :=
      ((isCompact_closedBall _ _).image hemb.continuous).isClosed
    intro h
    obtain ⟨z, -, hz⟩ := closure_minimal (image_mono hbd) hc h
    exact OnePoint.coe_ne_infty z hz
  -- a limit point of the image outside `K` lies in the image
  have hclos : ∀ p ∈ closure (pt '' (Complex.exp '' O)), p ∉ K → p ∈ pt '' (Complex.exp '' O) := by
    intro p hp hpK
    by_cases hpp : p = pole
    · subst hpp
      exact absurd hp hpole
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpp
    have hzS : z ∈ closure (Complex.exp '' O) := by
      rw [hemb.toIsEmbedding.closure_eq_preimage_closure_image]
      exact hp
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hpK hK0
    obtain ⟨m, hmz⟩ : ∃ m : ℝ, Real.exp m < ‖z‖ := by
      refine ⟨Real.log ‖z‖ - 1, ?_⟩
      have h1 := Real.exp_log (norm_pos_iff.2 hz0)
      have h2 := Real.exp_lt_exp.2 (sub_one_lt (Real.log ‖z‖))
      rwa [h1] at h2
    obtain ⟨H, hH⟩ := hI m
    have hbdd : Bornology.IsBounded (O ∩ {y : ℂ | m ≤ y.re}) := by
      refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨|m| + |M| + H, fun y hy => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy1 : y ∈ O := hy.1
      have hy2 : m ≤ y.re := hy.2
      have h1 : |y.re| ≤ |m| + |M| := abs_le.2
        ⟨by linarith [neg_abs_le m, abs_nonneg M], by linarith [le_abs_self M, abs_nonneg m, hM y hy1]⟩
      have h2 := hH y hy1 hy2
      linarith [Complex.norm_le_abs_re_add_abs_im y]
    have hzc : z ∈ closure (Complex.exp '' (O ∩ {y : ℂ | m ≤ y.re})) := by
      have hU : IsOpen {v : ℂ | Real.exp m < ‖v‖} := isOpen_lt continuous_const continuous_norm
      have h1 := hU.inter_closure ⟨hmz, hzS⟩
      refine closure_mono ?_ h1
      rintro _ ⟨hv, ⟨y, hy, rfl⟩⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      have hv' : Real.exp m < Real.exp y.re := by rw [← Complex.norm_exp]; exact hv
      exact (Real.exp_lt_exp.1 hv').le
    have hcl2 : closure (Complex.exp '' (O ∩ {y : ℂ | m ≤ y.re})) ⊆
        Complex.exp '' closure (O ∩ {y : ℂ | m ≤ y.re}) :=
      closure_minimal (image_mono subset_closure)
        (hbdd.isCompact_closure.image Complex.continuous_exp).isClosed
    obtain ⟨y', hy', hy'z⟩ := hcl2 hzc
    have hy'O : y' ∈ closure O := closure_mono inter_subset_left hy'
    by_cases hin : y' ∈ O
    · exact ⟨z, ⟨y', hin, hy'z⟩, rfl⟩
    · exfalso
      have h := hcl y' hy'O hin
      rw [hy'z] at h
      exact hpK h
  -- the component of `∞` is connected, meets no limit point of the image outside the image,
  -- and contains `∞`, which is not in the image
  intro y hy hyc
  have hpK : pole ∈ Kᶜ := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hyc
    exact hyc
  have hC : IsPreconnected (connectedComponentIn Kᶜ pole) := isPreconnected_connectedComponentIn
  have hsub : connectedComponentIn Kᶜ pole ⊆ pt '' (Complex.exp '' O) :=
    hC.subset_of_closure_inter_subset hYo ⟨_, hyc, ⟨Complex.exp y, ⟨y, hy, rfl⟩, rfl⟩⟩
      (fun p hp => hclos p hp.1 (connectedComponentIn_subset _ _ hp.2))
  obtain ⟨v, -, hv⟩ := hsub (mem_connectedComponentIn hpK)
  exact OnePoint.coe_ne_infty v hv

/-- Up to its visit of the common point, the image of the second lift avoids the component of `∞` in the
complement of any set containing `0` and the images of the two lines before that point. -/
theorem pc_core {a b : Passage} (ha : a.line) (hP : ∀ i : ℤ, Lib.N29_1.ProperLine (deck i ∘ a.pos))
    (hb : Lib.N29_1.ProperLine b.pos) (hab : Lib.N29_1.Above a.pos b.pos)
    (hba : Lib.N29_1.Above b.pos (deck 1 ∘ a.pos))
    {x w : ℝ} (hz : a.pos x = deck 1 (a.pos w)) {sp : ℝ} (hsp : b.pos sp = a.pos x) {K : Set Sph}
    (hK0 : pt 0 ∈ K) (hKx : ∀ u ≤ x, pt (Complex.exp (a.pos u)) ∈ K)
    (hKw : ∀ u ≤ w, pt (Complex.exp (a.pos u)) ∈ K) {s : ℝ} (hs : s ≤ sp) :
    pt (Complex.exp (b.pos s)) ∉ connectedComponentIn Kᶜ pole := by
  obtain ⟨O, hO, hM, hI, hcl, hbO⟩ := pc_trap ha hP hb hab hba hz hsp
  have hZ : ∀ y : ℂ, (∃ u, (u ≤ x ∧ y = a.pos u) ∨ (u ≤ w ∧ y = deck 1 (a.pos u))) →
      pt (Complex.exp y) ∈ K := by
    rintro y ⟨u, ⟨hu, rfl⟩ | ⟨hu, rfl⟩⟩
    · exact hKx u hu
    · rw [pc_exp_deck]; exact hKw u hu
  rcases hbO s hs with h | h
  · exact pc_escape hO hM hI (fun y hy hyO => hZ y (hcl y hy hyO)) hK0 _ h
  · exact fun hc => (connectedComponentIn_subset _ _ hc) (hZ _ h)

/-- The function describing an initial piece of a curve is continuous on `[0, 1]`. -/
theorem pc_part_cont (A : Curve) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun s : ℝ => A.run (0 + (T - 0) * s)) (Icc 0 1) := by
  have hlin : ContinuousOn (fun s : ℝ => 0 + (T - 0) * s) (Icc 0 1) := by fun_prop
  have hmaps : MapsTo (fun s : ℝ => 0 + (T - 0) * s) (Icc 0 1) unitInterval := by
    intro s hs
    show 0 + (T - 0) * s ∈ Icc (0 : ℝ) 1
    refine ⟨?_, ?_⟩ <;>
      nlinarith [mul_nonneg hT.1 hs.1, mul_le_mul_of_nonneg_left hs.2 hT.1, hT.2]
  have h := (Lib.N1_2.continuousOn_run A).comp hlin hmaps
  exact h

/-- An initial piece of a curve runs, after a change of clock, along the curve at the rescaled times. -/
theorem pc_part_clock (A : Curve) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ, Lib.N62_7Fin.Clk φ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 T).run (φ u) = A.run (T * u) := by
  obtain ⟨φ, hφ⟩ := Lib.N62_7Fin.exists_clocked (pc_part_cont A hT)
  refine ⟨φ, hφ.toClk, fun u hu => ?_⟩
  have h := hφ.run u hu
  rw [show T * u = 0 + (T - 0) * u by ring]
  exact h

/-- The trace of an initial piece of a curve is the image of the corresponding interval of times. -/
theorem pc_part_trace (A : Curve) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) :
    (A.part 0 T).trace = A.run '' Icc 0 T := by
  obtain ⟨φ, hφ⟩ := Lib.N62_7Fin.exists_clocked (pc_part_cont A hT)
  have htr := hφ.trace
  have e : A.part 0 T = Curve.ofFun (fun s : ℝ => A.run (0 + (T - 0) * s)) := rfl
  rw [e, htr]
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨0 + (T - 0) * s, ⟨by nlinarith [mul_nonneg hT.1 hs.1],
      by nlinarith [mul_le_mul_of_nonneg_left hs.2 hT.1]⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hT.1 with h0 | hpos
    · subst h0
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      subst hr0
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · refine ⟨r / T, ⟨div_nonneg hr.1 hpos.le, (div_le_one hpos).2 hr.2⟩, ?_⟩
      show A.run (0 + (T - 0) * (r / T)) = A.run r
      rw [zero_add, sub_zero, mul_div_cancel₀ r hpos.ne']

/-- The trace of a curve until its first visit of `q` lies in the image of the times before any visit of `q`. -/
theorem pc_through_sub (B : Curve) (q : Sph) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hq : B.run r = q) :
    (B.through {q}).trace ⊆ B.run '' Icc 0 r := by
  have hlow : ∀ t ∈ insert (1 : ℝ) {t ∈ unitInterval | B.run t ∈ ({q} : Set Sph)}, 0 ≤ t := by
    rintro t (rfl | ⟨ht, -⟩)
    · exact zero_le_one
    · exact ht.1
  have hbdd : BddBelow (insert (1 : ℝ) {t ∈ unitInterval | B.run t ∈ ({q} : Set Sph)}) :=
    ⟨0, fun t ht => hlow t ht⟩
  have hτ0 : 0 ≤ B.firstTime {q} := by
    unfold Curve.firstTime
    exact le_csInf ⟨1, mem_insert _ _⟩ hlow
  have hτr : B.firstTime {q} ≤ r := by
    unfold Curve.firstTime
    exact csInf_le hbdd (mem_insert_of_mem _ ⟨hr, hq⟩)
  rw [Curve.through, pc_part_trace B ⟨hτ0, hτr.trans hr.2⟩]
  exact image_mono (Icc_subset_Icc_right hτr)

/-- On the side of the first curve: two different times of the lift with the same image `q` under the
exponential, such that the piece `c` contains `0` and the images of the lift up to the later of the two times. -/
theorem pc_lift_times {a : Passage} {A c : Curve} (hA : a.lifts A) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1)
    (hc : c = A.part 0 T) {q : Sph} (hq0 : q ≠ pt 0) {m₁ m₂ : ℝ} (hm₁ : m₁ ∈ Icc (0 : ℝ) 1)
    (hm₂ : m₂ ∈ Icc (0 : ℝ) 1) (hne : m₁ ≠ m₂) (e₁ : c.run m₁ = q) (e₂ : c.run m₂ = q)
    (hpole : pole ∉ c.trace) :
    ∃ s₁ s₂ : ℝ, s₁ ≠ s₂ ∧ q = pt (Complex.exp (a.pos s₁)) ∧
      Complex.exp (a.pos s₁) = Complex.exp (a.pos s₂) ∧ pt 0 ∈ c.trace ∧
      ∀ u ≤ max s₁ s₂, pt (Complex.exp (a.pos u)) ∈ c.trace := by
  obtain ⟨hal, hAe⟩ := hA
  obtain ⟨ψ, hψ, hψi, hψr⟩ :=
    Lib.N77_4.run_proj hal (hAe.symm.trans (Lib.N77_4.map_expPacked hal))
  subst hc
  obtain ⟨φ, hφ, hφr⟩ := pc_part_clock A hT
  have htr := pc_part_trace A hT
  have hA0 : A.run 0 = pt 0 := by
    have := hψr 0 ⟨le_rfl, zero_le_one⟩
    rwa [hψ.zero, Lib.N77_4.proj_zero] at this
  have h0 : pt 0 ∈ (A.part 0 T).trace := by
    rw [htr]; exact ⟨0, ⟨le_rfl, hT.1⟩, hA0⟩
  -- each visit of `q` by the piece comes from an interior time of the lift
  have key : ∀ m ∈ Icc (0 : ℝ) 1, (A.part 0 T).run m = q → ∃ u ∈ Icc (0 : ℝ) 1, φ u = m ∧
      ∃ v ∈ Ioo (0 : ℝ) 1, ψ v = T * u ∧ q = pt (Complex.exp (a.pos (Lib.N29_5.logit v))) := by
    intro m hm em
    obtain ⟨u, hu, rfl⟩ := hφ.surj hm
    rw [hφr u hu] at em
    have hTu : T * u ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hT.1 hu.1, by nlinarith [mul_le_mul_of_nonneg_left hu.2 hT.1, hT.2]⟩
    have hTu' : T * u ∈ Icc (0 : ℝ) T :=
      ⟨mul_nonneg hT.1 hu.1, by nlinarith [mul_le_mul_of_nonneg_left hu.2 hT.1]⟩
    obtain ⟨v, hv, hψv⟩ := hψ.surj hTu
    have hqv : Lib.N77_4.proj a.pos v = q := by rw [← hψr v hv, hψv, em]
    refine ⟨u, hu, rfl, ?_⟩
    rcases Lib.N77_4.icc_cases hv with rfl | rfl | hv'
    · rw [Lib.N77_4.proj_zero] at hqv
      exact absurd hqv.symm hq0
    · rw [Lib.N77_4.proj_one] at hqv
      exact absurd (by rw [htr, hqv]; exact ⟨T * u, hTu', em⟩) hpole
    · exact ⟨v, hv', hψv, by rw [← hqv, Lib.N77_4.proj_mem a.pos hv']⟩
  obtain ⟨u₁, hu₁, hφ₁, v₁, hv₁, hψ₁, hq₁⟩ := key m₁ hm₁ e₁
  obtain ⟨u₂, hu₂, hφ₂, v₂, hv₂, hψ₂, hq₂⟩ := key m₂ hm₂ e₂
  have hTpos : 0 < T := by
    rcases eq_or_lt_of_le hT.1 with h0 | h
    · exfalso
      have := hψi (Ioo_subset_Icc_self hv₁) ⟨le_rfl, zero_le_one⟩
        (by rw [hψ₁, ← h0, zero_mul, hψ.zero])
      exact hv₁.1.ne' this
    · exact h
  have hv : v₁ ≠ v₂ := by
    rintro rfl
    apply hne
    rw [← hφ₁, ← hφ₂, mul_left_cancel₀ hTpos.ne' (hψ₁.symm.trans hψ₂)]
  refine ⟨Lib.N29_5.logit v₁, Lib.N29_5.logit v₂, ?_, hq₁, ?_, h0, ?_⟩
  · intro h
    apply hv
    have := congrArg Lib.N29_5.logistic h
    rwa [Lib.N29_5.logistic_logit hv₁, Lib.N29_5.logistic_logit hv₂] at this
  · exact OnePoint.coe_injective (hq₁.symm.trans hq₂)
  · intro u hu
    have hlu := Lib.N29_5.logistic_mem u
    have key2 : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ w : ℝ, ψ v = T * w → w ∈ Icc (0 : ℝ) 1 →
        u ≤ Lib.N29_5.logit v → ψ (Lib.N29_5.logistic u) ≤ T := by
      intro v hv w hw hw1 huv
      have hle : Lib.N29_5.logistic u ≤ v := by
        rw [← Lib.N29_5.logistic_logit hv]
        exact Lib.N29_5.strictMono_logistic.monotone huv
      calc ψ (Lib.N29_5.logistic u) ≤ ψ v :=
            hψ.mono (Ioo_subset_Icc_self hlu) (Ioo_subset_Icc_self hv) hle
        _ = T * w := hw
        _ ≤ T := by nlinarith [mul_nonneg hT.1 (sub_nonneg.2 hw1.2)]
    have hb : ψ (Lib.N29_5.logistic u) ≤ T := by
      rcases le_max_iff.1 hu with h | h
      · exact key2 v₁ hv₁ u₁ hψ₁ hu₁ h
      · exact key2 v₂ hv₂ u₂ hψ₂ hu₂ h
    rw [htr]
    refine ⟨ψ (Lib.N29_5.logistic u), ⟨(hψ.maps (Ioo_subset_Icc_self hlu)).1, hb⟩, ?_⟩
    rw [hψr _ (Ioo_subset_Icc_self hlu), Lib.N77_4.proj_mem a.pos hlu, Lib.N29_5.logit_logistic]

/-- On the side of the second curve: until its first visit of the image `q` of a time `sp` of its lift, the
second curve only visits `0` and the images of the lift before `sp`. -/
theorem pc_second_side {b : Passage} {B : Curve} (hB : b.lifts B) {sp : ℝ} {q : Sph}
    (hq : q = pt (Complex.exp (b.pos sp))) :
    ∀ y ∈ (B.through {q}).trace, y = pt 0 ∨ ∃ s ≤ sp, y = pt (Complex.exp (b.pos s)) := by
  obtain ⟨hbl, hBe⟩ := hB
  obtain ⟨ψ, hψ, hψi, hψr⟩ :=
    Lib.N77_4.run_proj hbl (hBe.symm.trans (Lib.N77_4.map_expPacked hbl))
  have hlp := Lib.N29_5.logistic_mem sp
  have hlp' := Ioo_subset_Icc_self hlp
  have hrun : B.run (ψ (Lib.N29_5.logistic sp)) = q := by
    rw [hψr _ hlp', Lib.N77_4.proj_mem b.pos hlp, Lib.N29_5.logit_logistic, hq]
  intro y hy
  obtain ⟨r, hr, rfl⟩ := pc_through_sub B q (hψ.maps hlp') hrun hy
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans (hψ.maps hlp').2⟩
  obtain ⟨v, hv, rfl⟩ := hψ.surj hr1
  -- the time of the lift is not after `sp`
  have hvle : v ≤ Lib.N29_5.logistic sp := by
    by_contra h0
    have h := not_le.1 h0
    have h1 := hψ.mono hlp' hv h.le
    have h2 : ψ v = ψ (Lib.N29_5.logistic sp) := le_antisymm hr.2 h1
    exact h.ne' (hψi hv hlp' h2)
  rw [hψr v hv]
  rcases Lib.N77_4.icc_cases hv with rfl | rfl | hv'
  · exact Or.inl (Lib.N77_4.proj_zero b.pos)
  · exact absurd hvle (not_le.2 hlp.2)
  · refine Or.inr ⟨Lib.N29_5.logit v, ?_, Lib.N77_4.proj_mem b.pos hv'⟩
    have h3 : Lib.N29_5.logistic (Lib.N29_5.logit v) ≤ Lib.N29_5.logistic sp := by
      rwa [Lib.N29_5.logistic_logit hv']
    exact Lib.N29_5.strictMono_logistic.le_iff_le.1 h3

theorem pinch_confines (x : DirectedPair) (a b : Passage) (hab : orderedLifts a b x) (c : Curve) (T : ℝ)
    (hT : T ∈ Icc (0 : ℝ) 1) (hc : c = x.1.part 0 T) (q : Sph) (hq0 : q ≠ pt 0) (m₁ m₂ : ℝ)
    (hm₁ : m₁ ∈ Icc (0 : ℝ) 1) (hm₂ : m₂ ∈ Icc (0 : ℝ) 1) (hne : m₁ ≠ m₂) (e₁ : c.run m₁ = q)
    (e₂ : c.run m₂ = q) :
    (x.2.through {q}).trace ∩ connectedComponentIn c.traceᶜ pole = ∅ := by
  by_cases hpole : pole ∈ c.trace
  · rw [connectedComponentIn_eq_empty (by simpa using hpole), inter_empty]
  obtain ⟨hal, hbl, hP, hA, hab', hba'⟩ := pc_stack hab
  obtain ⟨s₁, s₂, hs, hq, he, h0, hK⟩ :=
    pc_lift_times hab.1 hT hc hq0 hm₁ hm₂ hne e₁ e₂ hpole
  obtain ⟨x0, w0, hx0, hw0, hz, hze⟩ := pc_exists_pin hal hP hA hs he
  have hpa := Lib.N77_4.proper_of_line hal
  have hpb := Lib.N77_4.proper_of_line hbl
  obtain ⟨sp, hsp⟩ : a.pos x0 ∈ range b.pos :=
    pc_mem_middle hpa hpb hab' hba' ⟨x0, rfl⟩ ⟨w0, hz.symm⟩
  have hqsp : q = pt (Complex.exp (b.pos sp)) := by rw [hsp, hze, hq]
  ext y
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hy hyc
  rcases pc_second_side hab.2.1 hqsp y hy with rfl | ⟨s, hs', rfl⟩
  · exact (connectedComponentIn_subset _ _ hyc) h0
  · exact pc_core hal hP hpb hab' hba' hz hsp h0
      (fun u hu => hK u (hu.trans hx0)) (fun u hu => hK u (hu.trans hw0)) hs' hyc

end IGBlueprint.Lib.N78_MxpB
