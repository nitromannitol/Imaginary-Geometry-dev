import IGBlueprint.Lib.N13_4FinMid

/-!
# Node 13.4: the limit of the laws of the middle pieces

`mid_lim`: a word has on each side one mark that tends to the origin, marks that converge to distinct points of the
side, and one mark that tends to infinity. Its chordal law converges to the law of the word with the first mark at
the origin and without the last one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N8_2Fin (U)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The positions with the last mark moved to the distance `X`. -/
def cutX {q : Side → ℕ} (x : Arr fun s => q s + 2) (X : ℝ) : Arr fun s => q s + 2 := fun s =>
  Fin.snoc (α := fun _ => ℝ) (fun i : Fin (q s + 1) => x s i.castSucc) (s.sign * X)

section
variable {q : Side → ℕ} {x : Arr fun s => q s + 2} {X : ℝ}

theorem cutX_last (s : Side) : cutX x X s (Fin.last _) = s.sign * X := Fin.snoc_last (α := fun _ => ℝ) _ _
theorem cutX_cast (s : Side) (i : Fin (q s + 1)) : cutX x X s i.castSucc = x s i.castSucc :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem abs_sm (s : Side) {X : ℝ} (hX : 0 < X) : |s.sign * X| = X := by
  rw [N13_1Fin.abs_sign_mul, abs_of_pos hX]

theorem str_cutX (hx : (∀ s (i : Fin (q s + 1)), x s i.castSucc ∈ s.ray ∨ x s i.castSucc = 0) ∧
    ∀ s, StrictMono fun i : Fin (q s + 1) => |x s i.castSucc|)
    (hX : 0 < X) (h : ∀ s (i : Fin (q s + 1)), |x s i.castSucc| < X) : Str (cutX x X) where
  ray s i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [cutX_last]
      left
      show 0 < s.sign * (s.sign * X)
      have h1 : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
      rw [← mul_assoc, h1, one_mul]; exact hX
    · rw [cutX_cast]; exact hx.1 s i
  mono s := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h'; exact absurd h' (lt_irrefl _)
    · intro h'; exact absurd h' (not_lt.2 (Fin.le_last _))
    · intro _
      show |cutX x X s i.castSucc| < |cutX x X s (Fin.last _)|
      rw [cutX_last, cutX_cast, abs_sm s hX]; exact h s i
    · intro h'
      show |cutX x X s i.castSucc| < |cutX x X s j.castSucc|
      rw [cutX_cast, cutX_cast]
      exact hx.2 s (by simpa using h')

end

/-- The limit positions. -/
def limX (S : Shp) (X : ℝ) : Arr fun s => S.n s + 2 := fun s =>
  Fin.snoc (α := fun _ => ℝ) (S.posn s) (s.sign * X)

theorem limX_last (S : Shp) (X : ℝ) (s : Side) : limX S X s (Fin.last _) = s.sign * X :=
  Fin.snoc_last (α := fun _ => ℝ) _ _
theorem limX_cast (S : Shp) (X : ℝ) (s : Side) (i : Fin (S.n s + 1)) : limX S X s i.castSucc = S.posn s i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem limX_cut (S : Shp) (X : ℝ) : cutX (limX S X) X = limX S X := funext fun s => funext fun i => by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [cutX_last, limX_last]
  · rw [cutX_cast]

theorem str_limX {S : Shp} {X : ℝ} (hX : 0 < X) (h : ∀ s j, |S.posn s j| < X) : Str (limX S X) := by
  rw [← limX_cut]
  refine str_cutX ⟨fun s i => ?_, fun s => ?_⟩ hX fun s i => ?_
  · rw [limX_cast]
    refine Fin.cases (.inr rfl) (fun i => .inl ?_) i
    exact S.mem s i
  · simp only [limX_cast]; exact posn_strict S s
  · rw [limX_cast]; exact h s i

/-- The bound of the partial sums. -/
def bdV {S : Shp} (β : Vals S) : ℝ := ∑ i, |β .left i| + ∑ i, |β .right i|

theorem le_bdV {S : Shp} (β : Vals S) (s : Side) (j : Fin (S.n s + 1)) : |β s j| ≤ bdV β := by
  have h : ∀ s, 0 ≤ ∑ i, |β s i| := fun s => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 := Finset.single_le_sum (f := fun i => |β s i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hl := h .left
  have hr := h .right
  unfold bdV
  cases s
  · exact h1.trans (by linarith)
  · exact h1.trans (by linarith)

/-- **The laws of the middle pieces converge.** -/
theorem mid_lim {k : ℝ} (hk : ordinary k) {S : Shp} {β : Vals S} (hβ : ∀ s j, avoid k ≤ β s j)
    {x : ℕ → Arr fun s => S.n s + 2} (hx : ∀ n, Str (x n))
    (h0 : ∀ s (i : Fin (S.n s + 1)), Tendsto (fun n => x n s i.castSucc) atTop (𝓝 (S.posn s i)))
    (hl : ∀ s, Tendsto (fun n => |x n s (Fin.last _)|) atTop atTop) {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞}
    (T : N10_3Fin.Test Φ M) :
    Tendsto (fun n => ∫⁻ c, Φ c ∂chordal k (wdA (x n) (jw (bV β fun _ => 0)))) atTop
      (𝓝 (∫⁻ c, Φ c ∂chordal k (S.word β))) := by
  have hz : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have hB0 : 0 ≤ bdV β := (abs_nonneg _).trans (le_bdV β .left 0)
  have hleg : (S.word β).legal := S.legal fun s j => (avoid_gt' hk).trans_le (hβ s j)
  have hP : IsProbabilityMeasure (chordal k (S.word β)) := StageLaw.isProbabilityMeasure_chordal hk.1 hleg.1
  -- the values of the partial sums
  have v0 : ∀ e : Side → ℝ, (∀ s, e s = 0 ∨ ∃ i, e s = β s i) → ∀ s j, avoid k ≤ bV β e s j ∧ |bV β e s j| ≤ bdV β := by
    intro e he s j
    have h1 : bV β e s j = 0 ∨ ∃ i, bV β e s j = β s i := by
      rcases bV_val (β := β) (e := e) s j with h | h | h
      · exact .inl h
      · exact .inr h
      · rw [h]; exact he s
    rcases h1 with h | ⟨i, h⟩
    · rw [h, abs_zero]; exact ⟨hz, hB0⟩
    · rw [h]; exact ⟨hβ s i, le_bdV β s i⟩
  have vV := v0 (fun _ => 0) fun _ => .inl rfl
  have vM := v0 (fun s => β s 0) fun s => .inr ⟨0, rfl⟩
  have vU : ∀ s j, avoid k ≤ bU β s j := fun s j => by
    refine Fin.cases hz (fun j => ?_) j
    exact hβ s 0
  have z1 : ∀ e s, bV β e s 0 = 0 := fun e s => rfl
  have z2 : ∀ s, bU β s 0 = 0 := fun s => rfl
  refine approx_tendsto (((lintegral_mono T.bdd).trans_lt (by
    rw [lintegral_const, measure_univ, mul_one]; exact T.fin.lt_top)).ne) fun ε hε hεt => ?_
  -- the far marks
  set mV : ℝ := ∑ i, |jmp (bV β (fun _ => 0) .left) i| + ∑ i, |jmp (bV β (fun _ => 0) .right) i| with hmV
  set mM : ℝ := ∑ i, |jmp (bV β (fun s => β s 0) .left) i| + ∑ i, |jmp (bV β (fun s => β s 0) .right) i| with hmM
  set mS : ℝ := N6_1.absMass (S.word β).left + N6_1.absMass (S.word β).right with hmS
  have n1 : 0 ≤ mV := by positivity
  have n2 : 0 ≤ mM := by positivity
  have n3 : 0 ≤ mS := add_nonneg (N6_1.absMass_nonneg _) (N6_1.absMass_nonneg _)
  have eA : ∀ (y : Arr fun s => S.n s + 2) (e : Side → ℝ), N6_1.absMass (wdA y (jw (bV β e))).left +
      N6_1.absMass (wdA y (jw (bV β e))).right = ∑ i, |jmp (bV β e .left) i| + ∑ i, |jmp (bV β e .right) i| := fun y e =>
    congrArg₂ (· + ·) (absMass_ofFn _ _) (absMass_ofFn _ _)
  obtain ⟨X₀, hX₀, hfar⟩ := N10_3Fin.far_close hk T (avoid_gt' hk) hB0 (S := mV + mM + mS) hε
  obtain ⟨X, hX1, hX2⟩ : ∃ X, X₀ ≤ X ∧ ∀ s j, |S.posn s j| + 1 ≤ X := by
    refine ⟨X₀ + ∑ j, (|S.posn .left j| + 1) + ∑ j, (|S.posn .right j| + 1), ?_, fun s j => ?_⟩
    · have a1 : 0 ≤ ∑ j, (|S.posn .left j| + 1) := Finset.sum_nonneg fun _ _ => by positivity
      have a2 : 0 ≤ ∑ j, (|S.posn .right j| + 1) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · have a1 : 0 ≤ ∑ j, (|S.posn .left j| + 1) := Finset.sum_nonneg fun _ _ => by positivity
      have a2 : 0 ≤ ∑ j, (|S.posn .right j| + 1) := Finset.sum_nonneg fun _ _ => by positivity
      have a3 := Finset.single_le_sum (f := fun j => |S.posn s j| + 1) (fun _ _ => by positivity) (Finset.mem_univ j)
      cases s
      · exact a3.trans (by linarith)
      · exact a3.trans (by linarith)
  have hX : 0 < X := hX₀.trans_le hX1
  have strL : Str (limX S X) := str_limX hX fun s j => by linarith [hX2 s j]
  -- the marks are eventually below `X`
  have hside : ∀ P : Side → Prop, P .left → P .right → ∀ s, P s := fun P a b s => by cases s <;> assumption
  have ev : ∀ᶠ n in atTop, ∀ s (i : Fin (S.n s + 1)), |x n s i.castSucc| < X := by
    have h1 : ∀ s, ∀ᶠ n in atTop, ∀ i : Fin (S.n s + 1), |x n s i.castSucc| < X := fun s =>
      eventually_all.2 fun i => (h0 s i).abs.eventually (gt_mem_nhds (by linarith [hX2 s i]))
    filter_upwards [h1 .left, h1 .right] with n a b
    exact hside _ a b
  have strX : ∀ n, (∀ s (i : Fin (S.n s + 1)), |x n s i.castSucc| < X) → Str (cutX (x n) X) := fun n h =>
    str_cutX ⟨fun s i => (hx n).ray s _, fun s => (hx n).mono s |>.comp fun i j h => by simpa using h⟩ hX h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  have str1 := fun n => strX (n + N) (hN _ (Nat.le_add_left _ _))
  -- convergence of the marks
  have lz : ∀ s i, Tendsto (fun n => cutX (x n) X s i) atTop (𝓝 (limX S X s i)) := fun s i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [cutX_last, limX_last]; exact tendsto_const_nhds
    · simp only [cutX_cast, limX_cast]; exact h0 s i
  have hne : ∀ {y : Arr fun s => S.n s + 2}, Str y → ∀ s i,
      jmp (bU β s) i ≠ jmp (bV β (fun s => β s 0) s) i → y s i ≠ 0 := by
    intro y hy s i
    refine Fin.cases (fun h => absurd ((jU_zero s).trans (jV_zero s).symm) h) (fun i _ h => ?_) i
    have h1 := hy.mono s (Fin.succ_pos i)
    simp only [h, abs_zero] at h1
    exact absurd h1 (not_lt.2 (abs_nonneg _))
  have hstat : ∀ {y : Arr fun s => S.n s + 2}, Str y → ∀ s,
      Stat (y s) (jw (bU β) s) (jw (bV β fun s => β s 0) s) := fun hy =>
    stat_jw hy (fun _ => rfl) (fun s => by
      show β s 0 = Fin.snoc (α := fun _ => ℝ) (β s) (β s 0) (Fin.last _)
      rw [Fin.snoc_last]) (hne hy)
  -- the words with one mark
  have hUl : ∀ g : Curve → ℝ, LipT g → Tendsto (fun n => ∫ c, g c ∂chordal k (wdA (cutX (x (n + N)) X) (jw (bU β))))
      atTop (𝓝 (∫ c, g c ∂chordal k (wdA (limX S X) (jw (bU β))))) := by
    intro g hg
    have q1 := fun n => (av_jw (str1 n) z2 vU).prob hk
    have q2 := (av_jw strL z2 vU).prob hk
    refine lip_of_test (fun Ψ M' T' => ?_) hg
    have h1 := (N10_3Fin.cont_V hk ((avoid_gt' hk).trans_le (hβ .left 0)) ((avoid_gt' hk).trans_le (hβ .right 0)) T')
      (|limX S X .left 0|, |limX S X .right 0|) ⟨abs_nonneg _, abs_nonneg _⟩
    have h2 : Tendsto (fun n => (|cutX (x (n + N)) X .left 0|, |cutX (x (n + N)) X .right 0|)) atTop
        (𝓝[N10_3Fin.Qd] (|limX S X .left 0|, |limX S X .right 0|)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((lz .left 0).comp (tendsto_add_atTop_nat N)).abs).prodMk_nhds
        ((lz .right 0).comp (tendsto_add_atTop_nat N)).abs, .of_forall fun n => ⟨abs_nonneg _, abs_nonneg _⟩⟩
    have h3 := h1.tendsto.comp h2
    simp only [law_U hk strL, fun n => law_U (β := β) hk (str1 n)]
    exact h3
  -- the words with the last mark at the distance `X`
  have hmid : Tendsto (fun n => ∫⁻ c, Φ c ∂chordal k (wdA (cutX (x n) X) (jw (bV β fun s => β s 0)))) atTop
      (𝓝 (∫⁻ c, Φ c ∂chordal k (wdA (limX S X) (jw (bV β fun s => β s 0))))) := by
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    have q1 := fun n => (av_jw (str1 n) (z1 _) fun s j => (vM s j).1).prob hk
    have q2 := (av_jw strL (z1 _) fun s j => (vM s j).1).prob hk
    simp only [test_real T]
    refine ENNReal.tendsto_ofReal ?_
    exact transfer hk (fun n => (str1 n).pls) strL.pls (fun s i => (lz s i).comp (tendsto_add_atTop_nat N))
      (fun n => hstat (str1 n)) (hstat strL) (fun n => av_jw (str1 n) z2 vU)
      (fun n => av_jw (str1 n) (z1 _) fun s j => (vM s j).1) (av_jw strL z2 vU)
      (av_jw strL (z1 _) fun s j => (vM s j).1) hUl
      (continuous_iff_continuousAt.2 fun c => (ENNReal.continuousAt_toReal
        ((T.bdd c).trans_lt T.fin.lt_top).ne).comp T.cont.continuousAt)
      (C := M.toReal) fun c => by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_mono T.fin (T.bdd c)
  -- the comparisons
  have bS : N10_3Fin.Bdd (avoid k) (bdV β) (S.word β) := ⟨hleg, fun s r hr => by
    obtain ⟨j, hj⟩ := S.cum_val β s hr; rw [hj]; exact hβ s j, fun s r hr => by
    obtain ⟨j, hj⟩ := S.cum_val β s hr; rw [hj]; exact le_bdV β s j⟩
  have bL := bdd_jw hk strL (z1 fun s => β s 0) (fun s j => (vM s j).1) fun s j => (vM s j).2
  have cS : ∀ s r, 0 ≤ r → r < X₀ → (S.word β).cum s r = (wdA (limX S X) (jw (bV β fun s => β s 0))).cum s r := by
    intro s r hr hrX
    rw [S.cum_eq β s hr, cum_split]
    have a1 : limX S X s 0 = 0 := limX_cast S X s 0
    have a2 : ∀ i : Fin (S.n s), limX S X s i.castSucc.succ = S.x s i := fun i => limX_cast S X s i.succ
    rw [a1, abs_zero, ite_eq_left hr, limX_last, abs_sm s hX, ite_eq_right (not_le.2 (hrX.trans_le hX1)), add_zero]
    simp only [a2]
  have mt : ∀ w v : Word, N6_1.massTot w v =
      N6_1.absMass w.left + N6_1.absMass w.right + (N6_1.absMass v.left + N6_1.absMass v.right) := fun w v => by
    unfold N6_1.massTot; ring
  refine ⟨_, _, hmid, ?_, ?_, ?_⟩
  · exact hfar bS bL (by rw [mt, eA]; linarith) le_rfl cS
  · exact hfar bL bS (by rw [mt, eA]; linarith) le_rfl fun s r h h' => (cS s r h h').symm
  · have ev2 : ∀ᶠ n in atTop, ∀ s, X₀ ≤ |x n s (Fin.last _)| := by
      filter_upwards [(hl .left).eventually_ge_atTop X₀, (hl .right).eventually_ge_atTop X₀] with n a b
      exact hside _ a b
    filter_upwards [ev, ev2] with n h1 h2
    have b1 := bdd_jw hk (hx n) (z1 fun _ => 0) (fun s j => (vV s j).1) fun s j => (vV s j).2
    have b2 := bdd_jw hk (strX n h1) (z1 fun s => β s 0) (fun s j => (vM s j).1) fun s j => (vM s j).2
    have c1 : ∀ s r, 0 ≤ r → r < X₀ → (wdA (x n) (jw (bV β fun _ => 0))).cum s r =
        (wdA (cutX (x n) X) (jw (bV β fun s => β s 0))).cum s r := by
      intro s r hr hrX
      rw [cum_split, cum_split, cutX_last, abs_sm s hX, ite_eq_right (not_le.2 (hrX.trans_le hX1)),
        ite_eq_right (not_le.2 (hrX.trans_le (h2 s)))]
      have a1 : cutX (x n) X s 0 = x n s 0 := cutX_cast s 0
      have a2 : ∀ i : Fin (S.n s), cutX (x n) X s i.castSucc.succ = x n s i.castSucc.succ := fun i =>
        cutX_cast s i.succ
      rw [a1]
      simp only [a2]
    exact ⟨hfar b1 b2 (by rw [mt, eA, eA]; linarith) le_rfl c1,
      hfar b2 b1 (by rw [mt, eA, eA]; linarith) le_rfl fun s r h h' => (c1 s r h h').symm⟩

end IGBlueprint.Lib.N13_4Fin
