import IGBlueprint.Lib.N10_3FinFar
import IGBlueprint.Lib.N10_3FinCont
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Bands

/-!
# Node 10.3: sequences of words with one mark on each side

`exists_U`: the chord of a word with at most one mark on each side is the chord of a word `U l' r' y`, with
weights `0` in place of missing marks. `seq_lim`: along a subsequence the chords converge weakly to the
chord of such a word; marks that go to infinity get the weight `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin (U ordered_U legal_U)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k l r : ℝ} {Φ : Curve → ℝ≥0∞} {M : ℝ≥0∞}

/-- The limit words: weights `l` or `0` on the left, `r` or `0` on the right. -/
def Lim (l r : ℝ) (v : Word) : Prop :=
  ∃ (l' r' : ℝ) (y : ℝ × ℝ), (l' = l ∨ l' = 0) ∧ (r' = r ∨ r' = 0) ∧ y ∈ Qd ∧ v = U l' r' y

theorem wt_gt {a a' : ℝ} (ha : -2 < a) (h : a' = a ∨ a' = 0) : -2 < a' := by
  rcases h with rfl | rfl
  · exact ha
  · norm_num

theorem Lim.legal (hl : -2 < l) (hr : -2 < r) {v : Word} (h : Lim l r v) : v.legal := by
  obtain ⟨l', r', y, h1, h2, h3, rfl⟩ := h
  exact legal_U (wt_gt hl h1) (wt_gt hr h2) h3.1 h3.2

theorem bdd_U (hl : -2 < l) (hr : -2 < r) {l' r' : ℝ} {y : ℝ × ℝ} (h1 : l' = l ∨ l' = 0)
    (h2 : r' = r ∨ r' = 0) (hy : y ∈ Qd) : Bdd (min (min l r) 0) (|l| + |r|) (U l' r' y) := by
  have a1 := abs_nonneg l
  have a2 := abs_nonneg r
  have m1 : min (min l r) 0 ≤ l := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min l r) 0 ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min l r) 0 ≤ 0 := min_le_right _ _
  refine ⟨legal_U (wt_gt hl h1) (wt_gt hr h2) hy.1 hy.2, fun σ z _ => ?_, fun σ z _ => ?_⟩
  · rw [cum_U hy.1 hy.2]
    cases σ
    · rcases h1 with rfl | rfl <;> simp only <;> split_ifs <;> linarith
    · rcases h2 with rfl | rfl <;> simp only <;> split_ifs <;> linarith
  · rw [cum_U hy.1 hy.2]
    cases σ
    · rcases h1 with rfl | rfl <;> simp only <;> split_ifs <;> (try simp only [abs_zero]) <;> linarith
    · rcases h2 with rfl | rfl <;> simp only <;> split_ifs <;> (try simp only [abs_zero]) <;> linarith

theorem mass_le {l₁ r₁ l₂ r₂ : ℝ} {y y' : ℝ × ℝ} (h1 : l₁ = l ∨ l₁ = 0) (h2 : r₁ = r ∨ r₁ = 0)
    (h3 : l₂ = l ∨ l₂ = 0) (h4 : r₂ = r ∨ r₂ = 0) :
    N6_1.massTot (U l₁ r₁ y) (U l₂ r₂ y') ≤ 2 * (|l| + |r|) := by
  have e : N6_1.massTot (U l₁ r₁ y) (U l₂ r₂ y') = |l₁| + |r₁| + |l₂| + |r₂| := by
    simp [N6_1.massTot, N8_2Fin.absMass_eq, U]
  have key : ∀ {a a' : ℝ}, (a' = a ∨ a' = 0) → |a'| ≤ |a| := by
    rintro a a' (rfl | rfl)
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  rw [e]
  linarith [key h1, key h2, key h3, key h4]

/-- **Words with at most one mark on each side.** -/
theorem exists_U {w : Word} (hk : 0 < k) (hw : w.single l r) : ∃ (l' r' : ℝ) (y : ℝ × ℝ),
    (l' = l ∨ l' = 0) ∧ (r' = r ∨ r' = 0) ∧ y ∈ Qd ∧ chordal k w = chordal k (U l' r' y) ∧
      ∀ s z, 0 ≤ z → w.cum s z = (U l' r' y).cum s z := by
  obtain ⟨ho, hL, hR⟩ := hw
  obtain ⟨⟨-, o2⟩, -, o4⟩ := (N7_1K.ordered_iff w).1 ho
  have hL' : ∃ (l' a : ℝ), (l' = l ∨ l' = 0) ∧ 0 ≤ a ∧
      ∀ z, 0 ≤ z → w.cum .left z = if a ≤ z then l' else 0 := by
    rcases hL with h | ⟨x, h⟩
    · refine ⟨0, 0, Or.inr rfl, le_rfl, fun z _ => ?_⟩
      have : w.atSide .left = [] := h
      unfold Word.cum
      rw [this]
      simp
    · refine ⟨l, -x, Or.inl rfl, ?_, fun z _ => ?_⟩
      · have := o2 (x, l) (by rw [h]; simp)
        exact neg_nonneg.2 this
      · have hx : x ≤ 0 := o2 (x, l) (by rw [h]; simp)
        have h1 : w.atSide .left = [(x, l)] := h
        unfold Word.cum
        rw [h1]
        change (∑ i : Fin 1, if |([(x, l)].get i).1| ≤ z then ([(x, l)].get i).2 else 0) = _
        rw [Fin.sum_univ_one]
        show (if |x| ≤ z then l else 0) = _
        rw [abs_of_nonpos hx]
  have hR' : ∃ (r' b : ℝ), (r' = r ∨ r' = 0) ∧ 0 ≤ b ∧
      ∀ z, 0 ≤ z → w.cum .right z = if b ≤ z then r' else 0 := by
    rcases hR with h | ⟨x, h⟩
    · refine ⟨0, 0, Or.inr rfl, le_rfl, fun z _ => ?_⟩
      have : w.atSide .right = [] := h
      unfold Word.cum
      rw [this]
      simp
    · have hx : 0 ≤ x := o4 (x, r) (by rw [h]; simp)
      refine ⟨r, x, Or.inl rfl, hx, fun z _ => ?_⟩
      have h1 : w.atSide .right = [(x, r)] := h
      unfold Word.cum
      rw [h1]
      change (∑ i : Fin 1, if |([(x, r)].get i).1| ≤ z then ([(x, r)].get i).2 else 0) = _
      rw [Fin.sum_univ_one]
      show (if |x| ≤ z then r else 0) = _
      rw [abs_of_nonneg hx]
  obtain ⟨l', a, h1, ha, h2⟩ := hL'
  obtain ⟨r', b, h3, hb, h4⟩ := hR'
  have hc : ∀ s z, 0 ≤ z → w.cum s z = (U l' r' (a, b)).cum s z := fun s z hz => by
    rw [cum_U ha hb]
    cases s
    · exact h2 z hz
    · exact h4 z hz
  exact ⟨l', r', (a, b), h1, h3, ⟨ha, hb⟩, N14_1.chordal_eq_of_cum hk ho (ordered_U ha hb) hc, hc⟩

/-- **Sequences of starting points.** -/
theorem seq_U (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {l' r' : ℝ} (hl' : l' = l ∨ l' = 0)
    (hr' : r' = r ∨ r' = 0) {y : ℕ → ℝ × ℝ} (hy : ∀ n, y n ∈ Qd) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (l₁ r₁ : ℝ) (q : ℝ × ℝ), (l₁ = l' ∨ l₁ = 0) ∧ (r₁ = r' ∨ r₁ = 0) ∧
      q ∈ Qd ∧ ∀ (Φ : Curve → ℝ≥0∞) (M : ℝ≥0∞), Test Φ M →
        Tendsto (fun n => V k l' r' Φ (y (φ n))) atTop (𝓝 (V k l₁ r₁ Φ q)) := by
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq
    (fun n => (ENNReal.ofReal (y n).1, ENNReal.ofReal (y n).2))
  have hx1 : Tendsto (fun n => ENNReal.ofReal (y (φ n)).1) atTop (𝓝 x.1) := (continuous_fst.tendsto _).comp hx
  have hx2 : Tendsto (fun n => ENNReal.ofReal (y (φ n)).2) atTop (𝓝 x.2) := (continuous_snd.tendsto _).comp hx
  -- one coordinate
  have key : ∀ (u : ℕ → ℝ) (x : ℝ≥0∞), (∀ n, 0 ≤ u n) → Tendsto (fun n => ENNReal.ofReal (u n)) atTop (𝓝 x) →
      Tendsto (fun n => if x = ⊤ then 0 else u n) atTop (𝓝 x.toReal) ∧
        Tendsto (fun n => if x = ⊤ then u n else (n : ℝ)) atTop atTop := fun u x hu h => by
    by_cases hx : x = ⊤
    · subst hx
      simp only [ite_true, ENNReal.toReal_top]
      refine ⟨tendsto_const_nhds, tendsto_atTop.2 fun b => ?_⟩
      filter_upwards [(ENNReal.tendsto_nhds_top_iff_nnreal.1 h) b.toNNReal] with n hn
      have h1 := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hn
      exact (Real.le_coe_toNNReal b).trans h1.le
    · simp only [hx, ite_false]
      refine ⟨?_, tendsto_natCast_atTop_atTop⟩
      have := (ENNReal.tendsto_toReal hx).comp h
      exact this.congr fun n => ENNReal.toReal_ofReal (hu n)
  obtain ⟨a1, a2⟩ := key (fun n => (y (φ n)).1) x.1 (fun n => (hy _).1) hx1
  obtain ⟨b1, b2⟩ := key (fun n => (y (φ n)).2) x.2 (fun n => (hy _).2) hx2
  set l₁ : ℝ := if x.1 = ⊤ then 0 else l' with hl₁
  set r₁ : ℝ := if x.2 = ⊤ then 0 else r' with hr₁
  have c1 : l₁ = l' ∨ l₁ = 0 := by rw [hl₁]; split_ifs <;> simp
  have c2 : r₁ = r' ∨ r₁ = 0 := by rw [hr₁]; split_ifs <;> simp
  have c1' : l₁ = l ∨ l₁ = 0 := by rcases c1 with h | h <;> rw [h] <;> simp [hl']
  have c2' : r₁ = r ∨ r₁ = 0 := by rcases c2 with h | h <;> rw [h] <;> simp [hr']
  set p : ℕ → ℝ × ℝ := fun n =>
    (if x.1 = ⊤ then 0 else (y (φ n)).1, if x.2 = ⊤ then 0 else (y (φ n)).2) with hp
  have hpQ : ∀ n, p n ∈ Qd := fun n => by
    refine ⟨?_, ?_⟩
    · show 0 ≤ ite _ _ _; split_ifs
      · exact le_rfl
      · exact (hy _).1
    · show 0 ≤ ite _ _ _; split_ifs
      · exact le_rfl
      · exact (hy _).2
  have hqQ : (x.1.toReal, x.2.toReal) ∈ Qd := ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
  have hpt : Tendsto p atTop (𝓝 (x.1.toReal, x.2.toReal)) := a1.prodMk_nhds b1
  refine ⟨φ, hφ, l₁, r₁, (x.1.toReal, x.2.toReal), c1, c2, hqQ, fun Φ M T => ?_⟩
  have d1 : Tendsto (fun n => V k l₁ r₁ Φ (p n)) atTop (𝓝 (V k l₁ r₁ Φ (x.1.toReal, x.2.toReal))) :=
    ((cont_V hk (wt_gt hl c1') (wt_gt hr c2') T) _ hqQ).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hpt, .of_forall hpQ⟩)
  have hX := tendsto_inf_atTop _ a2 b2
  have hfin : V k l₁ r₁ Φ (x.1.toReal, x.2.toReal) ≠ ⊤ :=
    ne_top_of_le_ne_top T.fin (V_le hk hqQ.1 hqQ.2 T.bdd)
  refine (ENNReal.tendsto_nhds hfin).2 fun ε hε => ?_
  have hε2 := ENNReal.half_pos hε.ne'
  have hr₀ : -2 < min (min l r) 0 := lt_min (lt_min hl hr) (by norm_num)
  obtain ⟨X₀, -, hfar⟩ := far_close (S := 2 * (|l| + |r|)) hk T hr₀
    (B := |l| + |r|) (by positivity) hε2
  filter_upwards [(ENNReal.tendsto_nhds hfin).1 d1 _ hε2, hX.eventually_ge_atTop X₀] with n h1 h2
  have hcum : ∀ s q, 0 ≤ q → q < min (if x.1 = ⊤ then (y (φ n)).1 else (n : ℝ))
      (if x.2 = ⊤ then (y (φ n)).2 else (n : ℝ)) →
      (U l' r' (y (φ n))).cum s q = (U l₁ r₁ (p n)).cum s q := fun s q hq0 hq => by
    rw [cum_U (hy _).1 (hy _).2, cum_U (hpQ n).1 (hpQ n).2]
    cases s
    · have h3 := hq.trans_le (min_le_left _ _)
      by_cases hx' : x.1 = ⊤
      · rw [ite_eq_left hx'] at h3
        simp only [hl₁, hp, ite_eq_left hx', ite_self]
        exact ite_eq_right (not_le.2 h3)
      · simp only [hl₁, hp, ite_eq_right hx']
    · have h3 := hq.trans_le (min_le_right _ _)
      by_cases hx' : x.2 = ⊤
      · rw [ite_eq_left hx'] at h3
        simp only [hr₁, hp, ite_eq_left hx', ite_self]
        exact ite_eq_right (not_le.2 h3)
      · simp only [hr₁, hp, ite_eq_right hx']
  have w1 := bdd_U hl hr hl' hr' (hy (φ n))
  have w2 := bdd_U hl hr c1' c2' (hpQ n)
  have e1 := hfar w1 w2 (mass_le hl' hr' c1' c2') h2 hcum
  have e2 := hfar w2 w1 (mass_le c1' c2' hl' hr') h2 fun s q a b => (hcum s q a b).symm
  have e3 : V k l₁ r₁ Φ (x.1.toReal, x.2.toReal) ≤ V k l₁ r₁ Φ (p n) + ε / 2 := tsub_le_iff_right.1 h1.1
  constructor
  · refine tsub_le_iff_right.2 (e3.trans ((add_le_add e2 le_rfl).trans ?_))
    rw [add_assoc, ENNReal.add_halves]
    exact le_rfl
  · refine e1.trans ((add_le_add h1.2 le_rfl).trans ?_)
    rw [add_assoc, ENNReal.add_halves]

end IGBlueprint.Lib.N10_3Fin
