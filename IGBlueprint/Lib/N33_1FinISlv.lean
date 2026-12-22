import IGBlueprint.Lib.N33_1FinISol

/-!
# Node 33.1: the radial path of a chord solves the radial equation (assembly)

`rad_solves`: the marks in cut order, the threshold at the tip and the equation of the driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open IGBlueprint.Lib.N6_3 (seeded)
open scoped NNReal ENNReal Real Interval Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {a : Drive} {b : ℝ≥0 → ℝ} {u : ℂ} {τ : ℝ}

/-! ### Cuts of a word -/

theorem cut_len (r : Radial) (c : CircleWord) (t : ℝ≥0) : (r.atCut c t).data.length = c.data.length := by
  simp [Radial.atCut]

theorem cut_get (r : Radial) (c : CircleWord) (t : ℝ≥0) (i : (r.atCut c t).Idx) :
    (r.atCut c t).data.get i = (r.V i.val t, c.ρ (i.cast (cut_len r c t)), c.turns (i.cast (cut_len r c t))) :=
  (List.get_ofFn (fun i : c.Idx => (r.V i.val t, c.ρ i, c.turns i)) i).trans rfl

theorem cut_gap (r : Radial) (c : CircleWord) (t : ℝ≥0) (i : (r.atCut c t).Idx) :
    (r.atCut c t).gap i = r.gap c (i.cast (cut_len r c t)) t := by
  unfold CircleWord.gap CircleWord.v CircleWord.offset CircleWord.turns
  rw [cut_get]
  rfl

theorem cut_atGap (r : Radial) (c : CircleWord) (t : ℝ≥0) (x : ℝ) :
    (r.atCut c t).atGap x = ∑ i : c.Idx, if r.gap c i t = x then c.ρ i else 0 := by
  unfold CircleWord.atGap
  refine Fintype.sum_equiv (finCongr (cut_len r c t)) _ _ fun i => ?_
  rw [cut_gap]
  unfold CircleWord.ρ
  rw [cut_get]
  rfl

theorem cut_ordered {r : Radial} {c : CircleWord} {t : ℝ≥0}
    (h1 : ∀ i j : c.Idx, i ≤ j → r.gap c i t ≤ r.gap c j t) (h2 : ∀ i, r.gap c i t ∈ Icc 0 (2 * π)) :
    (r.atCut c t).ordered :=
  ⟨fun i j hij => by rw [cut_gap, cut_gap]; exact h1 _ _ hij, fun i => by rw [cut_gap]; exact h2 _⟩

/-! ### The indices of the radial path -/

theorem radV_right {nR nL i : ℕ} (hi : i < nR) (s : ℝ≥0) :
    radV a nR nL u i s = an a.realDriver (mrk a .right i) u (tm a.realDriver u s) := by
  unfold radV; rw [ite_eq_left hi]

theorem radV_mid {nR nL : ℕ} (s : ℝ≥0) : radV a nR nL u nR s = rTh a.realDriver u s := by
  unfold radV; rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]

theorem radV_left {nR nL j : ℕ} (hj : j < nL) (s : ℝ≥0) :
    radV a nR nL u (nR + nL - j) s = an a.realDriver (mrk a .left j) u (tm a.realDriver u s) + fullTurn := by
  unfold radV
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show nR + nL - (nR + nL - j) = j by omega]

theorem radV_out {nR nL i : ℕ} (hi : nR + 1 + nL ≤ i) : radV a nR nL u i = fun _ => 0 := by
  funext s
  unfold radV
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### The entries -/

/-- What is used about the chord. -/
structure Chord (K : ℝ) (w : Word) (a : Drive) (b : ℝ≥0 → ℝ) : Prop where
  path : InteractingSLE.IsIntegratedSLEPath K (seeded w).xL (seeded w).xR (seeded w).ρL (seeded w).ρR a.W
    (a.left (seeded w)) (a.right (seeded w)) b ⊤
  cont : ∀ s i, Continuous (a.V s i)

theorem Chord.cmrk (hc : Chord K w a b) (s : Side) (i : ℕ) : Continuous (mrk a s i) :=
  (hc.cont s i).comp continuous_real_toNNReal

theorem rad_entry (hc : Chord K w a b) (h : Blow a.realDriver u τ) (i : (w.circular K u).Idx) :
    Entry (rad a w u).W ((w.circular K u).v i) ((rad a w u).V i.val) ∧ (w.circular K u).offset i = 0 := by
  obtain ⟨j, hj, e⟩ | ⟨hj, e⟩ | ⟨j, hj, e⟩ := circ_cases w K u i
  · refine ⟨?_, by unfold CircleWord.offset CircleWord.turns; rw [e]; simp⟩
    have h1 := h.entry (mark_right hc.path j) (hc.cmrk .right j)
    have e0 : mrk a .right j 0 = (seeded w).xR j := by
      obtain ⟨-, -, h0, -⟩ := hc.path
      rw [← h0 j]; show a.V .right j (0 : ℝ).toNNReal = _; rw [Real.toNNReal_zero]; rfl
    unfold CircleWord.v
    rw [e, hj]
    show Entry (rW a.realDriver u) _ (radV a _ _ u j.val)
    rw [show radV a (seeded w).right.length (seeded w).left.length u j.val = _ from funext fun s => radV_right j.2 s]
    simpa only [e0, ite_false, add_zero] using h1
  · refine ⟨?_, by unfold CircleWord.offset CircleWord.turns; rw [e]; simp⟩
    unfold CircleWord.v
    rw [e, hj]
    show Entry (rW a.realDriver u) _ (radV a _ _ u _)
    rw [show radV a (seeded w).right.length (seeded w).left.length u (seeded w).right.length = _ from
      funext fun s => radV_mid s]
    exact h.entry_end
  · refine ⟨?_, by unfold CircleWord.offset CircleWord.turns; rw [e]; simp⟩
    have h1 := h.entry (mark_left hc.path j) (hc.cmrk .left j)
    have e0 : mrk a .left j 0 = (seeded w).xL j := by
      obtain ⟨-, h0, -⟩ := hc.path
      rw [← h0 j]; show a.V .left j (0 : ℝ).toNNReal = _; rw [Real.toNNReal_zero]; rfl
    unfold CircleWord.v
    rw [e, hj]
    show Entry (rW a.realDriver u) _ (radV a _ _ u _)
    rw [show radV a (seeded w).right.length (seeded w).left.length u _ = _ from funext fun s => radV_left j.2 s]
    simpa only [e0, ite_true] using h1

theorem rad_gap (hc : Chord K w a b) (h : Blow a.realDriver u τ) (i : (w.circular K u).Idx) :
    (rad a w u).gap (w.circular K u) i = fun s => (rad a w u).V i.val s - (rad a w u).W s := by
  funext s
  unfold Radial.gap
  rw [(rad_entry hc h i).2, add_zero]

/-- The argument grows with the real part of the point which is taken off. -/
theorem arg_sub_mono {z : ℂ} (hz : 0 < z.im) {x y : ℝ} (hxy : x ≤ y) : (z - x).arg ≤ (z - y).arg := by
  have h1 := half_gap_mem (z := z - x) (by simpa using hz) (y := y - x) (b := False)
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨h2, -, h3⟩ := h1 (fun _ => sub_pos.2 hlt) fun hf => hf.elim
    simp only [ite_false, add_zero] at h2
    have h4 := h3.trans_le h2
    have e : z - (x : ℂ) - ((y - x : ℝ) : ℂ) = z - y := by push_cast; ring
    rw [e] at h4
    linarith

theorem arg_sub_inj {z : ℂ} (hz : 0 < z.im) {y : ℝ} (h : (z - y).arg = z.arg) : y = 0 := by
  have hs := (sin_arg_sub hz y).1
  have h1 : z - y ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [h, sub_self, Real.sin_zero, eq_comm, div_eq_zero_iff, mul_eq_zero] at hs
  rcases hs with (h2 | h2) | h2
  · exact h2
  · exact absurd h2 hz.ne'
  · exact absurd h2 (mul_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h0))

/-- **The radial path of a chord solves the radial equation.** -/
theorem rad_solves (hc : Chord K w a b) (h : Blow a.realDriver u τ) (hK : 0 < K) :
    (rad a w u).solves K 0 (w.circular K u) fun t => (rad a w u).innovation (w.circular K u) K 0 t := by
  have hE := fun i => rad_entry hc h i
  have hG := fun i => rad_gap hc h i
  obtain ⟨-, -, -, -, -, -, hanti, hlw, hwr, hmono, -, -, -, -, -, -, -, hthr, -⟩ := hc.path
  set nR := (seeded w).right.length with hnR
  set nL := (seeded w).left.length with hnL
  refine ⟨⟨h.rW_cont, fun i => ?_, fun i hi => ?_, fun t ht => absurd ht (by simp [rad])⟩, fun t _ => ⟨?_, ?_, fun i => ⟨?_, ?_⟩, ?_⟩⟩
  · by_cases hi : i < (w.circular K u).data.length
    · exact (hE ⟨i, hi⟩).1.cont
    · have := circ_length w K u
      show Continuous (radV a _ _ u i)
      rw [radV_out (by omega)]
      exact continuous_const
  · rw [circ_length] at hi
    exact radV_out hi
  · -- the cut order
    have hz := h.im_pos t.coe_nonneg
    have ht0 := h.tm_nonneg t.coe_nonneg
    set r := tm a.realDriver u t
    set z := fwdMap a.realDriver r u
    have a4 : ∀ y : ℝ, 0 ≤ (z - y).arg ∧ (z - y).arg ≤ π := fun y =>
      ⟨Complex.arg_nonneg_iff.2 (by simpa using hz.le), Complex.arg_le_pi _⟩
    refine cut_ordered (fun i j hij => ?_) fun i => ?_
    · rw [hG, hG]
      refine sub_le_sub_right ?_ _
      have hij' : i.val ≤ j.val := hij
      obtain ⟨i', hi, -⟩ | ⟨hi, -⟩ | ⟨i', hi, -⟩ := circ_cases w K u i <;>
        obtain ⟨j', hj, -⟩ | ⟨hj, -⟩ | ⟨j', hj, -⟩ := circ_cases w K u j <;>
        rw [hi, hj] at hij' ⊢ <;> show radV a nR nL u _ t ≤ radV a nR nL u _ t
      · rw [radV_right i'.2, radV_right j'.2]
        have := arg_sub_mono hz (sub_le_sub_right (hmono r.toNNReal ENNReal.coe_lt_top (show i' ≤ j' from hij')) (a.W r.toNNReal))
        show 2 * _ - _ ≤ 2 * _ - _
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left this zero_le_two) _
      · rw [radV_right i'.2, radV_mid]
        have := (a4 (mrk a .right i' r - a.realDriver r)).2
        show 2 * _ - _ ≤ 2 * π - _
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left this zero_le_two) _
      · rw [radV_right i'.2, radV_left j'.2]
        have h1 := (a4 (mrk a .right i' r - a.realDriver r)).2
        have h2 := (a4 (mrk a .left j' r - a.realDriver r)).1
        show 2 * _ - _ ≤ 2 * _ - _ + 2 * π
        linarith
      · have := j'.2; omega
      · rw [radV_mid, radV_left j'.2]
        have h2 := (a4 (mrk a .left j' r - a.realDriver r)).1
        show 2 * π - _ ≤ 2 * _ - _ + 2 * π
        linarith
      · have := i'.2; have := j'.2; omega
      · have := i'.2; omega
      · rw [radV_left i'.2, radV_left j'.2]
        have hle : j' ≤ i' := by have := i'.2; have := j'.2; show j'.val ≤ i'.val; omega
        have := arg_sub_mono hz (sub_le_sub_right (hanti r.toNNReal ENNReal.coe_lt_top hle) (a.W r.toNNReal))
        show 2 * _ - _ + _ ≤ 2 * _ - _ + _
        exact add_le_add_left (sub_le_sub_right (mul_le_mul_of_nonneg_left this zero_le_two) _) _
    · rw [hG]
      exact (hE i).1.mem t
  · -- the threshold
    refine ⟨fun hk => ?_, fun ht => absurd ht (by simp [rad])⟩
    exfalso
    have hz := h.im_pos t.coe_nonneg
    set r := tm a.realDriver u t with hr
    set z := fwdMap a.realDriver r u with hzd
    have hz0 : z ≠ 0 := fun e => by rw [e] at hz; simp at hz
    have b1 : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun e => by
      have := (Complex.arg_eq_zero_iff.1 e.symm).2; linarith
    have b2 : z.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
    have a4 : ∀ y : ℝ, 0 ≤ (z - y).arg ∧ (z - y).arg < π := fun y =>
      ⟨Complex.arg_nonneg_iff.2 (by simpa using hz.le), Complex.arg_lt_pi_iff.2 (Or.inr (by simpa using hz.ne'))⟩
    have gR : ∀ (i : (w.circular K u).Idx) (j : Fin nR), i.val = j.val → (rad a w u).gap (w.circular K u) i t =
        2 * ((z - ((a.V .right j r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)).arg - z.arg) := fun i j e => by
      rw [hG, e]
      show radV a nR nL u _ t - (2 * _ - _) = _
      rw [radV_right j.2]
      show 2 * (z - ((a.V .right j r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)).arg - dl a.realDriver u r -
        (2 * z.arg - dl a.realDriver u r) = _
      ring
    have gM : ∀ i : (w.circular K u).Idx, i.val = nR → (rad a w u).gap (w.circular K u) i t = 2 * (π - z.arg) :=
      fun i e => by
      rw [hG, e]
      show radV a nR nL u _ t - (2 * _ - _) = _
      rw [radV_mid]
      show 2 * π - _ - (2 * _ - _) = _
      ring
    have gL : ∀ (i : (w.circular K u).Idx) (j : Fin nL), i.val = nR + nL - j.val →
        (rad a w u).gap (w.circular K u) i t =
          2 * ((z - ((a.V .left j r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)).arg - z.arg) + 2 * π := fun i j e => by
      rw [hG, e]
      show radV a nR nL u _ t - (2 * _ - _) = _
      rw [radV_left j.2]
      show 2 * (z - ((a.V .left j r.toNNReal - a.W r.toNNReal : ℝ) : ℂ)).arg - dl a.realDriver u r + 2 * π -
        (2 * z.arg - dl a.realDriver u r) = _
      ring
    have key : ∀ y : ℝ, (z - (y : ℂ)).arg = z.arg ↔ y = 0 := fun y => ⟨arg_sub_inj hz, fun e => by rw [e]; simp⟩
    have hlen := circ_length w K u
    refine hthr r.toNNReal ENNReal.coe_lt_top (hk.symm.imp (fun hk => ?_) fun hk => ?_)
    · rw [cut_atGap, ← Finset.sum_filter] at hk
      refine le_of_eq_of_le ?_ hk
      refine Finset.sum_bij (fun j _ => (⟨nR + nL - j.val, by have := j.2; omega⟩ : (w.circular K u).Idx)) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : a.V .left j r.toNNReal = a.W r.toNNReal := (Finset.mem_filter.1 hj).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [gL _ j rfl, hj', sub_self, (key 0).2 rfl]; ring
      · intro j _ j' _ e
        have := congrArg Fin.val e
        have := j.2; have := j'.2
        refine Fin.ext ?_
        simp only at *
        omega
      · intro i hi
        have hi' := (Finset.mem_filter.1 hi).2
        obtain ⟨j, e, -⟩ | ⟨e, -⟩ | ⟨j, e, -⟩ := circ_cases w K u i
        · rw [gR i j e] at hi'
          have := (a4 (a.V .right j r.toNNReal - a.W r.toNNReal)).2; linarith
        · rw [gM i e] at hi'; linarith
        · rw [gL i j e] at hi'
          have h1 := (key (a.V .left j r.toNNReal - a.W r.toNNReal)).1 (by linarith)
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_eq_zero.1 h1⟩, Fin.ext e.symm⟩
      · intro j _
        obtain ⟨j', e, -⟩ | ⟨e, -⟩ | ⟨j', e, e'⟩ := circ_cases w K u ⟨nR + nL - j.val, by have := j.2; omega⟩
        · have := j.2; have := j'.2; simp only at e; omega
        · have := j.2; simp only at e; omega
        · have : j' = j := Fin.ext (by have := j.2; have := j'.2; simp only at e; omega)
          unfold CircleWord.ρ
          rw [e', this]
    · rw [cut_atGap, ← Finset.sum_filter] at hk
      refine le_of_eq_of_le ?_ hk
      refine Finset.sum_bij (fun j _ => (⟨j.val, by have := j.2; omega⟩ : (w.circular K u).Idx)) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : a.V .right j r.toNNReal = a.W r.toNNReal := (Finset.mem_filter.1 hj).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [gR _ j rfl, hj', sub_self, (key 0).2 rfl]; ring
      · intro j _ j' _ e
        exact Fin.ext (Fin.mk.inj e)
      · intro i hi
        have hi' := (Finset.mem_filter.1 hi).2
        obtain ⟨j, e, -⟩ | ⟨e, -⟩ | ⟨j, e, -⟩ := circ_cases w K u i
        · rw [gR i j e] at hi'
          have h1 := (key (a.V .right j r.toNNReal - a.W r.toNNReal)).1 (by linarith)
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_eq_zero.1 h1⟩, Fin.ext e.symm⟩
        · rw [gM i e] at hi'; linarith
        · rw [gL i j e] at hi'
          have := (a4 (a.V .left j r.toNNReal - a.W r.toNNReal)).1; linarith
      · intro j _
        obtain ⟨j', e, e'⟩ | ⟨e, -⟩ | ⟨j', e, -⟩ := circ_cases w K u ⟨j.val, by have := j.2; omega⟩
        · have : j' = j := Fin.ext e.symm
          unfold CircleWord.ρ
          rw [e', this]
        · have := j.2; simp only at e; omega
        · have := j.2; have := j'.2; simp only at e; omega
  · rw [hG]; exact (hE i).1.coll t
  · rw [hG]; exact (hE i).1.eq t
  · have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
    unfold Radial.innovation
    field_simp
    ring

end IGBlueprint.Lib.N33_1Fin
