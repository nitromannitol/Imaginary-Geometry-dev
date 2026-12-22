import IGBlueprint.Lib.N11_2FinBox
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 11.2: all marks are pushed to one far point on each side

`psh s u w` moves the marks of `w` on the side `s` at a distance less than `u` to the distance `u`. A small increase of `u` is a change
inside one gate, whose scale is chosen by the pigeonhole principle such that its annulus is free of marks. Boundedly many steps
give `sweep : Sweep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N11_2FinBox

open IGBlueprint IGBlueprint.Lib.N11_2FinDefs

theorem sgn_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

theorem ord_iff {w : Word} : w.ordered ↔ ∀ s : Side,
    (w.atSide s).Pairwise (fun a b => s.sign * a.1 ≤ s.sign * b.1) ∧ ∀ p ∈ w.atSide s, 0 ≤ s.sign * p.1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ s
    cases s
    · refine ⟨List.pairwise_iff_get.2 fun i j hij => ?_, fun p hp => ?_⟩
      · have : (w.left.get j).1 ≤ (w.left.get i).1 := h1 hij.le
        show -1 * (w.left.get i).1 ≤ -1 * (w.left.get j).1
        linarith
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
        have : (w.left.get i).1 ≤ 0 := h2 i
        show 0 ≤ -1 * (w.left.get i).1
        linarith
    · refine ⟨List.pairwise_iff_get.2 fun i j hij => ?_, fun p hp => ?_⟩
      · have : (w.right.get i).1 ≤ (w.right.get j).1 := h3 hij.le
        show 1 * (w.right.get i).1 ≤ 1 * (w.right.get j).1
        linarith
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
        have : 0 ≤ (w.right.get i).1 := h4 i
        show 0 ≤ 1 * (w.right.get i).1
        linarith
  · intro h
    have hL := h .left
    have hR := h .right
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rcases hij.eq_or_lt with rfl | hij
      · exact le_rfl
      have : -1 * (w.left.get i).1 ≤ -1 * (w.left.get j).1 := List.pairwise_iff_get.1 hL.1 i j hij
      show (w.left.get j).1 ≤ (w.left.get i).1
      linarith
    · have : 0 ≤ -1 * (w.left.get i).1 := hL.2 _ (List.get_mem _ i)
      show (w.left.get i).1 ≤ 0
      linarith
    · rcases hij.eq_or_lt with rfl | hij
      · exact le_rfl
      have : 1 * (w.right.get i).1 ≤ 1 * (w.right.get j).1 := List.pairwise_iff_get.1 hR.1 i j hij
      show (w.right.get i).1 ≤ (w.right.get j).1
      linarith
    · have : 0 ≤ 1 * (w.right.get i).1 := hR.2 _ (List.get_mem _ i)
      show 0 ≤ (w.right.get i).1
      linarith

def mp (s : Side) (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (s.sign * max |p.1| u, p.2)

/-- The marks on the side `s` closer than `u` are moved to `u`. -/
def psh (s : Side) (u : ℝ) (w : Word) : Word :=
  ⟨if s = .left then w.left.map (mp s u) else w.left, if s = .right then w.right.map (mp s u) else w.right⟩

theorem psh_same (s : Side) (u : ℝ) (w : Word) : (psh s u w).atSide s = (w.atSide s).map (mp s u) := by
  cases s <;> rfl

theorem psh_other {s s' : Side} (h : s' ≠ s) (u : ℝ) (w : Word) : (psh s u w).atSide s' = w.atSide s' := by
  cases s <;> cases s' <;> first | rfl | exact absurd rfl h

theorem abs_mp (s : Side) {u : ℝ} (hu : 0 ≤ u) (p : ℝ × ℝ) : |(mp s u p).1| = max |p.1| u := by
  rw [mp, abs_sign, abs_of_nonneg (hu.trans (le_max_right _ _))]

theorem psh_cum {s : Side} {u : ℝ} (hu : 0 ≤ u) (w : Word) (x : ℝ) :
    (psh s u w).cum s x = if x < u then 0 else w.cum s x := by
  rw [N61_1.cum_eq, N61_1.cum_eq, psh_same, List.map_map]
  split_ifs with h
  · have : (w.atSide s).map ((fun p : ℝ × ℝ => if |p.1| ≤ x then p.2 else 0) ∘ mp s u) = (w.atSide s).map fun _ => 0 :=
      List.map_congr_left fun p _ => by
        show (if |(mp s u p).1| ≤ x then _ else _) = _
        rw [abs_mp s hu]
        exact ite_eq_right (not_le.2 (h.trans_le (le_max_right _ _)))
    rw [this]; simp
  · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    show (if |(mp s u p).1| ≤ x then (mp s u p).2 else 0) = _
    rw [abs_mp s hu]
    exact if_congr ⟨fun h' => (le_max_left _ _).trans h', fun h' => max_le h' (not_lt.1 h)⟩ rfl rfl

theorem psh_cum' {s s' : Side} (h : s' ≠ s) (u : ℝ) (w : Word) (x : ℝ) : (psh s u w).cum s' x = w.cum s' x := by
  rw [N61_1.cum_eq, N61_1.cum_eq, psh_other h]

theorem psh_ord {s : Side} {u : ℝ} (hu : 0 ≤ u) {w : Word} (hw : w.ordered) : (psh s u w).ordered := by
  refine ord_iff.2 fun s' => ?_
  by_cases h : s' = s
  · subst h
    obtain ⟨h1, h2⟩ := ord_iff.1 hw s'
    rw [psh_same]
    refine ⟨?_, fun p hp => ?_⟩
    · rw [List.pairwise_map]
      refine h1.imp_of_mem fun {a b} ha hb hab => ?_
      have e : ∀ p ∈ w.atSide s', |p.1| = s'.sign * p.1 := fun p hp => by
        rw [← abs_sign s', abs_of_nonneg (h2 p hp)]
      show s'.sign * (s'.sign * _) ≤ s'.sign * (s'.sign * _)
      rw [← mul_assoc, ← mul_assoc, sgn_sq, one_mul, one_mul, e a ha, e b hb]
      exact max_le_max hab le_rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      show 0 ≤ s'.sign * (s'.sign * _)
      rw [← mul_assoc, sgn_sq, one_mul]
      exact hu.trans (le_max_right _ _)
  · rw [psh_other h]; exact ord_iff.1 hw s'

theorem psh_fit {N : ℕ} {B : ℝ} (hB : 0 < B) {s : Side} {u : ℝ} (hu : 0 < u) {w : Word} (hw : Fit N B w) :
    Fit N B (psh s u w) where
  ord := psh_ord hu.le hw.ord
  len := fun s' => by
    by_cases h : s' = s
    · subst h; rw [psh_same, List.length_map]; exact hw.len s'
    · rw [psh_other h]; exact hw.len s'
  bd := fun s' x hx => by
    by_cases h : s' = s
    · subst h; rw [psh_cum hu.le]
      split_ifs
      · rw [abs_zero]; exact hB.le
      · exact hw.bd s' x hx
    · rw [psh_cum' h]; exact hw.bd s' x hx
  zero := fun s' => by
    by_cases h : s' = s
    · subst h; rw [psh_cum hu.le, ite_eq_left hu]
    · rw [psh_cum' h]; exact hw.zero s'

/-- One of `N + 1` disjoint scales is free of `N` marks. -/
theorem exists_scale (l : Marks) {N : ℕ} (hl : l.length ≤ N) {a q : ℝ} (ha : 0 < a) (hq : 1 < q) (u : ℝ) :
    ∃ j ≤ N, ∀ p ∈ l, ¬ (a * q ^ j < |p.1| - u ∧ |p.1| - u < a * q ^ (j + 1)) := by
  by_contra hcon
  push Not at hcon
  have h : ∀ j : Fin (N + 1), ∃ i : Fin l.length, a * q ^ (j : ℕ) < |(l.get i).1| - u ∧
      |(l.get i).1| - u < a * q ^ ((j : ℕ) + 1) := fun j => by
    obtain ⟨p, hp, h1⟩ := hcon j (Nat.lt_succ_iff.1 j.2)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
    exact ⟨i, h1⟩
  choose f hf using h
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp; omega)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have h1 := (hf i).2
  have h2 := (hf j).1
  rw [he] at h1
  have h3 : a * q ^ ((i : ℕ) + 1) ≤ a * q ^ (j : ℕ) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hlt) ha.le
  linarith

/-- The marks of one side are pushed from `δ` to `t`. -/
theorem push_side {k B δ t η : ℝ} (N : ℕ) (hk : ordinary k) (hB : 0 < B) (hδ : 0 < δ) (hη : 0 < η) (ht : 0 < t) :
    ∃ M : ℝ, 0 < M ∧ ∀ (w : Word) (s : Side), Fit N B w → δ ≤ t →
      ∀ A : Set Curve, (∀ c ∈ A, ∀ s x, δ ≤ x → x ≤ t → Disjoint c.trace (cap s x η)) →
        chordal k (psh s t w) A ≤ ENNReal.ofReal M * chordal k (psh s δ w) A := by
  have hπ := Real.pi_pos
  set E := Real.exp (4 * π) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : 1 < E := Real.one_lt_exp_iff.2 (by positivity)
  have hEi : Real.exp (-(4 * π)) = E⁻¹ := Real.exp_neg _
  set q := E * E with hq
  have hq1 : 1 < q := by nlinarith
  have hm : 0 < min δ η := lt_min hδ hη
  set a := min δ η / (2 * q ^ (N + 1)) with ha
  have ha0 : 0 < a := by positivity
  set ρ₀ := a * E with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  obtain ⟨M₀, hM₀, hbox⟩ := box k B (ρ₀ / t) N hk hB (by positivity)
  set M := max M₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := one_pos.trans_le hM1
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - δ) / a)
  have hn' : t ≤ δ + n * a := by rw [div_le_iff₀ ha0] at hn; linarith
  refine ⟨M ^ n, pow_pos hM0 n, fun w s hw hδt A hA => ?_⟩
  suffices H : ∀ n : ℕ, ∀ u, δ ≤ u → u ≤ t → t ≤ u + n * a →
      chordal k (psh s t w) A ≤ ENNReal.ofReal (M ^ n) * chordal k (psh s u w) A from H n δ le_rfl hδt hn'
  intro n
  induction n with
  | zero =>
    intro u h1 h2 h3
    have : u = t := le_antisymm h2 (by simpa using h3)
    rw [this, pow_zero, ENNReal.ofReal_one, one_mul]
  | succ n ih =>
    intro u h1 h2 h3
    have hu : 0 < u := hδ.trans_le h1
    obtain ⟨j, hj, hfree⟩ := exists_scale (w.atSide s) (hw.len s) ha0 hq1 u
    set ρ := ρ₀ * q ^ j with hρ
    have hqj : 1 ≤ q ^ j := one_le_pow₀ hq1.le
    have hρ0 : 0 < ρ := by positivity
    have e1 : ρ * Real.exp (-(4 * π)) = a * q ^ j := by rw [hEi, hρ, hρ₀]; field_simp
    have e2 : ρ * Real.exp (4 * π) = a * q ^ (j + 1) := by rw [← hE, hρ, hρ₀, pow_succ, hq]; ring
    have hbig : a * q ^ (j + 1) ≤ min δ η / 2 := by
      have h4 : a * q ^ (j + 1) ≤ a * q ^ (N + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1.le (by omega)) ha0.le
      have h5 : a * q ^ (N + 1) = min δ η / 2 := by rw [ha]; field_simp
      linarith
    have haj : a ≤ a * q ^ j := le_mul_of_one_le_right ha0.le hqj
    set u' := min (u + a * q ^ j) t with hu'
    have h4 : u ≤ u' := le_min (by linarith) h2
    have h5 : u' - u ≤ a * q ^ j := by linarith [min_le_left (u + a * q ^ j) t]
    have hu'0 : 0 < u' := hu.trans_le h4
    have hstep : chordal k (psh s u' w) A ≤ ENNReal.ofReal M₀ * chordal k (psh s u w) A := by
      refine hbox (psh s u w) (psh s u' w) s u ρ hρ0 ?_ ?_ (psh_fit hB hu hw) (psh_fit hB hu'0 hw) ?_ ?_ ?_ A ?_
      · calc ρ₀ / t * u ≤ ρ₀ / t * t := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ρ₀ := by field_simp
          _ ≤ ρ := le_mul_of_one_le_right hρ₀0.le hqj
      · rw [e2]; linarith [min_le_left δ η]
      · intro s₁ x hx hs₁
        by_cases hs : s₁ = s
        · have h6 := hs₁ hs
          subst hs
          rw [e1] at h6
          rw [psh_cum hu.le, psh_cum hu'0.le]
          refine if_congr ⟨fun h7 => h7.trans_le h4, fun h7 => ?_⟩ rfl rfl
          by_contra h8
          rw [abs_of_nonneg (by linarith)] at h6
          linarith
        · rw [psh_cum' hs, psh_cum' hs]
      · rw [e1, e2]
        intro p hp hc
        rw [psh_same] at hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        rw [abs_mp s hu.le] at hc
        rcases le_total |p'.1| u with h6 | h6
        · rw [max_eq_right h6, sub_self, abs_zero] at hc
          exact not_lt.2 (by positivity) hc.1
        · rw [max_eq_left h6, abs_of_nonneg (by linarith)] at hc
          exact hfree p' hp' hc
      · rw [e1, e2]
        intro p hp hc
        rw [psh_same] at hp
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        rw [abs_mp s hu'0.le] at hc
        rcases le_total |p'.1| u' with h6 | h6
        · rw [max_eq_right h6, abs_of_nonneg (by linarith)] at hc
          linarith [hc.1]
        · rw [max_eq_left h6, abs_of_nonneg (by linarith)] at hc
          exact hfree p' hp' hc
      · intro c hc
        refine (hA c hc s u h1 h2).mono_right (image_mono (Metric.closedBall_subset_closedBall ?_))
        rw [e2]; linarith [min_le_right δ η]
    have hnext := ih u' (h1.trans h4) (min_le_right _ _) (by
      rcases min_choice (u + a * q ^ j) t with h6 | h6
      · rw [hu', h6]; push_cast at h3; linarith
      · rw [hu', h6]; have : (0 : ℝ) ≤ n * a := by positivity
        linarith)
    refine hnext.trans ?_
    rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hM0.le n), mul_assoc]
    refine mul_le_mul_right (hstep.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)) _

theorem two_cum (r : Side → ℝ) {t : ℝ} (ht : 0 < t) (s : Side) (x : ℝ) :
    (two r t).cum s x = if x < t then 0 else r s := by
  have h : ∀ p v : ℝ, |p| = t → (if |p| ≤ x then v else 0) = if x < t then 0 else v := fun p v hp => by
    rw [hp]; by_cases h : x < t
    · rw [ite_eq_left h, ite_eq_right (not_le.2 h)]
    · rw [ite_eq_right h, ite_eq_left (not_lt.1 h)]
  rw [N61_1.cum_eq]
  cases s
  · show ([(-t, r .left)].map _).sum = _
    rw [List.map_singleton, List.sum_singleton]
    exact h (-t) _ (by rw [abs_neg, abs_of_pos ht])
  · show ([(t, r .right)].map _).sum = _
    rw [List.map_singleton, List.sum_singleton]
    exact h t _ (abs_of_pos ht)

theorem two_ord (r : Side → ℝ) {t : ℝ} (ht : 0 < t) : (two r t).ordered := by
  refine ord_iff.2 fun s => ?_
  cases s
  · refine ⟨List.pairwise_singleton _ _, fun p hp => ?_⟩
    rw [List.mem_singleton.1 hp]
    show 0 ≤ -1 * -t
    linarith
  · refine ⟨List.pairwise_singleton _ _, fun p hp => ?_⟩
    rw [List.mem_singleton.1 hp]
    show 0 ≤ 1 * t
    linarith

/-- **Node 11.2: all marks are pushed to one far point on each side.** -/
theorem sweep : Sweep := by
  intro k B δ t η N r hk hB hδ hδt hη
  have ht : 0 < t := by by_contra h; nlinarith [not_lt.1 h]
  by_cases hle : δ ≤ t
  swap
  · -- no word has readings zero below `δ` and `r` above `1 / δ`
    refine ⟨1, one_pos, fun w hw A _ => ?_⟩
    have h1 : chordal k (two r t) = chordal k w := by
      refine N14_1.chordal_eq_of_cum hk.1 (two_ord r ht) hw.ord fun s x hx => ?_
      rw [two_cum r ht]
      split_ifs with h
      · exact (hw.near s x hx (h.trans (not_le.1 hle))).symm
      · exact (hw.far s x hx (hδt.trans_le (mul_le_mul_of_nonneg_left (not_lt.1 h) hδ.le))).symm
    rw [h1, ENNReal.ofReal_one, one_mul]
  obtain ⟨M, hM, h⟩ := push_side N hk hB hδ hη ht
  refine ⟨M * M, mul_pos hM hM, fun w hw A hA => ?_⟩
  have hf : Fit N B w := ⟨hw.ord, hw.len, hw.bd, fun s => hw.near s 0 le_rfl hδ⟩
  have h1 := h w .left hf hle A hA
  set w₁ := psh .left t w with hw₁
  have hf₁ : Fit N B w₁ := psh_fit hB ht hf
  have h2 := h w₁ .right hf₁ hle A hA
  have e1 : chordal k (psh .left δ w) = chordal k w := by
    refine N14_1.chordal_eq_of_cum hk.1 (psh_ord hδ.le hw.ord) hw.ord fun s x hx => ?_
    cases s
    · rw [psh_cum hδ.le]
      split_ifs with h3
      · exact (hw.near _ x hx h3).symm
      · rfl
    · exact psh_cum' (by decide) _ _ _
  have e2 : chordal k (psh .right δ w₁) = chordal k w₁ := by
    refine N14_1.chordal_eq_of_cum hk.1 (psh_ord hδ.le hf₁.ord) hf₁.ord fun s x hx => ?_
    cases s
    · exact psh_cum' (by decide) _ _ _
    · rw [psh_cum hδ.le]
      split_ifs with h3
      · rw [hw₁, psh_cum' (by decide)]; exact (hw.near _ x hx h3).symm
      · rfl
  have e3 : chordal k (two r t) = chordal k (psh .right t w₁) := by
    refine N14_1.chordal_eq_of_cum hk.1 (two_ord r ht) (psh_ord ht.le hf₁.ord) fun s x hx => ?_
    rw [two_cum r ht]
    have hfar : ¬ x < t → w.cum s x = r s := fun h3 =>
      hw.far s x hx (hδt.trans_le (mul_le_mul_of_nonneg_left (not_lt.1 h3) hδ.le))
    cases s
    · rw [psh_cum' (by decide), hw₁, psh_cum ht.le]
      split_ifs with h3
      · rfl
      · exact (hfar h3).symm
    · rw [psh_cum ht.le, hw₁, psh_cum' (by decide)]
      split_ifs with h3
      · rfl
      · exact (hfar h3).symm
  rw [e1] at h1
  rw [e2] at h2
  rw [e3, ENNReal.ofReal_mul hM.le, mul_assoc]
  exact h2.trans (mul_le_mul_right h1 _)

end IGBlueprint.Lib.N11_2FinBox
