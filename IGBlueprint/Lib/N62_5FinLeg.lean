import IGBlueprint.Lib.N62_5FinDefs
import IGBlueprint.Lib.N62_7FinWrdA
import IGBlueprint.Lib.N62_7FinChd
import IGBlueprint.Lib.N47_2FinSliLaw

/-!
# Node 62.5: the words of the chords

In the return range every value of the outward boundary data, turned by the angle, lies strictly between `-lam k` and `lam k` (`gen_value`).
Hence the words of all chords are legal (`legalStep`), and for `6 ≤ K` there is one chord (`turnStep`), which avoids the slit
(`clearStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit slit_valid data_valid viewed_value width_pos nearEnd nearEnd_mem nearLen wordStep target_real old_eq
  sign_cancel lam_pos)

/-! ### Numbers -/

section Num

variable {K : ℝ}

theorem lam_dual (hK : narrow K) : lam (dual K) = lam K * (K / 4) := by
  have h0 : 0 < K := by linarith [hK.1]
  have h1 : 0 < √K := Real.sqrt_pos.2 h0
  have h2 : √K * √K = K := Real.mul_self_sqrt h0.le
  have h4 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h3 : √(dual K) = 4 / √K := by unfold dual; rw [Real.sqrt_div (by norm_num), h4]
  unfold lam InteractingSLE.sleLambda
  rw [h3]; field_simp; rw [sq, h2]

theorem pi_chi_dual (hK : narrow K) : π * chi (dual K) = lam K * (K / 2 - 2) := by
  have h0 : 0 < K := by linarith [hK.1]
  have h1 : 0 < √K := Real.sqrt_pos.2 h0
  have h2 : √K * √K = K := Real.mul_self_sqrt h0.le
  have h4 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h3 : √(dual K) = 4 / √K := by unfold dual; rw [Real.sqrt_div (by norm_num), h4]
  unfold lam InteractingSLE.sleLambda chi QuantumZipper.chiC
  rw [h3]; field_simp; nlinarith

theorem lam_pos' (hK : narrow K) : 0 < lam K := div_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith [hK.1]))

theorem period_dual (hK : narrow K) : period (dual K) = lam K * (K - 4) := by
  have := pi_chi_dual hK
  unfold period
  linarith

/-- **The values of the turned outward data in the return range.** -/
theorem out_value (hK : narrow K) {w : Word} (hw : w.returnRange K) {θ : ℝ} (hθ : θ ∈ Icc (π/2) (3*π/2)) {y : ℝ}
    (hy : y ∉ (w.outerSteps K).changes) : (w.outerSteps K).value y + (θ-π) * chi (dual K) ∈ Ioo (-lam (dual K)) (lam (dual K)) := by
  have hy' : y ∉ insert 0 (w.breaks.image fun x => -x⁻¹) := hy
  simp only [Finset.mem_insert, not_or] at hy'
  obtain ⟨h0, h1⟩ := hy'
  have h2 : -y⁻¹ ∉ w.marks := fun h => h1 (Finset.mem_image.2 ⟨-y⁻¹, by
    have h3 : (-y⁻¹) ∈ (N7_1H.marksF w : Set ℝ) := by rw [N7_1H.coe_marksF]; exact h
    rw [N8_2Fin.breaks_eq]; exact h3, by rw [inv_neg, inv_inv, neg_neg]⟩)
  have hl := lam_pos' hK
  have hc : 0 ≤ chi (dual K) := by
    have := pi_chi_dual hK
    have h3 : 0 ≤ π * chi (dual K) := by rw [this]; exact mul_nonneg hl.le (by linarith [hK.1])
    exact (mul_nonneg_iff_of_pos_left Real.pi_pos).1 h3
  have hp := pi_chi_dual hK
  have ht1 : -(lam K * (K / 4 - 1)) ≤ (θ-π) * chi (dual K) := by nlinarith [hθ.1]
  have ht2 : (θ-π) * chi (dual K) ≤ lam K * (K / 4 - 1) := by nlinarith [hθ.2]
  have hv : (w.outerSteps K).value y = -w.heights K (-y⁻¹) + (if y < 0 then -(-π * chi (dual K)) else -π * chi (dual K)) := rfl
  rw [hv, N14_1.heights_of_unmarked_cum hw.1.1 K h2, lam_dual hK]
  rcases lt_or_gt_of_ne h0 with h | h
  · have h3 : 0 < -y⁻¹ := neg_pos.2 (inv_lt_zero.2 h)
    rw [ite_eq_right (not_lt.2 h3.le), ite_eq_left h]
    obtain ⟨h4, h5⟩ := hw.2 .right |(-y⁻¹)| (abs_nonneg _)
    unfold crit at h4; unfold avoid at h5
    constructor <;> nlinarith
  · have h3 : -y⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 h)
    rw [ite_eq_left h3, ite_eq_right (not_lt.2 h.le)]
    obtain ⟨h4, h5⟩ := hw.2 .left |(-y⁻¹)| (abs_nonneg _)
    unfold crit at h4; unfold avoid at h5
    constructor <;> nlinarith

end Num

/-! ### The data of the chords -/

/-- A word is legal when its data are, off a finite set, below `lam k` on the left and above `-lam k` on the right. -/
theorem legal_of {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {F : Set ℝ} (hF : F.Finite)
    (h : ∀ x ∉ F, (0 < x → -lam k < b.value x) ∧ (x < 0 → b.value x < lam k)) : (b.word k 0 0).legal := by
  have hl := lam_pos hk
  refine ⟨N5_2.word_ordered b k 0 0, fun s r hr => ?_⟩
  have hfin : ∀ y : ℝ, (F \ {y})ᶜ ∈ 𝓝 y := fun y =>
    (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  cases s
  · have h1 := N5_2Fin.cum_left_lim (k := k) hk.1 hb 0 0 hr
    rw [zero_mul, add_zero, add_zero] at h1
    obtain ⟨z, ⟨⟨-, h2⟩, h3⟩, h4⟩ := (((N5_2Fin.eventually_limL hb (-r)).and (nhdsWithin_le_nhds (hfin (-r)))).and
      self_mem_nhdsWithin).exists
    have h4 : z < -r := h4
    have h5 := (h z fun h' => h3 ⟨h', h4.ne⟩).2 (by linarith)
    rw [h2, ← h1] at h5
    nlinarith
  · have h1 := N5_2Fin.cum_right_lim (k := k) hk.1 hb 0 0 hr
    rw [zero_mul, add_zero, add_zero] at h1
    obtain ⟨z, ⟨⟨-, h2⟩, h3⟩, h4⟩ := (((N5_2Fin.eventually_limR hb r).and (nhdsWithin_le_nhds (hfin r))).and
      self_mem_nhdsWithin).exists
    have h4 : r < z := h4
    have h5 := (h z fun h' => h3 ⟨h', h4.ne'⟩).1 (by linarith)
    rw [h2, ← h1] at h5
    nlinarith

section Gen

variable {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam)
  (hg : ∀ y ∉ a.b.changes, a.angleData.value y ∈ Ioo (-lam a.k) (lam a.k))
include S hg

/-- The genuine values of the data of the slit. -/
theorem gen_value {t : ℝ} (ht : t < a.corners.1 ∨ a.corners.2 < t) (h : t ∉ a.slitData.changes) :
    a.slitData.value t ∈ Ioo (-lam a.k) (lam a.k) := by
  have h7 : t ∉ Icc (a.port .left) (a.port .right) := fun h => by
    rcases ht with h6 | h6
    · exact absurd h.1 (not_le.2 h6)
    · exact absurd h.2 (not_le.2 h6)
  have h8 : (value (a.stem.hydroChart (realPt t))).re ∉ a.b.changes := fun h' => h
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h', old_eq S h7 rfl⟩))))
  show (if t < a.corners.1 ∨ a.corners.2 < t then _ else _) ∈ _
  rw [ite_eq_left ht]
  exact hg _ h8

/-- The genuine values seen from the chosen corner. -/
theorem gen_viewed {x : ℝ} (hx : x < -a.width ∨ 0 < x) (h : x ∉ (a.viewedData a.chosen).changes) :
    (a.viewedData a.chosen).value x ∈ Ioo (-lam a.k) (lam a.k) := by
  have h1 : a.port a.chosen + a.chosen.sign * x ∉ a.slitData.changes := fun h' =>
    h (Finset.mem_image.2 ⟨_, h', by rw [add_sub_cancel_left, sign_cancel]⟩)
  have h2 : a.port a.chosen + a.chosen.sign * x < a.corners.1 ∨ a.corners.2 < a.port a.chosen + a.chosen.sign * x := by
    unfold Arrival.width at hx
    cases a.chosen
    · show a.corners.1 + (-1) * x < _ ∨ _ < a.corners.1 + (-1) * x
      rcases hx with hx | hx
      · right; linarith
      · left; linarith
    · show a.corners.2 + 1 * x < _ ∨ _ < a.corners.2 + 1 * x
      rcases hx with hx | hx
      · left; linarith
      · right; linarith
  have h3 := gen_value S hg h2 h1
  show a.chosen.sign * a.slitData.value _ ∈ _
  clear h1 h2 h hx
  revert h3
  generalize a.chosen = s
  intro h3
  cases s
  · show (-1) * _ ∈ _
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  · show 1 * _ ∈ _
    rw [one_mul]; exact h3

/-- **The words of the chords are legal.** -/
theorem legal_word (hk : flowing a.k) (hb : a.b.valid) {j : ℕ} (hj : j ≤ a.turns) : (a.word j).legal := by
  have hw := width_pos S
  obtain ⟨n1, n2⟩ := nearEnd_mem S
  obtain ⟨hN, hF⟩ := viewed_value S hj
  have hl := lam_pos hk
  have hP : 0 ≤ period a.k := N62_7Fin.period_nonneg hk
  set b := (a.viewedData a.chosen).withHeight (a.tilt j) with hbdef
  have hbv : ∀ x, b.value x = (a.viewedData a.chosen).value x + ((a.turns - j : ℕ) : ℝ) * period a.k := fun _ => rfl
  have ht0 : 0 ≤ ((a.turns - j : ℕ) : ℝ) * period a.k := mul_nonneg (Nat.cast_nonneg _) hP
  have hbank : ∀ x ∈ Ioo (-a.width) 0, x ≠ nearEnd a → b.value x < lam a.k := fun x hx hne => by
    have h0 : 0 ≤ (j : ℝ) * period a.k := mul_nonneg (Nat.cast_nonneg _) hP
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hF x ⟨hx.1, h⟩]
      have h3 : 0 < period a.k := by
        rcases hP.eq_or_lt with h' | h'
        · exfalso
          have h1 : 0 < chi a.k := by
            have hs : 0 < √a.k := Real.sqrt_pos.2 hk.1
            have h2 : √a.k * √a.k = a.k := Real.mul_self_sqrt hk.1.le
            unfold chi QuantumZipper.chiC
            rw [sub_pos, div_lt_div_iff₀ two_pos hs, h2]
            linarith [hk.2]
          unfold period at h'
          have : 0 < 2 * π * chi a.k := by positivity
          linarith
        · exact h'
      nlinarith
    · rw [hN x ⟨h, hx.2⟩]; linarith
  by_cases ht : j < a.turns
  · have hd : a.data j = Arrival.intermediate a.k a.width b := ite_eq_left ht
    have ht1 : period a.k ≤ ((a.turns - j : ℕ) : ℝ) * period a.k := by
      have : (1 : ℝ) ≤ ((a.turns - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a.turns - j)
      nlinarith
    refine legal_of hk (data_valid S hb j) (F := (a.data j).changes ∪ {a.width * nearEnd a / (nearEnd a + a.width)})
      ((Finset.finite_toSet _).union (finite_singleton _)) fun x hx => ?_
    have hx1 : x ∉ (a.data j).changes := fun h => hx (.inl h)
    have hx2 : x ≠ a.width * nearEnd a / (nearEnd a + a.width) := fun h => hx (.inr h)
    rw [hd] at hx1 ⊢
    have hx3 : x ∉ insert a.width ((b.changes.erase (-a.width)).image fun x => a.width*x/(x+a.width)) := hx1
    simp only [Finset.mem_insert, not_or] at hx3
    obtain ⟨h1, h2⟩ := hx3
    have h0 : a.width - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have hv : (Arrival.intermediate a.k a.width b).value x =
        b.value (a.width * x / (a.width - x)) - (if a.width < x then period a.k else 0) := by
      show Steps.value _ (value (targetMap (-a.width) (realPt x))).re - _ = _
      rw [target_real h1]
    have h3 : a.width * x / (a.width - x) ∉ (a.viewedData a.chosen).changes := fun h => by
      refine h2 (Finset.mem_image.2 ⟨_, Finset.mem_erase.2 ⟨fun h4 => ?_, h⟩, ?_⟩)
      · rw [div_eq_iff h0] at h4
        have : a.width * a.width = 0 := by linarith
        exact hw.ne' (mul_self_eq_zero.1 this)
      · have h5 : a.width * x / (a.width - x) + a.width = a.width * a.width / (a.width - x) := by field_simp; ring
        show a.width * (a.width * x / (a.width - x)) / (a.width * x / (a.width - x) + a.width) = x
        rw [h5]; field_simp
    rw [hv]
    constructor
    · intro hx0
      rcases lt_or_gt_of_ne h1 with h | h
      · rw [ite_eq_right (not_lt.2 h.le), sub_zero, hbv]
        have h4 := (gen_viewed S hg (.inr (div_pos (mul_pos hw hx0) (sub_pos.2 h))) h3).1
        linarith
      · rw [ite_eq_left h, hbv]
        have h5 : a.width * x / (a.width - x) < -a.width := by
          rw [div_lt_iff_of_neg (sub_neg.2 h)]; nlinarith
        have h4 := (gen_viewed S hg (.inl h5) h3).1
        linarith
    · intro hx0
      rw [ite_eq_right (not_lt.2 (by linarith)), sub_zero]
      have h6 : 0 < a.width - x := by linarith
      refine hbank _ ⟨?_, div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw hx0) h6⟩ fun h => hx2 ?_
      · rw [lt_div_iff₀ h6]; nlinarith
      · rw [← h]
        have h5 : a.width * x / (a.width - x) + a.width = a.width * a.width / (a.width - x) := by field_simp; ring
        rw [h5]; field_simp
  · have hd : a.data j = b := ite_eq_right ht
    have ht1 : ((a.turns - j : ℕ) : ℝ) = 0 := by exact_mod_cast (by omega : a.turns - j = 0)
    refine legal_of hk (data_valid S hb j) (F := (a.data j).changes ∪ {nearEnd a, -a.width})
      ((Finset.finite_toSet _).union (toFinite _)) fun x hx => ?_
    have hx1 : x ∉ (a.data j).changes := fun h => hx (.inl h)
    have hx2 : x ≠ nearEnd a := fun h => hx (.inr (.inl h))
    have hx3 : x ≠ -a.width := fun h => hx (.inr (.inr h))
    rw [hd] at hx1 ⊢
    constructor
    · intro hx0
      have h4 := (gen_viewed S hg (.inr hx0) hx1).1
      rw [hbv]; linarith
    · intro hx0
      rcases lt_or_gt_of_ne hx3 with h | h
      · have h4 := (gen_viewed S hg (.inl h) hx1).2
        rw [hbv, ht1, zero_mul, add_zero]; exact h4
      · exact hbank x ⟨h, hx0⟩ hx2

end Gen

/-- The genuine values of an arrival in the return range. -/
theorem InRange.gen {K : ℝ} {w : Word} {θ : ℝ} {a : Arrival} (h : InRange K w θ a) :
    ∀ y ∉ a.b.changes, a.angleData.value y ∈ Ioo (-lam a.k) (lam a.k) := fun y hy => by
  have h1 := out_value h.hK h.range h.angle (y := y) (by rw [← h.b]; exact hy)
  show a.b.value y + a.θ * chi a.k ∈ _
  rw [h.b, h.θ, h.k]; exact h1

theorem InRange.flowing {K : ℝ} {w : Word} {θ : ℝ} {a : Arrival} (h : InRange K w θ a) : IGBlueprint.flowing a.k := by
  rw [h.k]; exact N56_9Fin.flowing_dual h.hK.1

theorem InRange.valid {K : ℝ} {w : Word} {θ : ℝ} {a : Arrival} (h : InRange K w θ a) : a.b.valid := by
  rw [h.b]; exact N47_2Fin.outerSteps_valid K w

/-- **The words of the chords are legal.** -/
theorem legalStep : LegalStep := fun _ _ _ _ h hk _ hj => legal_word hk.slit h.gen h.flowing h.valid hj

/-- **One chord for `6 ≤ K`.** -/
theorem turnStep : TurnStep := by
  intro K w θ a h hkn hK6
  have hc : a.c ∈ Ioo (-lam a.k) (lam a.k) := h.gen _ h.off
  have h1 := hkn.law.2.2.1 .right
  have e : genuineJump a.k a.c a.index .right = 1 * (a.c - (-lam a.k + a.index * period a.k)) := rfl
  rw [e, h.k, period_dual h.hK, lam_dual h.hK] at h1
  rw [h.k, lam_dual h.hK] at hc
  have hl := lam_pos' h.hK
  obtain ⟨h2, h3⟩ := h1
  obtain ⟨h4, h5⟩ := hc
  have h6 : (a.index : ℝ) < 2 := by
    by_contra hn
    have := not_lt.1 hn
    have h7 : 0 ≤ (a.index - 2 : ℝ) * (lam K * (K - 4)) := mul_nonneg (by linarith) (mul_nonneg hl.le (by linarith))
    nlinarith
  have h7 : (-1 : ℝ) < a.index := by
    by_contra hn
    have := not_lt.1 hn
    have h7 : 0 ≤ (-1 - a.index : ℝ) * (lam K * (K - 4)) := mul_nonneg (by linarith) (mul_nonneg hl.le (by linarith))
    nlinarith
  have h8 : a.index < 2 := by exact_mod_cast h6
  have h9 : -1 < a.index := by exact_mod_cast h7
  unfold Arrival.turns
  split_ifs with hi <;> omega

/-- **The chord avoids the slit** for `6 ≤ K`. -/
theorem clearStep : ClearStep := by
  intro K w θ a h hkn hK6
  have hk := h.flowing
  have ht := turnStep K w θ a h hkn hK6
  have S := hkn.slit
  obtain ⟨n1, n2⟩ := nearEnd_mem S
  have hw := width_pos S
  have hleg := legalStep K w θ a h hkn 0 (Nat.zero_le _)
  obtain ⟨hN, hF⟩ := wordStep a hk h.valid S 0 (Nat.zero_le _)
  have hlt : ¬ 0 < a.turns := by omega
  have hl := lam_pos' h.hK
  have hav : avoid a.k ≤ -2 + ((0 : ℕ) + 1 : ℝ) * period a.k / lam a.k := by
    rw [h.k, period_dual h.hK, lam_dual h.hK]
    have h0 : 0 < K := by linarith
    have e : ((0 : ℕ) + 1 : ℝ) * (lam K * (K - 4)) / (lam K * (K / 4)) = 4 - 16 / K := by
      push_cast; field_simp; ring
    rw [e]; unfold avoid dual
    have : 16 / K ≤ 8 / 3 := by rw [div_le_iff₀ h0]; linarith
    linarith
  have hav0 : avoid a.k ≤ ((0 : ℕ) : ℝ) * period a.k / lam a.k := by
    unfold avoid; rw [Nat.cast_zero, zero_mul, zero_div]; linarith [hk.2]
  have hord : ordinary a.k := ⟨hk.1, hk.2.le⟩
  have hJ1 : OpenReading (a.word 0) .left (Ioo (nearEnd a) 0) (((0 : ℕ) : ℝ) * period a.k / lam a.k) := by
    refine ⟨isOpen_Ioo, ⟨nonempty_Ioo.2 n2, isPreconnected_Ioo⟩, fun x hx => ?_, fun x hx => ?_⟩
    · show 0 < (-1 : ℝ) * x
      linarith [hx.2]
    · rw [abs_of_neg hx.2]
      refine hN _ ⟨by linarith [hx.2], ?_⟩
      unfold nearLen; rw [ite_eq_right hlt]; linarith [hx.1]
  have hJ2 : OpenReading (a.word 0) .left (Ioo (-a.width) (nearEnd a)) (-2 + ((0 : ℕ) + 1 : ℝ) * period a.k / lam a.k) := by
    refine ⟨isOpen_Ioo, ⟨nonempty_Ioo.2 n1, isPreconnected_Ioo⟩, fun x hx => ?_, fun x hx => ?_⟩
    · show 0 < (-1 : ℝ) * x
      linarith [hx.2]
    · have := hF x hx
      rwa [ite_eq_right hlt] at this
  filter_upwards [n5_1 a.k (a.word 0) .left _ _ hord (N5_2.ready_of_legal hleg) hJ1 hav0,
    n5_1 a.k (a.word 0) .left _ _ hord (N5_2.ready_of_legal hleg) hJ2 hav,
    N14_2.ordinary_polar hord hleg (x := nearEnd a) n2.ne, N14_2.ordinary_polar hord hleg (x := -a.width) (by linarith)]
    with c h1 h2 h3 h4 x hx hc
  rcases hx.1.eq_or_lt with h5 | h5
  · exact h4 (by rw [h5]; exact hc)
  · rcases lt_trichotomy x (nearEnd a) with h6 | h6 | h6
    · exact Set.disjoint_left.1 h2 hc ⟨h5, h6⟩
    · exact h3 (by rw [← h6]; exact hc)
    · exact Set.disjoint_left.1 h1 hc ⟨h6, hx.2⟩

end IGBlueprint.Lib.N62_5Fin
