import IGBlueprint.Lib.N16_1FinRet
import IGBlueprint.Lib.N15_8FinRest
import IGBlueprint.Arms

/-!
# Node 17.1: the fields of the past and of the future

`pastSteps`, `futSteps`: the boundary data of the fields in which the two parts of the critical path are
counterflows from `∞` to `0`. `past_word`, `fut_word`: the words of these counterflows. `out_word`, `back_word`:
the words of the ordinary pieces of their left walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField IGBlueprint.Lib.N16_1Fin
open InteractingSLE InteractingSLE.Sec7.StripSysField PiecewiseConstantBoundaryData
open QuantumZipper (chiC)

variable {K : ℝ}

/-! ### Constants -/

theorem lam_pos (hK : 0 < K) : 0 < sleLambda K := div_pos Real.pi_pos (Real.sqrt_pos.2 hK)

theorem dual_pos' (hK : 0 < K) : 0 < dual K := div_pos (by norm_num) hK

theorem lam_eq (hK : 0 < K) : sleLambda K = dual K / 4 * sleLambda (dual K) :=
  lam_dual (dual_pos' hK) (by unfold dual; field_simp)

theorem chi_eq (hK : 0 < K) : Real.pi * chiC (dual K) = (2 - dual K / 2) * sleLambda (dual K) :=
  pi_chi (dual_pos' hK)

theorem dual_mul (hK : 0 < K) : dual K * K = 16 := by unfold dual; field_simp

theorem chi_crit (hK : 0 < K) : Real.pi * chiC (dual K) = (crit K + 2) * sleLambda K := by
  rw [chi_eq hK, lam_eq hK]
  have h := dual_mul hK
  have : (2 - dual K / 2) = (crit K + 2) * (dual K / 4) := by unfold crit; linarith
  rw [this]; ring

/-! ### The data -/

/-- The data of the field of the past. -/
def pastSteps (K : ℝ) : Steps := ⟨fun x => if x < -1 then sleLambda K else -sleLambda K, {-1}⟩

/-- The data of the field of the future. -/
def futSteps (K : ℝ) : Steps :=
  ⟨fun x => if x < -1 then Real.pi * chiC (dual K) - sleLambda K else
    if x < 0 then sleLambda K else -sleLambda K, {-1, 0}⟩

/-- The word of the past, read from its end. -/
def pastWord (K : ℝ) : Word := ⟨[(0, crit K)], [(0, crit K), (1, 2)]⟩

/-- The word of the future. -/
def futWord (K : ℝ) : Word := ⟨[(0, crit K)], [(0, 0), (1, crit K)]⟩

theorem isPC_of_two {A B u : ℝ} : IsPiecewiseConstantBoundaryData (fun x => if x < u then A else B) {u} := by
  intro y hy
  have hy' : y ≠ u := by simpa using hy
  rcases lt_or_gt_of_ne hy' with h | h
  · filter_upwards [Iio_mem_nhds h] with x hx
    simp only [ite_eq_left h, ite_eq_left (show x < u from hx)]
  · filter_upwards [Ioi_mem_nhds h] with x hx
    simp only [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 (le_of_lt (show u < x from hx)))]

theorem past_valid : (pastSteps K).valid := isPC_of_two

theorem fut_valid : (futSteps K).valid := by
  intro y hy
  have h1 : y ≠ -1 := fun h => hy (by simp [futSteps, h])
  have h2 : y ≠ 0 := fun h => hy (by simp [futSteps, h])
  have a1 := isPC_of_two (A := Real.pi * chiC (dual K) - sleLambda K) (B := sleLambda K) (u := -1) y
    (by simpa using h1)
  have a2 := isPC_of_two (A := (0 : ℝ)) (B := 1) (u := -1) y (by simpa using h1)
  have a3 := isPC_of_two (A := sleLambda K) (B := -sleLambda K) (u := 0) y (by simpa using h2)
  filter_upwards [a2, a3] with x h2 h3
  show (if x < -1 then _ else _) = (if y < -1 then _ else _)
  by_cases hx : x < -1 <;> by_cases hy : y < -1
  · rw [ite_eq_left hx, ite_eq_left hy]
  · simp [hx, hy] at h2
  · simp [hx, hy] at h2
  · rw [ite_eq_right hx, ite_eq_right hy]; exact h3

/-! ### The words of the counterflows -/

theorem ret_neg {g : ℝ → ℝ} {y : ℝ} (hy : y < 0) :
    returnData (Real.pi * chiC (dual K)) (chiC (dual K)) g y =
      -g (-y⁻¹) - Real.pi * chiC (dual K) := by
  simp only [returnData, liftBoundary, hy, ite_true]
  ring

theorem ret_pos {g : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    returnData (Real.pi * chiC (dual K)) (chiC (dual K)) g y =
      -g (-y⁻¹) + Real.pi * chiC (dual K) := by
  simp only [returnData, liftBoundary, not_lt.2 hy.le, ite_false]
  ring

theorem past_far {x : ℝ} (h : x < -1) : (pastSteps K).value x = sleLambda K := ite_eq_left h
theorem past_near {x : ℝ} (h : -1 < x) : (pastSteps K).value x = -sleLambda K :=
  ite_eq_right (not_lt.2 h.le)

theorem fut_far {x : ℝ} (h : x < -1) : (futSteps K).value x = Real.pi * chiC (dual K) - sleLambda K :=
  ite_eq_left h
theorem fut_mid {x : ℝ} (h : x ∈ Ioo (-1 : ℝ) 0) : (futSteps K).value x = sleLambda K := by
  show (if x < -1 then _ else _) = _
  rw [ite_eq_right (not_lt.2 h.1.le), ite_eq_left h.2]
theorem fut_near {x : ℝ} (h : 0 < x) : (futSteps K).value x = -sleLambda K := by
  show (if x < -1 then _ else _) = _
  rw [ite_eq_right (not_lt.2 (by linarith)), ite_eq_right (not_lt.2 h.le)]

theorem inv_small {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : -y⁻¹ < -1 := by
  have := (one_lt_inv₀ hy.1).2 hy.2
  linarith

theorem inv_large {y : ℝ} (hy : 1 < y) : -y⁻¹ ∈ Ioo (-1 : ℝ) 0 := by
  have h1 := inv_lt_one_of_one_lt₀ hy
  have h2 := inv_pos.2 (zero_lt_one.trans hy)
  exact ⟨by linarith, by linarith⟩

theorem past_word (hK : 0 < K) :
    flowWord K (returnData (Real.pi * chiC (dual K)) (chiC (dual K)) (pastSteps K).value)
      (returnExcept (pastSteps K).changes) 0 = pastWord K := by
  have hl := lam_pos hK
  have hc := chi_crit hK
  rw [flowWord_three (y := 1) (A := -(sleLambda K * (1 + crit K))) (B := sleLambda K * (1 + crit K))
    (C := sleLambda K * (3 + crit K)) one_pos ?_ ?_ ?_ ?_ ?_]
  · have h1 : -(-(sleLambda K * (1 + crit K)) + 0 * chiC K) / sleLambda K - 1 = crit K := by
      field_simp; ring
    have h2 : (sleLambda K * (1 + crit K) + 0 * chiC K) / sleLambda K - 1 = crit K := by field_simp; ring
    have h3 : (sleLambda K * (3 + crit K) - sleLambda K * (1 + crit K)) / sleLambda K = 2 := by
      field_simp; ring
    rw [h1, h2, h3, pastWord]
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨-1, by simp [pastSteps], by norm_num⟩)
  · intro h; nlinarith
  · intro y hy
    rw [ret_neg hy, past_near (by have := inv_lt_zero.2 hy; linarith), hc]; ring
  · intro y hy
    rw [ret_pos hy.1, past_far (inv_small hy), hc]; ring
  · intro y hy
    rw [ret_pos (zero_lt_one.trans hy), past_near (inv_large hy).1, hc]; ring

theorem fut_word (hK : narrow K) :
    flowWord K (returnData (Real.pi * chiC (dual K)) (chiC (dual K)) (futSteps K).value)
      (returnExcept (futSteps K).changes) 0 = futWord K := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hl := lam_pos hK0
  have hc := chi_crit hK0
  have hd : crit K < 0 := by unfold crit; linarith [hK.2]
  rw [flowWord_three (y := 1) (A := -(sleLambda K * (1 + crit K))) (B := sleLambda K)
    (C := sleLambda K * (1 + crit K)) one_pos ?_ ?_ ?_ ?_ ?_]
  · have h1 : -(-(sleLambda K * (1 + crit K)) + 0 * chiC K) / sleLambda K - 1 = crit K := by
      field_simp; ring
    have h2 : (sleLambda K + 0 * chiC K) / sleLambda K - 1 = 0 := by field_simp; ring
    have h3 : (sleLambda K * (1 + crit K) - sleLambda K) / sleLambda K = crit K := by
      field_simp; ring
    rw [h1, h2, h3, futWord]
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨-1, by simp [futSteps], by norm_num⟩)
  · intro h; nlinarith
  · intro y hy
    rw [ret_neg hy, fut_near (by have := inv_lt_zero.2 hy; linarith), hc]; ring
  · intro y hy
    rw [ret_pos hy.1, fut_far (inv_small hy)]; ring
  · intro y hy
    rw [ret_pos (zero_lt_one.trans hy), fut_mid (inv_large hy), hc]; ring

/-! ### Legality -/

theorem three_ordered (a b c : ℝ) : (⟨[(0, a)], [(0, b), (1, c)]⟩ : Word).ordered := by
  rw [N7_1K.ordered_iff]
  simp

theorem three_cum_left (a b c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (⟨[(0, a)], [(0, b), (1, c)]⟩ : Word).cum .left r = a := by
  rw [N14_1.cum_list']
  change (if |(0 : ℝ)| ≤ r then a else 0) + 0 = _
  rw [abs_zero, ite_eq_left hr, add_zero]

theorem three_cum_right (a b c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (⟨[(0, a)], [(0, b), (1, c)]⟩ : Word).cum .right r = b + if 1 ≤ r then c else 0 := by
  rw [N14_1.cum_list']
  change (if |(0 : ℝ)| ≤ r then b else 0) + ((if |(1 : ℝ)| ≤ r then c else 0) + 0) = _
  rw [abs_zero, ite_eq_left hr, add_zero, abs_one]

theorem three_legal {a b c : ℝ} (ha : -2 < a) (hb : -2 < b) (hc : -2 < b + c) :
    (⟨[(0, a)], [(0, b), (1, c)]⟩ : Word).legal := by
  refine ⟨three_ordered a b c, fun s r hr => ?_⟩
  cases s
  · rw [three_cum_left a b c hr]; exact ha
  · rw [three_cum_right a b c hr]
    split_ifs
    · exact hc
    · rw [add_zero]; exact hb

theorem crit_gt (hK : narrow K) : -2 < crit K := by unfold crit; linarith [hK.1]
theorem crit_lt (hK : narrow K) : crit K < 0 := by unfold crit; linarith [hK.2]

theorem past_legal (hK : narrow K) : (pastWord K).legal :=
  three_legal (crit_gt hK) (crit_gt hK) (by linarith [crit_gt hK])

theorem fut_legal (hK : narrow K) : (futWord K).legal :=
  three_legal (crit_gt hK) (by norm_num) (by linarith [crit_gt hK])

/-! ### The words of the walks -/

/-- Three values, the outer jump on the left. -/
theorem flowWord_left {κ θ A B C y : ℝ} {g : ℝ → ℝ} {J : Finset ℝ} (hy : y < 0) (hyJ : y ∈ J)
    (hBC : A ≠ B) (hA : ∀ x < y, g x = A) (hB : ∀ x ∈ Ioo y 0, g x = B) (hC : ∀ x > 0, g x = C) :
    flowWord κ g J θ = ⟨[(0, -(B + θ * chiC κ) / sleLambda κ - 1), (y, (B - A) / sleLambda κ)],
      [(0, (C + θ * chiC κ) / sleLambda κ - 1)]⟩ := by
  have l1 : leftLim g y = A := leftLim_of_eq (u := y - 1) (by linarith) fun x hx => hA x hx.2
  have r1 : rightLim g y = B := rightLim_of_eq hy hB
  have hmem : y ∈ jumpSet g J := Finset.mem_filter.2 ⟨hyJ, by rw [l1, r1]; exact hBC⟩
  have hS : ∀ z ∈ jumpSet g J, z = 0 ∨ z = y := by
    intro z hz
    by_contra h0
    push Not at h0
    rcases lt_or_gt_of_ne h0.1 with h | h
    · rcases lt_or_gt_of_ne h0.2 with h' | h'
      · exact jumpSet_ne (u := z - 1) (v := y) (A := A) (by linarith) h' (fun x hx _ => hA x hx.2) hz
      · exact jumpSet_ne (u := y) (v := 0) (A := B) h' h (fun x hx _ => hB x hx) hz
    · exact jumpSet_ne (u := 0) (v := z + 1) (A := C) h (by linarith) (fun x hx _ => hC x hx.1) hz
  have hr : (jumpSet g J).filter (0 < ·) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun z hz h => by rcases hS z hz with rfl | rfl <;> linarith
  have hl : (jumpSet g J).filter (· < 0) = {y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, h⟩
      rcases hS z hz with rfl | rfl
      · exact absurd h (lt_irrefl _)
      · rfl
    · rintro rfl; exact ⟨hmem, hy⟩
  have key : ∀ T : Finset ℝ, T = {y} → ∀ L R : ℝ → ℝ,
      (List.ofFn fun i : Fin T.card => (T.orderEmbOfFin rfl (Fin.rev i) - 0,
        (R (T.orderEmbOfFin rfl (Fin.rev i)) - L (T.orderEmbOfFin rfl (Fin.rev i))) / sleLambda κ)) =
        [(y, (R y - L y) / sleLambda κ)] := by
    rintro _ rfl L R
    have e : ∀ i : Fin ({y} : Finset ℝ).card, ({y} : Finset ℝ).orderEmbOfFin rfl i = y := fun i =>
      Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ _ _)
    simp only [e, sub_zero]
    show (List.ofFn fun i : Fin 1 => (y, (R y - L y) / sleLambda κ)) = _
    simp
  have key' : ∀ T : Finset ℝ, T = ∅ → ∀ L R : ℝ → ℝ,
      (List.ofFn fun i : Fin T.card => (T.orderEmbOfFin rfl i - 0,
        (R (T.orderEmbOfFin rfl i) - L (T.orderEmbOfFin rfl i)) / sleLambda κ)) = [] := by
    rintro _ rfl L R
    rfl
  rw [flowWord_eq_flowWordOf]
  simp only [flowWordOf, wordOf, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Word.mk.injEq,
    List.cons.injEq]
  rw [key _ hl, key' _ hr, l1, r1, leftLim_of_eq hy hB,
    rightLim_of_eq (v := 1) one_pos fun x hx => hC x hx.1]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **The first piece of the left walk of the past.** -/
theorem out_word (hK : 0 < K) :
    flowWord (dual K) (pastSteps K).value (pastSteps K).changes (Real.pi / 2) = outgoing (dual K) := by
  have hl := lam_pos hK
  have hk := lam_pos (dual_pos' hK)
  have h1 := lam_eq hK
  have h2 := chi_eq hK
  have hk0 := dual_pos' hK
  rw [flowWord_left (y := -1) (A := sleLambda K) (B := -sleLambda K) (C := -sleLambda K) (by norm_num)
    (by simp [pastSteps]) (by linarith) (fun x hx => past_far hx) (fun x hx => past_near hx.1)
    fun x hx => past_near (by linarith)]
  have h3 : Real.pi / 2 * chiC (dual K) = (2 - dual K / 2) * sleLambda (dual K) / 2 := by
    rw [← h2]; ring
  have e1 : -(-sleLambda K + Real.pi / 2 * chiC (dual K)) / sleLambda (dual K) - 1 = avoid (dual K) := by
    rw [h3, h1]; unfold avoid; field_simp; ring
  have e2 : (-sleLambda K - sleLambda K) / sleLambda (dual K) = -dual K / 2 := by
    rw [h1]; field_simp; ring
  have e3 : (-sleLambda K + Real.pi / 2 * chiC (dual K)) / sleLambda (dual K) - 1 = -dual K / 2 := by
    rw [h3, h1]; field_simp; ring
  rw [e1, e2, e3]
  rfl

/-- The data of the field of the future, seen from `-1`. -/
def backData (K : ℝ) (x : ℝ) : ℝ := (futSteps K).value (x + -1)

/-- **The ordinary piece of the left walk of the future**, started from `-1`. -/
theorem back_word (hK : 0 < K) {J : Finset ℝ} (hJ : 1 ∈ J) :
    flowWord (dual K) (backData K) J (Real.pi / 2) = N15_8Fin.endw (dual K) 1 := by
  have hl := lam_pos hK
  have hk := lam_pos (dual_pos' hK)
  have h1 := lam_eq hK
  have h2 := chi_eq hK
  have hk0 := dual_pos' hK
  rw [flowWord_three (g := backData K) (y := 1) (A := Real.pi * chiC (dual K) - sleLambda K)
    (B := sleLambda K) (C := -sleLambda K) one_pos hJ (by linarith) 
    (fun x hx => fut_far (x := x + -1) (by linarith))
    (fun x hx => fut_mid (x := x + -1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun x hx => fut_near (x := x + -1) (by linarith)]
  have h3 : Real.pi / 2 * chiC (dual K) = (2 - dual K / 2) * sleLambda (dual K) / 2 := by
    rw [← h2]; ring
  have e1 : -(Real.pi * chiC (dual K) - sleLambda K + Real.pi / 2 * chiC (dual K)) / sleLambda (dual K)
      - 1 = dual K - 4 := by
    rw [h3, h2, h1]; field_simp; ring
  have e2 : (-sleLambda K - sleLambda K) / sleLambda (dual K) = -dual K / 2 := by
    rw [h1]; field_simp; ring
  have e3 : (sleLambda K + Real.pi / 2 * chiC (dual K)) / sleLambda (dual K) - 1 = 0 := by
    rw [h3, h1]; field_simp; ring
  rw [e1, e2, e3]
  rfl

end IGBlueprint.Lib.N17_1Fin
