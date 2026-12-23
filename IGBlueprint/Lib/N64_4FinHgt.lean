import IGBlueprint.Lib.N64_4FinDefs
import IGBlueprint.Lib.N62_7FinWrdA
import IGBlueprint.Lib.N63_7FinRot

/-!
# Node 64.4: the heights of the arrival of a bank

`arr_value`: the height of the boundary data. `index_facts`: the integer of the landing. `far_cum`: the cumulative of the last chord on the far ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {K : ℝ} {s e : Side} {g : HField}

/-- One for the matching bank, one half for the other. -/
def mt (s e : Side) : ℝ := if e = s then 1 else 1/2

/-- The height of the data of the arrival. -/
def ht (K : ℝ) (s e : Side) : ℝ := s.sign * (lam (dual K) - mt s e * period (dual K))

theorem lam_dual (hK : narrow K) : lam K = lam (dual K) - period (dual K) / 4 := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h2 : π * chi (dual K) = (crit K + 2) * lam K := N17_1Fin.chi_crit hK0
  have h3 : period (dual K) = 2 * (π * chi (dual K)) := by unfold period; ring
  have h4 := N43_3Fin.period_dual (dual K) (div_pos (by norm_num) hK0)
  have h5 : dual K * K = 16 := by unfold dual; field_simp
  have h6 : (K - 4) * (lam K * K - 4 * lam (dual K)) = 0 := by
    unfold crit at h2
    have : (K - 4) * lam K = (4 - dual K) * lam (dual K) := by linarith
    linear_combination K * this - lam (dual K) * h5
  have h7 : lam K * K = 4 * lam (dual K) := by
    rcases mul_eq_zero.1 h6 with h | h
    · linarith [hK.1]
    · linarith
  rw [h4]
  have : lam K = lam (dual K) * dual K / 4 := by
    have h8 : lam K * (dual K * K) = 4 * lam (dual K) * dual K := by linear_combination dual K * h7
    rw [h5] at h8; linarith
  linarith

/-- **The data of the arrival** are constant off `0`. -/
theorem arr_value (hK : narrow K) {x : ℝ} (hx : x ≠ 0) : (arr K s e g).angleData.value x = ht K s e := by
  show ((s.rootWord K).outerSteps K).value x + (e.θ + π - π) * chi (dual K) = _
  rw [N63_7Fin.outer_value hK s hx]
  have h3 : π * chi (dual K) = period (dual K) / 2 := by unfold period; ring
  have h4 : (e.θ + π - π) * chi (dual K) = -e.sign * (period (dual K) / 4) := by
    unfold Side.θ; rw [add_sub_cancel_right]; linear_combination -e.sign/2 * h3
  rw [h3, h4]
  unfold Side.rootHeight ht mt
  rw [lam_dual hK]
  cases s <;> cases e <;> simp only [Side.select, Side.sign, reduceCtorEq, ite_true, ite_false] <;> ring

theorem per_facts (hK : narrow K) : 0 < lam (dual K) ∧ 0 < period (dual K) ∧ period (dual K) = (4 - dual K) * lam (dual K) ∧ 2 < dual K ∧
    dual K < 4 ∧ (6 ≤ K → 4 * lam (dual K) ≤ 3 * period (dual K)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hk := N56_9Fin.flowing_dual hK.1
  have h1 := N62_7Fin.lam_pos hk
  have h2 := N43_3Fin.period_dual (dual K) hk.1
  have h3 : 2 < dual K := by unfold dual; rw [lt_div_iff₀ hK0]; linarith [hK.2]
  refine ⟨h1, by rw [h2]; exact mul_pos (by linarith [hk.2]) h1, h2, h3, hk.2, fun h6 => ?_⟩
  have h4 : dual K ≤ 8/3 := by unfold dual; rw [div_le_iff₀ hK0]; linarith
  rw [h2]; nlinarith

/-- **The integer of the landing.** -/
theorem index_facts (hK : narrow K) (hr : (arr K s e g).regularHit) (hj : (arr K s e g).jumpLaw) :
    ((arr K s e g).chosen = s → e = s ∧ (arr K s e g).turns = 0) ∧ (6 ≤ K → (arr K s e g).turns = 0 ∧ (e = s → (arr K s e g).chosen = s)) := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := per_facts hK
  have hx : (arr K s e g).x ≠ 0 := fun h => hr.2 (by
    show _ ∈ ((s.rootWord K).outerSteps K).changes
    rw [N63_7Fin.outer_changes, h]; simp)
  have hc : (arr K s e g).c = ht K s e := arr_value hK hx
  obtain ⟨-, -, hw, -⟩ := hj
  rw [hc] at hw
  have a1 := hw .left
  have a2 := hw .right
  have hk : (arr K s e g).k = dual K := rfl
  rw [hk] at a1 a2
  set n := (arr K s e g).index
  set P := period (dual K)
  set l := lam (dual K)
  have e1 : genuineJump (dual K) (ht K s e) n .left = -(ht K s e - (l - P + n * P)) := by
    unfold genuineJump arriveHeight; simp [Side.sign, Side.select, P, l]
  have e2 : genuineJump (dual K) (ht K s e) n .right = ht K s e - (-l + n * P) := by
    unfold genuineJump arriveHeight; simp [Side.sign, Side.select, P, l]
  rw [e1] at a1
  rw [e2] at a2
  unfold ht mt at a1 a2
  have up : ∀ m : ℤ, (n - m : ℝ) * P < P → n ≤ m := fun m h => by
    have : (n - m : ℝ) < 1 := by by_contra hc; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) h2.le]
    have h' : n - m < 1 := by exact_mod_cast this
    omega
  have dn : ∀ m : ℤ, (m - n : ℝ) * P < P → m ≤ n := fun m h => by
    have : (m - n : ℝ) < 1 := by by_contra hc; nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) h2.le]
    have h' : m - n < 1 := by exact_mod_cast this
    omega
  have ec : (arr K s e g).chosen = if n ≤ 0 then .right else .left := rfl
  have et : (arr K s e g).turns = if n ≤ 0 then (-n).toNat else (n-1).toNat := rfl
  rw [ec, et]
  obtain ⟨b1, b2⟩ := a1
  obtain ⟨b3, b4⟩ := a2
  cases s <;> cases e <;> simp only [Side.sign, reduceCtorEq, ite_true, ite_false] at b1 b2 b3 b4 ⊢
  · -- left, left: `n ≤ 1`
    have i1 : n ≤ 1 := up 1 (by push_cast; linarith)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · split_ifs at h with h0
      rw [ite_eq_right h0]; simp; omega
    · have i2 : 1 ≤ n := dn 1 (by push_cast; linarith [h6 h])
      have i3 : n = 1 := le_antisymm i1 i2
      rw [i3]; simp
  · have i1 : n ≤ 0 := up 0 (by push_cast; linarith)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_left i1] at h; exact absurd h (by simp)
    · have i2 : 0 ≤ n := dn 0 (by push_cast; linarith [h6 h])
      have i3 : n = 0 := le_antisymm i1 i2
      rw [i3]; simp
  · have i1 : 1 ≤ n := dn 1 (by push_cast; linarith)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_right (by omega)] at h; exact absurd h (by simp)
    · have i2 : n ≤ 1 := up 1 (by push_cast; linarith [h6 h])
      have i3 : n = 1 := le_antisymm i2 i1
      rw [i3]; simp
  · have i1 : 0 ≤ n := dn 0 (by push_cast; linarith)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · split_ifs at h with h0
      rw [ite_eq_left h0]; simp; omega
    · have i2 : n ≤ 0 := up 0 (by push_cast; linarith [h6 h])
      have i3 : n = 0 := le_antisymm i2 i1
      rw [i3]; simp

/-- **The cumulative of the last chord on the far ray.** -/
theorem far_cum (hK : narrow K) {a : Arrival} (ha : ∃ g, a = arr K s e g) (S : Slit a.stem a.z a.x a.port a.seam) {v : ℝ} (hv : a.width < v) :
    -lam (dual K) * (1 + (a.word a.turns).cum .left v) = a.chosen.sign * ht K s e := by
  obtain ⟨g, rfl⟩ := ha
  set a := arr K s e g
  have hk : flowing a.k := N56_9Fin.flowing_dual hK.1
  have hb : a.b.valid := N47_2Fin.outerSteps_valid K _
  have hw := N62_7Fin.width_pos S
  have hd := N62_7Fin.data_valid S hb a.turns
  have h1 := N5_2Fin.cum_left_lim (k := a.k) hk.1 hd 0 0 (hw.trans hv).le
  rw [zero_mul, add_zero, add_zero] at h1
  refine h1.trans (N5_2Fin.limL_eq ?_)
  -- the only exceptional point
  let f : ℝ → ℝ := fun x => (value (a.stem.hydroChart (realPt (a.port a.chosen + a.chosen.sign * x)))).re
  have hval : ∀ x < -a.width, f x ≠ 0 → (a.data a.turns).value x = a.chosen.sign * ht K s e := fun x hx h0 => by
    have e1 : (a.data a.turns).value x = a.chosen.sign * a.slitData.value (a.port a.chosen + a.chosen.sign * x) + ((a.turns - a.turns : ℕ) : ℝ) * period a.k := by
      unfold Arrival.data
      rw [ite_eq_right (lt_irrefl _)]; rfl
    have e2 : a.slitData.value (a.port a.chosen + a.chosen.sign * x) = a.angleData.value (f x) := by
      refine ite_eq_left ?_
      have hw' : a.width = a.corners.2 - a.corners.1 := rfl
      rcases hc : a.chosen with _ | _
      · right; simp only [Side.sign, N62_7Fin.port_left]; linarith
      · left; simp only [Side.sign, N62_7Fin.port_right]; linarith
    rw [e1, e2, arr_value hK h0, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  have hinj : ∀ x < -a.width, ∀ y < -a.width, f x = f y → x = y := fun x hx y hy h => by
    have hw' : a.width = a.corners.2 - a.corners.1 := rfl
    simp only [f] at h
    rcases hc : a.chosen with _ | _
    · rw [hc] at h
      simp only [Side.sign, N62_7Fin.port_left] at h
      have := S.outR.injOn (show a.corners.1 + -1 * x ∈ Ioi (a.port .right) by rw [mem_Ioi, N62_7Fin.port_right]; linarith)
        (show a.corners.1 + -1 * y ∈ Ioi (a.port .right) by rw [mem_Ioi, N62_7Fin.port_right]; linarith) h
      linarith
    · rw [hc] at h
      simp only [Side.sign, N62_7Fin.port_right] at h
      have := S.outL.injOn (show a.corners.2 + 1 * x ∈ Iio (a.port .left) by rw [mem_Iio, N62_7Fin.port_left]; linarith)
        (show a.corners.2 + 1 * y ∈ Iio (a.port .left) by rw [mem_Iio, N62_7Fin.port_left]; linarith) h
      linarith
  have hlt : ∀ᶠ x in 𝓝[<] (-v), x < -a.width := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : x < -v := hx
    linarith
  by_cases hex : ∃ x₀ < -a.width, f x₀ = 0
  · obtain ⟨x₀, h0, h0'⟩ := hex
    have hne : ∀ᶠ x in 𝓝[<] (-v), x ≠ x₀ := by
      by_cases h : x₀ = -v
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [h]; exact (show x < -v from hx).ne
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h))
    filter_upwards [hlt, hne] with x h2 h3
    exact hval x h2 fun h => h3 (hinj x h2 x₀ h0 (h.trans h0'.symm))
  · filter_upwards [hlt] with x h2
    exact hval x h2 fun h => hex ⟨x, h2, h⟩

/-- The three cases. -/
theorem cum_cases (hK : narrow K) {a : Arrival} (ha : ∃ g, a = arr K s e g) (S : Slit a.stem a.z a.x a.port a.seam) :
    (a.chosen = s.opp → e = s.opp → ∀ v > a.width, (a.word a.turns).cum .left v = avoid (dual K)) ∧
    (a.chosen = s.opp → e = s → ∀ v > a.width, (a.word a.turns).cum .left v = dual K - 4) ∧
    (a.chosen = s → e = s → ∀ v > a.width, (a.word a.turns).cum .left v = 2 - dual K) := by
  obtain ⟨h1, h2, h3, -⟩ := per_facts hK
  have key : ∀ q r : ℝ, -lam (dual K) * (1 + q) = -lam (dual K) * (1 + r) → q = r := fun q r h => by
    have := mul_left_cancel₀ (neg_ne_zero.2 h1.ne') h
    linarith
  refine ⟨fun hc he v hv => ?_, fun hc he v hv => ?_, fun hc he v hv => ?_⟩ <;> refine key _ _ ((far_cum hK ha S hv).trans ?_) <;> rw [hc] <;>
    unfold ht mt <;> rw [h3] <;> subst he
  · unfold avoid; cases s <;> simp only [Side.sign, Side.opp, reduceCtorEq, ite_false] <;> ring
  · cases e <;> simp only [Side.sign, Side.opp, ite_true] <;> ring
  · cases e <;> simp only [Side.sign, ite_true] <;> ring

end IGBlueprint.Lib.N64_4Fin
