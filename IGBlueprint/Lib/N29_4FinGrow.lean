import IGBlueprint.Lib.N29_4FinCell
import IGBlueprint.Lib.N29_4FinFlat

/-! # Node 29.4: bounded capacity and bounded first coefficient bound the path -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull)
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {u : ℝ → ℝ} {W : ℝ≥0 → ℝ} {T t : ℝ≥0} {w : Word}

/-- Total weight of a side. -/
def tt (w : Word) (s : Side) : ℝ := ∑ i, if sd w i = s then rr w i else 0

/-- Weight of a side at the origin. -/
def t0 (w : Word) (s : Side) : ℝ := ∑ i, if sd w i = s ∧ xx w i = 0 then rr w i else 0

theorem cum_eq (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ∑ i, if sd w i = s ∧ |xx w i| ≤ r then rr w i else 0 := by
  rw [Fintype.sum_sum_type]
  cases s
  · simp [Word.cum, Word.atSide, Side.select, sd, xx, rr]; rfl
  · simp [Word.cum, Word.atSide, Side.select, sd, xx, rr]; rfl

theorem tt_eq (w : Word) (s : Side) : ∃ r, 0 ≤ r ∧ w.cum s r = tt w s := by
  refine ⟨Xw w, Xw_nonneg w, ?_⟩
  rw [cum_eq, tt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : |xx w i| ≤ Xw w := Finset.single_le_sum (f := fun i => |xx w i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  simp [this]

theorem tt_gt (hw : w.legal) (s : Side) : -2 < tt w s := by
  obtain ⟨r, hr, h⟩ := tt_eq w s
  rw [← h]; exact hw.2 s r hr

theorem t0_eq (w : Word) (s : Side) : w.cum s 0 = t0 w s := by
  rw [cum_eq, t0]
  simp only [abs_nonpos_iff]

/-- Marks stay within their starting distance from the edge. -/
theorem Drv.mark_edge (h : Drv a u W T) (ht : t ≤ T) {s : Side} {x : ℝ} (hx : 0 ≤ s.sign * x) :
    |a.mark s x t - a.edge s t| ≤ |x| := by
  have hc : Continuous fun r => s.sign * u r := continuous_const.mul h.c
  have hκ : (0 : ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  have h1 := h.mark_eq ht hx
  have h2 := h.edge_eq (s := s) ht
  have h3 := rightImg_mono_index hc hκ hx
  have h4 := rcontract hc hκ hx
  have h5 : |x| = s.sign * x := by rw [← abs_of_nonneg hx, abs_mul, abs_sign, one_mul]
  have h6 : |a.mark s x t - a.edge s t| = |s.sign * a.mark s x t - s.sign * a.edge s t| := by
    rw [← mul_sub, abs_mul, abs_sign, one_mul]
  rw [h6, h1, h2, h5, abs_of_nonneg (by linarith)]
  linarith

theorem sum_sides (a : HalfPath) (w : Word) (t : ℝ≥0) :
    ∑ i, rr w i * a.edge (sd w i) t = tt w .left * a.edge .left t + tt w .right * a.edge .right t := by
  unfold tt
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : sd w i <;> simp

theorem Drv.sum_near (h : Drv a u W T) (hw : w.legal) (ht : t ≤ T) :
    |∑ i, rr w i * VV a w t i - (tt w .left * a.edge .left t + tt w .right * a.edge .right t)| ≤
      ∑ i, |rr w i| * |xx w i| := by
  rw [← sum_sides, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.mark_edge ht (sign_xx hw i)) (abs_nonneg _)

/-- The edge is at most the running maximum of the driver plus a diffusive term. -/
theorem Drv.edge_up (h : Drv a u W T) (ht : t ≤ T) {s : Side} {p κ : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ r ≤ T, s.sign * W r ≤ p) (hκ : (a.cap T : ℝ) ≤ κ) :
    0 ≤ s.sign * a.edge s t ∧ s.sign * a.edge s t ≤ p + (1 + 2 * Real.sqrt κ) := by
  have hc : Continuous fun r => s.sign * u r := continuous_const.mul h.c
  have hκ0 : (0 : ℝ) ≤ a.cap t := NNReal.coe_nonneg _
  have hle : (a.cap t : ℝ) ≤ a.cap T := by exact_mod_cast cap_mono h.val ht
  have hz : rightImg (fun r => s.sign * u r) 0 0 = 0 := rightImg_zero hc (by simp [h.z]) le_rfl
  rw [h.edge_eq (s := s) ht]
  constructor
  · have := rightImg_mono_time hc 0 le_rfl hκ0
    rwa [hz] at this
  · have h1 := rightImg_le_add hc (x := 0) (M := p) (ε := 1) le_rfl hκ0 one_pos (by rw [hz]; exact hp0)
      fun v hv => by
        obtain ⟨r, hr, rfl⟩ := exists_time h.val hv
        rw [h.eq r (hr.trans ht)]; exact hp r (hr.trans ht)
    have h2 : Real.sqrt ((a.cap t : ℝ) - 0) ≤ Real.sqrt κ := Real.sqrt_le_sqrt (by linarith)
    linarith

theorem two_ineq {A B p n C : ℝ} (hA : -1 < A) (hB : -1 < B) (hp : 0 ≤ p) (hn : 0 ≤ n)
    (h1 : (1 + A) * p ≤ C + max B 0 * n) (h2 : (1 + B) * n ≤ C + max A 0 * p) :
    p ≤ (1 + B + max B 0) * C / ((1 + A) * (1 + B) - max A 0 * max B 0) := by
  have hδ : 0 < (1 + A) * (1 + B) - max A 0 * max B 0 := by
    rcases le_total A 0 with hA0 | hA0
    · rw [max_eq_right hA0, zero_mul, sub_zero]; exact mul_pos (by linarith) (by linarith)
    · rcases le_total B 0 with hB0 | hB0
      · rw [max_eq_right hB0, mul_zero, sub_zero]; exact mul_pos (by linarith) (by linarith)
      · rw [max_eq_left hA0, max_eq_left hB0]; nlinarith
  rw [le_div_iff₀ hδ]
  have hb0 : 0 ≤ max B 0 := le_max_right _ _
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + B)
  have h4 := mul_le_mul_of_nonneg_left h2 hb0
  nlinarith

/-- **Growth.** A path whose capacity and first coefficient are bounded is bounded. -/
theorem grow (hw : w.legal) (K κ : ℝ) : ∃ R : ℝ, ∀ (a : HalfPath) (u : ℝ → ℝ) (W : ℝ≥0 → ℝ) (T : ℝ≥0),
    Drv a u W T → (a.cap T : ℝ) ≤ κ → (∀ t ≤ T, |Ap a w t (W t) 0| ≤ K) → ∀ t < T, ‖a.η t‖ ≤ R := by
  set D : ℝ := ∑ i, |rr w i| * |xx w i| with hD
  set c : ℝ := 1 + 2 * Real.sqrt κ with hc
  set A : ℝ := tt w .right / 2 with hAdef
  set B : ℝ := tt w .left / 2 with hBdef
  have hA : -1 < A := by rw [hAdef]; linarith [tt_gt hw .right]
  have hB : -1 < B := by rw [hBdef]; linarith [tt_gt hw .left]
  set C : ℝ := K + D / 2 + |A| * c + |B| * c with hC
  set p₀ : ℝ := (1 + B + max B 0) * C / ((1 + A) * (1 + B) - max A 0 * max B 0) with hp₀
  set n₀ : ℝ := (1 + A + max A 0) * C / ((1 + B) * (1 + A) - max B 0 * max A 0) with hn₀
  refine ⟨max p₀ n₀ + 3 * Real.sqrt κ, fun a u W T h hκ hAb t ht => ?_⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hκ0 : (0 : ℝ) ≤ κ := (NNReal.coe_nonneg _).trans hκ
  have hWc : ContinuousOn W (Icc 0 T) := by
    refine ((h.c.comp (NNReal.continuous_coe.comp (cap_cont h.val))).continuousOn).congr fun r hr => ?_
    exact (h.eq r hr.2).symm
  have hW0 : W 0 = 0 := by
    rw [← h.eq 0 zero_le, cap_zero h.val, NNReal.coe_zero, h.z]
  obtain ⟨t₁, ht₁, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMaxOn ⟨0, by simp⟩ hWc
  obtain ⟨t₂, ht₂, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_isMinOn ⟨0, by simp⟩ hWc
  have hp : ∀ r ≤ T, W r ≤ W t₁ := fun r hr => hmax ⟨zero_le, hr⟩
  have hn : ∀ r ≤ T, -W r ≤ -W t₂ := fun r hr => neg_le_neg (hmin ⟨zero_le, hr⟩)
  have hp0 : 0 ≤ W t₁ := by rw [← hW0]; exact hp 0 zero_le
  have hn0 : 0 ≤ -W t₂ := by have := hn 0 zero_le; rw [hW0] at this; linarith
  have hR := fun r (hr : r ≤ T) => h.edge_up hr (s := .right) hp0 (by simpa [Side.sign] using hp) hκ
  have hL := fun r (hr : r ≤ T) => h.edge_up hr (s := .left) hn0 (by simpa [Side.sign] using hn) hκ
  simp only [Side.sign, one_mul, neg_one_mul] at hR hL
  -- the driver equation, up to a bounded error
  have heq : ∀ r ≤ T, |W r + A * a.edge .right r + B * a.edge .left r| ≤ K + D / 2 := fun r hr => by
    have h1 := hAb r hr
    have h2 := h.sum_near hw hr
    unfold Ap AA at h1
    rw [abs_le] at h1 h2 ⊢
    rw [hAdef, hBdef]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have habs : ∀ (Z v p : ℝ), p ≤ v → v ≤ p + c → |Z * (v - p)| ≤ |Z| * c := fun Z v p h1 h2 => by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ v - p)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hmaxb : ∀ (Z v n : ℝ), 0 ≤ v → v ≤ n + c → 0 ≤ n → Z * v ≤ max Z 0 * n + |Z| * c :=
    fun Z v n h1 h2 h3 => by
      have h4 : max Z 0 ≤ |Z| := max_le (le_abs_self _) (abs_nonneg _)
      calc Z * v ≤ max Z 0 * v := mul_le_mul_of_nonneg_right (le_max_left _ _) h1
        _ ≤ max Z 0 * (n + c) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
        _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 hc0.le)
  have h1 : (1 + A) * W t₁ ≤ C + max B 0 * (-W t₂) := by
    have e1 := (abs_le.1 (heq t₁ ht₁.2)).2
    have e2 := (abs_le.1 (habs A (a.edge .right t₁) (W t₁) (h.mem t₁ ht₁.2).2 (hR t₁ ht₁.2).2)).1
    have e3 := hmaxb B (-a.edge .left t₁) (-W t₂) (hL t₁ ht₁.2).1 (hL t₁ ht₁.2).2 hn0
    rw [hC]; nlinarith
  have h2 : (1 + B) * (-W t₂) ≤ C + max A 0 * W t₁ := by
    have e1 := (abs_le.1 (heq t₂ ht₂.2)).1
    have e2 := (abs_le.1 (habs B (-a.edge .left t₂) (-W t₂) (neg_le_neg (h.mem t₂ ht₂.2).1)
      (hL t₂ ht₂.2).2)).1
    have e3 := hmaxb A (a.edge .right t₂) (W t₁) (hR t₂ ht₂.2).1 (hR t₂ ht₂.2).2 hp0
    rw [hC]; nlinarith
  have hpb := two_ineq hA hB hp0 hn0 h1 h2
  have hnb := two_ineq hB hA hn0 hp0 h2 h1
  have hWb : ∀ r ≤ T, |W r| ≤ max p₀ n₀ := fun r hr => by
    rw [abs_le]
    constructor
    · linarith [hn r hr, le_max_right p₀ n₀]
    · linarith [hp r hr, le_max_left p₀ n₀]
  -- the hull is bounded
  have hball : Kf a T ⊆ closedBall 0 (max p₀ n₀ + 3 * Real.sqrt κ) := by
    rw [h.hullE T le_rfl]
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (a.cap T)) with h0 | h0
    · rw [← h0, QuantumZipper.RS.fwdHull_zero_eq_empty h.c]
      exact empty_subset _
    · refine (QuantumZipper.CaraR.fwdHull_subset_closedBall h.c h0 (M := max p₀ n₀) fun v hv => ?_).trans
        (closedBall_subset_closedBall (by linarith [Real.sqrt_le_sqrt hκ]))
      obtain ⟨r, hr, rfl⟩ := exists_time h.val hv
      rw [h.eq r hr]; exact hWb r hr
  -- density of the times spent in the half-plane
  have hcl : t ∈ closure (Iio T ∩ (a.η ⁻¹' H)) := h.val.2.2.2.2.open_subset_closure_inter isOpen_Iio ht
  have hcls : IsClosed {t : ℝ≥0 | ‖a.η t‖ ≤ max p₀ n₀ + 3 * Real.sqrt κ} :=
    isClosed_le h.val.1.norm continuous_const
  refine (closure_minimal (fun r hr => ?_) hcls) hcl
  have h5 : a.η r ∈ Kf a T := ⟨hr.2, Or.inl (subset_closure ⟨r, ⟨zero_le, le_of_lt hr.1⟩, rfl⟩)⟩
  simpa using hball h5

end IGBlueprint.Lib.N29_4Fin
