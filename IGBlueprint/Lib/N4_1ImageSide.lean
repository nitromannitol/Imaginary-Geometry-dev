import IGBlueprint.Lib.N4_1ImageMass
import IGBlueprint.Lib.N4_1ImageCorr

/-!
# Node 4.1, the law of the image: one side of the real line at one time

`SideAt` lists what is known at one time about the images `VA`, `VB` of the marks of the two words
on one side. Then the weights of the marks at the driver are the same (`SideAt.thr`), and the two
drifts differ by a bounded quantity after multiplication by the derivative of the chart
(`SideAt.drift`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1

/-- The chart at one time. -/
structure LocAt (K lo up w W : ℝ) (g d h : ℝ → ℝ) : Prop where
  one : 1 ≤ K
  mem : w ∈ Ioo lo up
  dg : ∀ x ∈ Ioo lo up, HasDerivAt g (d x) x
  dd : ∀ x ∈ Ioo lo up, HasDerivAt d (h x) x
  bd : ∀ x ∈ Ioo lo up, K⁻¹ ≤ d x ∧ d x ≤ K ∧ |h x| ≤ K
  slope : ∀ x ∈ Ioo lo up, ∀ y ∈ Ioo lo up, x ≤ y → K⁻¹ * (y - x) ≤ g y - g x
  drv : g w = W

variable {K lo up w W : ℝ} {g d h : ℝ → ℝ}

theorem LocAt.pos (L : LocAt K lo up w W g d h) : 0 < K := by linarith [L.one]

theorem LocAt.gap (L : LocAt K lo up w W g d h) {V : ℝ} (hV : V ∈ Ioo lo up) :
    K⁻¹ * |V - w| ≤ |g V - W| := by
  have hKi : 0 < K⁻¹ := inv_pos.2 L.pos
  rw [← L.drv]
  rcases le_total w V with h | h
  · have h1 := L.slope w L.mem V hV h
    have h2 : 0 ≤ K⁻¹ * (V - w) := mul_nonneg hKi.le (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ V - w)]
    exact h1.trans (le_abs_self _)
  · have h1 := L.slope V hV w L.mem h
    have h2 : 0 ≤ K⁻¹ * (w - V) := mul_nonneg hKi.le (by linarith)
    rw [abs_of_nonpos (by linarith : V - w ≤ 0)]
    refine le_trans (by linarith) (neg_le_abs _)

/-- The poles of the two drifts cancel. -/
theorem LocAt.pole (L : LocAt K lo up w W g d h) {V : ℝ} (hV : V ∈ Ioo lo up) (hne : V ≠ w) :
    |(w - V)⁻¹ - d w * (W - g V)⁻¹| ≤ K ^ 2 := by
  have hK0 := L.pos
  have hseg : uIcc w V ⊆ Ioo lo up := (convex_Ioo lo up).ordConnected.uIcc_subset L.mem hV
  have hdb : ∀ y ∈ uIcc w V, |d y - d w| ≤ K * |V - w| := by
    intro y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ioo lo up) (f := d) (f' := h)
      (C := K) (fun z hz => (L.dd z hz).hasDerivWithinAt) (fun z hz => (L.bd z hz).2.2)
      (convex_Ioo _ _) L.mem (hseg hy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hK0.le)
  set m : ℝ → ℝ := fun y => g y - g w - d w * (y - w) with hm
  have hm' : ∀ y ∈ uIcc w V, HasDerivWithinAt m (d y - d w) (uIcc w V) y := fun y hy => by
    refine (((L.dg y (hseg hy)).sub_const (g w)).sub
      (((hasDerivAt_id' y).sub_const w).const_mul (d w))).congr_deriv ?_ |>.hasDerivWithinAt
    ring
  have hmV : |m V| ≤ K * |V - w| * |V - w| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hm' (C := K * |V - w|)
      (fun y hy => hdb y hy) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    have h0 : m w = 0 := by simp [hm]
    rw [h0, sub_zero] at this
    simpa [Real.norm_eq_abs] using this
  have h1 : 0 < |V - w| := abs_pos.2 (sub_ne_zero.2 hne)
  have h2 := L.gap hV
  have h3 : 0 < |g V - W| := lt_of_lt_of_le (mul_pos (inv_pos.2 hK0) h1) h2
  have e : (w - V)⁻¹ - d w * (W - g V)⁻¹ = -(m V / ((V - w) * (g V - W))) := by
    have a1 : V - w ≠ 0 := abs_pos.1 h1
    have a2 : g V - W ≠ 0 := abs_pos.1 h3
    have a3 : w - V ≠ 0 := fun h => a1 (by linarith)
    have a4 : W - g V ≠ 0 := fun h => a2 (by linarith)
    simp only [hm, L.drv]
    rw [show w - V = -(V - w) by ring, show W - g V = -(g V - W) by ring, inv_neg, inv_neg]
    field_simp
    ring
  rw [e, abs_neg, abs_div, abs_mul, div_le_iff₀ (mul_pos h1 h3)]
  calc |m V| ≤ K * |V - w| * |V - w| := hmV
    _ = K ^ 2 * (|V - w| * (K⁻¹ * |V - w|)) := by field_simp
    _ ≤ K ^ 2 * (|V - w| * |g V - W|) := by gcongr

/-- The total absolute weight. -/
def tm (m : Marks) : ℝ := ∑ i : Fin m.length, |(m.get i).2|

theorem tm_nonneg (m : Marks) : 0 ≤ tm m := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_msum_le {m : Marks} {F : ℝ → ℝ} {C : ℝ} (h : ∀ p ∈ m, |F p.1| ≤ C) :
    |msum m F| ≤ tm m * C := by
  unfold msum tm
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ (List.get_mem m i)) (abs_nonneg _)

theorem msum_add_distrib (m : Marks) (F G : ℝ → ℝ) :
    msum m (fun p => F p + G p) = msum m F + msum m G := by
  unfold msum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem msum_split (m : Marks) (n : ℝ → Prop) (F : ℝ → ℝ) :
    msum m F = msum m (fun p => if n p then F p else 0) +
      msum m (fun p => if n p then 0 else F p) := by
  rw [← msum_add_distrib]
  refine msum_congr fun p _ => ?_
  split_ifs <;> simp

/-- One side at one time. -/
structure SideAt (K lo up w W : ℝ) (g : ℝ → ℝ) (mA mB : Marks) (nA nB : ℝ → Prop) (κ VA VB : ℝ → ℝ) :
    Prop where
  near : ∀ p ∈ mA, nA p.1 → VA p.1 ∈ Ioo lo up ∧ g (VA p.1) = VB (κ p.1)
  farA : ∀ p ∈ mA, ¬ nA p.1 → K⁻¹ ≤ |w - VA p.1|
  farB : ∀ p ∈ mB, ¬ nB p.1 → K⁻¹ * K⁻¹ ≤ |W - VB p.1|
  mass : ∀ φ : ℝ → ℝ, msum mA (fun p => if nA p then φ (κ p) else 0) =
    msum mB (fun p => if nB p then φ p else 0)

variable {mA mB : Marks} {nA nB : ℝ → Prop} {κ VA VB : ℝ → ℝ}

theorem SideAt.eq_iff (L : LocAt K lo up w W g d h) (H : SideAt K lo up w W g mA mB nA nB κ VA VB)
    {p : ℝ × ℝ} (hp : p ∈ mA) (hn : nA p.1) : VA p.1 = w ↔ VB (κ p.1) = W := by
  obtain ⟨h1, h2⟩ := H.near p hp hn
  rw [← h2]
  constructor
  · intro h; rw [h, L.drv]
  · intro h
    have h3 := L.gap h1
    rw [h, sub_self, abs_zero] at h3
    have h4 : |VA p.1 - w| ≤ 0 := by
      by_contra hc
      have := mul_pos (inv_pos.2 L.pos) (not_le.1 hc)
      linarith
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h4 (abs_nonneg _)))

/-- **The marks at the driver have the same weights.** -/
theorem SideAt.thr (L : LocAt K lo up w W g d h) (H : SideAt K lo up w W g mA mB nA nB κ VA VB) :
    msum mA (fun p => if VA p = w then 1 else 0) = msum mB (fun p => if VB p = W then 1 else 0) := by
  have hKi : 0 < K⁻¹ := inv_pos.2 L.pos
  rw [msum_split mA nA, msum_split mB nB]
  have hA : msum mA (fun p => if nA p then 0 else if VA p = w then 1 else 0) = msum mA (fun _ => 0) :=
    msum_congr fun p hp => by
      by_cases hn : nA p.1
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn, ite_eq_right fun h => ?_]
        have := H.farA p hp hn
        rw [h, sub_self, abs_zero] at this
        linarith
  have hB : msum mB (fun p => if nB p then 0 else if VB p = W then 1 else 0) = msum mB (fun _ => 0) :=
    msum_congr fun p hp => by
      by_cases hn : nB p.1
      · rw [ite_eq_left hn]
      · rw [ite_eq_right hn, ite_eq_right fun h => ?_]
        have := H.farB p hp hn
        rw [h, sub_self, abs_zero] at this
        have := mul_pos hKi hKi
        linarith
  have h0 : ∀ m : Marks, msum m (fun _ => 0) = 0 := fun m => by simp [msum]
  rw [hA, hB, h0, h0, ← H.mass fun p => if VB p = W then 1 else 0]
  congr 1
  refine msum_congr fun p hp => ?_
  by_cases hn : nA p.1
  · rw [ite_eq_left hn, ite_eq_left hn]
    simp only [H.eq_iff L hp hn]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- **The two drifts of one side differ by a bounded quantity.** -/
theorem SideAt.drift (L : LocAt K lo up w W g d h)
    (H : SideAt K lo up w W g mA mB nA nB κ VA VB) (hne : ∀ p ∈ mA, VA p.1 ≠ w) :
    |msum mA (fun p => (w - VA p)⁻¹) - d w * msum mB (fun p => (W - VB p)⁻¹)| ≤
      tm mA * (2 * K ^ 2) + K * (tm mB * K ^ 2) := by
  have hK := L.one
  have hK0 := L.pos
  have hKi : 0 < K⁻¹ := inv_pos.2 hK0
  have hdw := L.bd w L.mem
  rw [msum_split mA nA, msum_split mB nB, ← H.mass fun p => (W - VB p)⁻¹]
  have e : msum mA (fun p => if nA p then (w - VA p)⁻¹ else 0) +
        msum mA (fun p => if nA p then 0 else (w - VA p)⁻¹) -
      d w * (msum mA (fun p => if nA p then (W - VB (κ p))⁻¹ else 0) +
        msum mB (fun p => if nB p then 0 else (W - VB p)⁻¹)) =
      msum mA (fun p => (if nA p then (w - VA p)⁻¹ - d w * (W - VB (κ p))⁻¹ else 0) +
        (if nA p then 0 else (w - VA p)⁻¹)) -
      d w * msum mB (fun p => if nB p then 0 else (W - VB p)⁻¹) := by
    rw [msum_add_distrib]
    have : msum mA (fun p => if nA p then (w - VA p)⁻¹ - d w * (W - VB (κ p))⁻¹ else 0) =
        msum mA (fun p => if nA p then (w - VA p)⁻¹ else 0) -
          d w * msum mA (fun p => if nA p then (W - VB (κ p))⁻¹ else 0) := by
      unfold msum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hn : nA (mA.get i).1
      · simp only [hn, ↓reduceIte]; ring
      · simp only [hn, ↓reduceIte]; ring
    rw [this]; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add (abs_msum_le fun p hp => ?_) ?_)
  · by_cases hn : nA p.1
    · rw [ite_eq_left hn, ite_eq_left hn, add_zero]
      obtain ⟨h1, h2⟩ := H.near p hp hn
      rw [← h2]
      refine (L.pole h1 (hne p hp)).trans ?_
      have : 0 ≤ K ^ 2 := by positivity
      linarith
    · rw [ite_eq_right hn, ite_eq_right hn, zero_add, abs_inv]
      calc |w - VA p.1|⁻¹ ≤ (K⁻¹)⁻¹ := inv_anti₀ hKi (H.farA p hp hn)
        _ = K := inv_inv K
        _ ≤ 2 * K ^ 2 := by nlinarith
  · rw [abs_mul]
    have h1 : |d w| ≤ K := abs_le.2 ⟨by linarith [hdw.1], hdw.2.1⟩
    refine mul_le_mul h1 (abs_msum_le fun p hp => ?_) (abs_nonneg _) hK0.le
    by_cases hn : nB p.1
    · rw [ite_eq_left hn, abs_zero]; positivity
    · rw [ite_eq_right hn, abs_inv]
      calc |W - VB p.1|⁻¹ ≤ (K⁻¹ * K⁻¹)⁻¹ := inv_anti₀ (mul_pos hKi hKi) (H.farB p hp hn)
        _ = K ^ 2 := by field_simp

end IGBlueprint.Lib.N4_1Image
