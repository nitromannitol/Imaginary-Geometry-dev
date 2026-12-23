import IGBlueprint.Lib.N29_4FinChain

/-! # Node 29.4: edges and marks in the capacity clock -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
local notation "QH" => QuantumZipper.H

variable {a : HalfPath} {u : ℝ → ℝ} {W : ℝ≥0 → ℝ} {T : ℝ≥0} {w : Word} {r : ℝ≥0 → ℝ≥0} {κ : ℝ≥0}

theorem edge_fl (ha : a.valid) (s : Side) (r t : ℝ≥0) (h : a.cap r = a.cap t) :
    a.edge s r = a.edge s t := by
  obtain ⟨c, -, hc⟩ := ((n29_3 a ha).2.2.2.2.2.1 s).2.1
  rw [hc]; simp only [Function.comp, h]

theorem VV_fl (ha : a.valid) (hw : w.legal) (i : Ix w) (r t : ℝ≥0) (h : a.cap r = a.cap t) :
    VV a w r i = VV a w t i := by
  obtain ⟨c, -, hc⟩ := (((n29_3 a ha).2.2.2.2.2.1 (sd w i)).2.2.2 _ (sign_xx hw i)).2.1
  unfold VV
  rw [hc]; simp only [Function.comp, h]

/-- A time change `r` that runs the capacity at unit speed up to `κ`. -/
structure Clk (a : HalfPath) (u : ℝ → ℝ) (W : ℝ≥0 → ℝ) (T : ℝ≥0) (r : ℝ≥0 → ℝ≥0) (κ : ℝ≥0) : Prop where
  drv : Drv a u W T
  mono : Monotone r
  le : ∀ v, r v ≤ T
  cap : ∀ v, a.cap (r v) = min v κ

theorem Clk.surj (h : Clk a u W T r κ) {s t : ℝ≥0} (hst : s ≤ t) {v : ℝ}
    (hv : v ∈ Icc (a.cap (r s) : ℝ) (a.cap (r t))) : ∃ y ∈ Icc s t, (a.cap (r y) : ℝ) = v := by
  rw [h.cap, h.cap] at hv
  have hv0 : 0 ≤ v := (NNReal.coe_nonneg _).trans hv.1
  lift v to ℝ≥0 using hv0
  have h1 : min s κ ≤ v := by exact_mod_cast hv.1
  have h2 : v ≤ min t κ := by exact_mod_cast hv.2
  refine ⟨max s v, ⟨le_max_left _ _, max_le hst (h2.trans (min_le_left _ _))⟩, ?_⟩
  rw [h.cap]
  congr 1
  rcases le_total s κ with hs | hs
  · rw [min_eq_left hs] at h1
    rw [max_eq_right h1, min_eq_left (h2.trans (min_le_right _ _))]
  · rw [min_eq_right hs] at h1
    have : v = κ := le_antisymm (h2.trans (min_le_right _ _)) h1
    rw [this, max_eq_left hs, min_eq_right hs]

theorem Clk.cap_mono (h : Clk a u W T r κ) {s t : ℝ≥0} (hst : s ≤ t) :
    (a.cap (r s) : ℝ) ≤ a.cap (r t) := by exact_mod_cast N29_4Fin.cap_mono h.drv.val (h.mono hst)

/-- One cell of `(R - W) dR = 2 dt` for either edge. -/
theorem Clk.cell (h : Clk a u W T r κ) (σ : Side) {s t : ℝ≥0} (hst : s ≤ t) {η : ℝ}
    (hη : ∀ y ∈ Icc s t, |(σ.sign * a.edge σ (r y) - σ.sign * W (r y)) -
      (σ.sign * a.edge σ (r t) - σ.sign * W (r t))| ≤ η) :
    |(σ.sign * a.edge σ (r t) - σ.sign * W (r t)) *
        (σ.sign * a.edge σ (r t) - σ.sign * a.edge σ (r s)) -
        2 * ((a.cap (r t) : ℝ) - a.cap (r s))| ≤
      η * (σ.sign * a.edge σ (r t) - σ.sign * a.edge σ (r s)) := by
  have hc : Continuous fun v => σ.sign * u v := continuous_const.mul h.drv.c
  have h1 := rcell (x := 0) hc (NNReal.coe_nonneg (a.cap (r s))) (h.cap_mono hst) (η := η) fun v hv => by
    obtain ⟨y, hy, rfl⟩ := h.surj hst hv
    rw [← h.drv.edge_eq (h.le y), ← h.drv.edge_eq (h.le t), h.drv.eq _ (h.le y), h.drv.eq _ (h.le t)]
    exact hη y hy
  rwa [← h.drv.edge_eq (h.le t), ← h.drv.edge_eq (h.le s), h.drv.eq _ (h.le t)] at h1

theorem Clk.cell2 (h : Clk a u W T r κ) {s t : ℝ≥0} (hst : s ≤ t) {η : ℝ}
    (hη : ∀ y ∈ Icc s t, |(a.edge .right (r y) - W (r y)) - (a.edge .right (r t) - W (r t))| ≤ η ∧
      |(W (r y) - a.edge .left (r y)) - (W (r t) - a.edge .left (r t))| ≤ η) :
    |(a.edge .right (r t) - W (r t)) * (a.edge .right (r t) - a.edge .right (r s)) -
        (W (r t) - a.edge .left (r t)) * (a.edge .left (r s) - a.edge .left (r t))| ≤
      η * ((a.edge .right (r t) - a.edge .right (r s)) + (a.edge .left (r s) - a.edge .left (r t))) := by
  have h1 := h.cell .right hst (η := η) (by simpa [Side.sign] using fun y h1 h2 => (hη y ⟨h1, h2⟩).1)
  have h2 := h.cell .left hst (η := η) fun y hy => by
    have := (hη y hy).2
    simp only [Side.sign]
    rw [show (-1 * a.edge .left (r y) - -1 * W (r y)) - (-1 * a.edge .left (r t) - -1 * W (r t)) =
      (W (r y) - a.edge .left (r y)) - (W (r t) - a.edge .left (r t)) by ring]
    exact this
  simp only [Side.sign, one_mul] at h1 h2
  rw [show (-1 * a.edge .left (r t) - -1 * W (r t)) * (-1 * a.edge .left (r t) - -1 * a.edge .left (r s)) =
      (W (r t) - a.edge .left (r t)) * (a.edge .left (r s) - a.edge .left (r t)) by ring,
    show -1 * a.edge .left (r t) - -1 * a.edge .left (r s) = a.edge .left (r s) - a.edge .left (r t) by ring] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- The width of the hull image is at least the square root of the clock. -/
theorem Clk.width (h : Clk a u W T r κ) (t : ℝ≥0) :
    Real.sqrt (min t κ : ℝ≥0) ≤ a.edge .right (r t) - a.edge .left (r t) := by
  have h1 := h.drv.edge_eq (s := .right) (h.le t)
  have h2 := h.drv.edge_eq (s := .left) (h.le t)
  simp only [Side.sign, one_mul, neg_one_mul] at h1 h2
  have h3 := rightImg_add_rightImg_neg_ge h.drv.c 0 0 (NNReal.coe_nonneg (a.cap (r t)))
  rw [← h1, ← h2] at h3
  rw [h.cap] at h3
  linarith [Real.sqrt_nonneg ((min t κ : ℝ≥0) : ℝ)]

/-- Marks away from the driver are Lipschitz in the clock. -/
theorem Clk.lip (h : Clk a u W T r κ) (hw : w.legal) (i : Ix w) {c : ℝ} (hc : 0 < c)
    (hd : ∀ y ≤ T, c ≤ |VV a w y i - W y|) {s t : ℝ≥0} (hst : s ≤ t) :
    |VV a w (r t) i - VV a w (r s) i| ≤ 2 / c * ((min t κ : ℝ≥0) - (min s κ : ℝ≥0)) := by
  set σ := sd w i with hσ
  have huc : Continuous fun v => σ.sign * u v := continuous_const.mul h.drv.c
  have he : ∀ y ≤ T, σ.sign * VV a w y i = rightImg (fun v => σ.sign * u v) (σ.sign * xx w i) (a.cap y) :=
    fun y hy => h.drv.mark_eq hy (sign_xx hw i)
  have h1 := rlip (x := σ.sign * xx w i) huc (NNReal.coe_nonneg (a.cap (r s))) (h.cap_mono hst) hc
    fun v hv => by
      obtain ⟨y, hy, rfl⟩ := h.surj hst hv
      have h2 := le_rightImg huc (σ.sign * xx w i) (NNReal.coe_nonneg (a.cap (r y)))
      rw [← he _ (h.le y), h.drv.eq _ (h.le y)] at h2 ⊢
      have h3 : σ.sign * VV a w (r y) i - σ.sign * W (r y) = |VV a w (r y) i - W (r y)| := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ σ.sign * VV a w (r y) i - σ.sign * W (r y)), ← mul_sub,
          abs_mul, abs_sign, one_mul]
      rw [h3]; exact hd _ (h.le y)
  rw [← he _ (h.le t), ← he _ (h.le s), ← mul_sub, abs_mul, abs_sign, one_mul, h.cap, h.cap] at h1
  exact h1

/-- The marks at the origin travel with the edges. -/
theorem sum_split (ha : a.valid) (w : Word) (t : ℝ≥0) : ∑ i, rr w i * VV a w t i =
    ∑ i, (if xx w i = 0 then 0 else rr w i) * VV a w t i +
      (t0 w .left * a.edge .left t + t0 w .right * a.edge .right t) := by
  unfold t0
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : xx w i = 0
  · have : VV a w t i = a.edge (sd w i) t := by unfold VV; rw [hx, mark_zero ha]
    rw [this]
    cases h : sd w i <;> simp [hx]
  · simp [hx]

end IGBlueprint.Lib.N29_4Fin
