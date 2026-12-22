import IGBlueprint.Lib.ExtBeffaraSums

/-!
# The occupation event has probability bounded below

`Ev c L W y N` says that the occupation sum is large and the energy sum is not too large. Its
probability is bounded below uniformly in the height `y`, and so is that of `Often`, the event that
it occurs for infinitely many heights of a fixed sequence.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart InteractingSLE
  UnzipInvariance

/-- The occupation event. -/
def Ev (κ r δ Λ c L : ℝ) (W : ℝ → ℝ) (y : ℝ) (N : ℕ) : Prop :=
  ENNReal.ofReal (c * (N * y ^ rsZeta κ r)) ≤ occ Λ δ (rsLam κ r) W y N ∧
    ene Λ δ (rsLam κ r) W y N ≤ ENNReal.ofReal (L * (N * y ^ rsZeta κ r) ^ 2)

/-- The sequence of heights. -/
def hgt (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The sequence of grid sizes. -/
def siz (κ r : ℝ) (n : ℕ) : ℕ := ⌈hgt n ^ (-(rsLam κ r + rsZeta κ r))⌉₊

/-- The occupation event occurs at infinitely many heights. -/
def Often (κ r δ Λ c L : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, Ev κ r δ Λ c L W (hgt n) (siz κ r n)

theorem hgt_pos (n : ℕ) : 0 < hgt n := by unfold hgt; positivity

theorem hgt_le_one (n : ℕ) : hgt n ≤ 1 := by
  unfold hgt
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem siz_pos (κ r : ℝ) (n : ℕ) : 0 < siz κ r n :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (hgt_pos n) _)

theorem grid_add_le {N i j : ℕ} (hj : j < N) (hij : i ≤ j) :
    grid N i + ((j - i : ℕ) : ℝ) / N ≤ 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have e : grid N j = grid N i + ((j - i : ℕ) : ℝ) / N := by
    unfold grid; rw [Nat.cast_sub hij]; field_simp; ring
  rw [← e]; exact (grid_mem hj).2

/-- The occupation event only depends on the driver on `[0, 2]`. -/
theorem ev_congr {κ r δ Λ c L : ℝ} {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hW' : Continuous W') (hW0' : W' 0 = 0) (h : EqOn W W' (Icc 0 2)) {y : ℝ} (hy : 0 < y) (N : ℕ) :
    Ev κ r δ Λ c L W y N ↔ Ev κ r δ Λ c L W' y N := by
  have hd : ∀ i ∈ Finset.range N, dens Λ δ (rsLam κ r) W y (grid N i) =
      dens Λ δ (rsLam κ r) W' y (grid N i) := fun i hi => by
    have hg := grid_mem (Finset.mem_range.1 hi)
    exact dens_congr hW hW0 hW' hW0' hy (by linarith [hg.1])
      (h.mono (Icc_subset_Icc_right hg.2))
  have h1 : occ Λ δ (rsLam κ r) W y N = occ Λ δ (rsLam κ r) W' y N := Finset.sum_congr rfl hd
  have h2 : ene Λ δ (rsLam κ r) W y N = ene Λ δ (rsLam κ r) W' y N := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    unfold pairT
    split_ifs with hij
    swap
    · rfl
    have hg := grid_mem (Finset.mem_range.1 hi)
    have hg2 := grid_add_le (Finset.mem_range.1 hj) hij
    have hs : 0 ≤ ((j - i : ℕ) : ℝ) / N := by positivity
    have he : EqOn (shiftDrive W (grid N i)) (shiftDrive W' (grid N i))
        (Icc 0 (((j - i : ℕ) : ℝ) / N)) := fun u hu => by
      simp only [shiftDrive]
      rw [h ⟨by linarith [hg.1, hu.1], by linarith [hu.2]⟩, h ⟨by linarith [hg.1], hg.2⟩]
    unfold pairW
    rw [hd i hi, dens_congr (continuous_shiftDrive hW _) (shiftDrive_zero _ _)
      (continuous_shiftDrive hW' _) (shiftDrive_zero _ _) hy hs he,
      fwdMapInv_congr (continuous_shiftDrive hW _) (shiftDrive_zero _ _)
      (continuous_shiftDrive hW' _) (shiftDrive_zero _ _) hs he (mulI_mem hy)]
  unfold Ev
  rw [h1, h2]

theorem often_congr {κ r δ Λ c L : ℝ} {W W' : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    (hW' : Continuous W') (hW0' : W' 0 = 0) (h : EqOn W W' (Icc 0 2)) :
    Often κ r δ Λ c L W ↔ Often κ r δ Λ c L W' :=
  forall_congr' fun _ => exists_congr fun n => and_congr_right fun _ =>
    ev_congr hW hW0 hW' hW0' h (hgt_pos n) _

section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}

theorem measurable_occ (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (κ Λ δ a : ℝ) {y : ℝ} (hy : 0 < y) (N : ℕ) :
    Measurable fun ω => occ Λ δ a (drive κ B ω) y N :=
  Finset.measurable_fun_sum _ fun i hi => measurable_dens hBm hBc hB0 κ Λ δ a hy
    (by linarith [(grid_mem (Finset.mem_range.1 hi)).1])

theorem measurable_pairT (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (κ Λ δ a : ℝ) {y : ℝ} (hy : 0 < y) {N i : ℕ} (hi : i < N) (j : ℕ) :
    Measurable fun ω => pairT Λ δ a (drive κ B ω) y N i j := by
  unfold pairT
  split_ifs
  · exact measurable_pairW hBm hBc hB0 κ Λ δ a
      (⟨grid N i, by linarith [(grid_mem hi).1]⟩ : ℝ≥0) hy (by positivity)
  · exact measurable_const

theorem measurable_ene (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (κ Λ δ a : ℝ) {y : ℝ} (hy : 0 < y) (N : ℕ) :
    Measurable fun ω => ene Λ δ a (drive κ B ω) y N :=
  Finset.measurable_fun_sum _ fun i hi => Finset.measurable_fun_sum _ fun j _ =>
    measurable_pairT hBm hBc hB0 κ Λ δ a hy (Finset.mem_range.1 hi) j

theorem measurableSet_ev (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (κ r δ Λ c L : ℝ) {y : ℝ} (hy : 0 < y) (N : ℕ) :
    MeasurableSet {ω | Ev κ r δ Λ c L (drive κ B ω) y N} :=
  (measurableSet_le measurable_const (measurable_occ hBm hBc hB0 κ Λ δ _ hy N)).inter
    (measurableSet_le (measurable_ene hBm hBc hB0 κ Λ δ _ hy N) measurable_const)

theorem measurableSet_often (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hB0 : ∀ ω, B 0 ω = 0) (κ r δ Λ c L : ℝ) :
    MeasurableSet {ω | Often κ r δ Λ c L (drive κ B ω)} := by
  have e : {ω | Often κ r δ Λ c L (drive κ B ω)} =
      ⋂ m : ℕ, ⋃ n : ℕ, ⋃ _ : n ≥ m, {ω | Ev κ r δ Λ c L (drive κ B ω) (hgt n) (siz κ r n)} := by
    ext ω; simp [Often]
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_ev hBm hBc hB0 κ r δ Λ c L (hgt_pos n) _

end

/-- A shifted sum of nonnegative terms. -/
theorem sum_shift_le {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (N i : ℕ) :
    ∑ j ∈ Finset.range N, (if i ≤ j then u (j - i) else 0) ≤ ∑ k ∈ Finset.range N, u k := by
  rw [← Finset.sum_filter]
  have hinj : ∀ a ∈ (Finset.range N).filter (i ≤ ·), ∀ b ∈ (Finset.range N).filter (i ≤ ·),
      a - i = b - i → a = b := fun a ha b hb h => by
    simp only [Finset.mem_filter] at ha hb; omega
  rw [← Finset.sum_image (f := u) (g := fun j => j - i) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hu k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hk ⊢
  omega

variable {κ r δ Λ : ℝ}

/-- **Mean of the energy sum.** -/
theorem Par.ene_le (hp : Par κ r δ Λ) : ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}, IsBrownianReal B P → (∀ ω, Continuous (B · ω)) →
      (∀ t, Measurable (B t)) → (∀ ω, B 0 ω = 0) → ∀ (y : ℝ) (N : ℕ), 0 < y → y ≤ 1 → 0 < N →
      y ^ (-(rsLam κ r + rsZeta κ r)) ≤ N →
      ∫⁻ ω, ene Λ δ (rsLam κ r) (drive κ B ω) y N ∂P ≤
        ENNReal.ofReal (C * (N * y ^ rsZeta κ r) ^ 2) := by
  obtain ⟨C, hC, h⟩ := hp.pair
  set q := (rsLam κ r + rsZeta κ r) / (2 - 2 * δ) with hq
  have hδ : 0 < 2 - 2 * δ := by linarith [hp.hδ1]
  have hq0 : 0 ≤ q := div_nonneg (add_pos (lam_pos hp.hκ hp.hκ8 hp.hr0 hp.hr)
    (zeta_pos hp.hκ hp.hκ8 hp.hr0 hp.hr)).le hδ.le
  have hq1 : q < 1 := (div_lt_one hδ).2 hp.hq
  have hq2 : 0 < 1 - q := by linarith
  refine ⟨C * (1 / (1 - q) + 1), by positivity, ?_⟩
  intro Ω _ P B hB hBc hBm hB0 y N hy hy1 hN hyN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set Y := y ^ rsZeta κ r with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hy _
  set u : ℕ → ℝ := fun k => if k = 0 then C * Y * y ^ (-rsLam κ r) else
    C * Y ^ 2 * ((k : ℝ) / N) ^ (-q) with hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => by rw [hu]; simp only; split_ifs <;> positivity
  have hdiag : y ^ (-rsLam κ r) ≤ Y * N := by
    have : y ^ (-rsLam κ r) = Y * y ^ (-(rsLam κ r + rsZeta κ r)) := by
      rw [hY, ← Real.rpow_add hy]; congr 1; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hyN hY0.le
  have husum : ∑ k ∈ Finset.range N, u k ≤ C * (1 / (1 - q) + 1) * Y ^ 2 * N := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h1 : ∑ k ∈ Finset.range n, u (k + 1) =
        C * Y ^ 2 * ((n + 1 : ℕ) : ℝ) ^ q * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hu]; simp only [Nat.succ_ne_zero, if_false]
      rw [Real.div_rpow (by positivity) hN'.le, Real.rpow_neg hN'.le]
      have := (Real.rpow_pos_of_pos hN' q).ne'
      field_simp
    have h2 := sum_rpow_neg_le hq0 hq1 n
    have h3 : (n : ℝ) ^ (1 - q) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - q) :=
      Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hq2.le
    have h4 : ((n + 1 : ℕ) : ℝ) ^ q * (((n + 1 : ℕ) : ℝ) ^ (1 - q) / (1 - q)) =
        ((n + 1 : ℕ) : ℝ) / (1 - q) := by
      rw [← mul_div_assoc, ← Real.rpow_add hN']; simp
    have h5 : u 0 = C * Y * y ^ (-rsLam κ r) := by rw [hu]; simp
    rw [h1, h5]
    calc _ ≤ C * Y ^ 2 * (((n + 1 : ℕ) : ℝ) ^ q * (((n + 1 : ℕ) : ℝ) ^ (1 - q) / (1 - q))) +
          C * Y * (Y * ((n + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc (C * Y ^ 2)]
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by rw [h4]; ring
  have hterm : ∀ i < N, ∀ j < N, ∫⁻ ω, pairT Λ δ (rsLam κ r) (drive κ B ω) y N i j ∂P ≤
      ENNReal.ofReal (if i ≤ j then u (j - i) else 0) := by
    intro i hi j hj
    unfold pairT
    split_ifs with hij
    swap
    · simp
    have hb := h hB hBc hBm hB0 y (grid N i) hy hy1 (grid_mem hi)
    rw [hu]; simp only
    split_ifs with h0
    · rw [h0, Nat.cast_zero, zero_div]; exact hb.2
    · exact hb.1 _ (div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) hN')
  unfold ene
  rw [lintegral_finsetSum _ fun i hi => Finset.measurable_fun_sum _ fun j _ =>
    measurable_pairT hBm hBc hB0 κ Λ δ _ hy (Finset.mem_range.1 hi) j]
  have hi : ∀ i ∈ Finset.range N, ∫⁻ ω, ∑ j ∈ Finset.range N,
      pairT Λ δ (rsLam κ r) (drive κ B ω) y N i j ∂P ≤
        ENNReal.ofReal (C * (1 / (1 - q) + 1) * Y ^ 2 * N) := by
    intro i hi
    rw [lintegral_finsetSum _ fun j _ =>
      measurable_pairT hBm hBc hB0 κ Λ δ _ hy (Finset.mem_range.1 hi) j]
    refine (Finset.sum_le_sum fun j hj =>
      hterm i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs; exacts [hu0 _, le_rfl]]
    exact ENNReal.ofReal_le_ofReal ((sum_shift_le hu0 N i).trans husum)
  refine (Finset.sum_le_sum hi).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hN'.le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **The occupation event has probability bounded below.** -/
theorem Par.often (hp : Par κ r δ Λ) : ∃ c L p : ℝ, 0 < c ∧ 0 < L ∧ 0 < p ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ},
      IsBrownianReal B P → (∀ ω, Continuous (B · ω)) → (∀ t, Measurable (B t)) →
      (∀ ω, B 0 ω = 0) → ENNReal.ofReal p ≤ P {ω | Often κ r δ Λ c L (drive κ B ω)} := by
  obtain ⟨C, hC, hE⟩ := hp.ene_le
  obtain ⟨c, hc, hZ⟩ := hp.lower
  have ha := lam_pos hp.hκ hp.hκ8 hp.hr0 hp.hr
  have hΛ : 0 ≤ Λ := zero_le_one.trans hp.hΛ
  set M : ℝ := 2 * (pairC * (2 * (Λ * 3 ^ (1 - δ)) + 3)) ^ rsLam κ r with hM
  have hM0 : 0 < M := by have := pairC_pos; positivity
  refine ⟨c / 2, M * (4 * C / c) ^ 2, c ^ 2 / (16 * M * C), by positivity, by positivity,
    by positivity, ?_⟩
  intro Ω _ P _ B hB hBc hBm hB0
  set A : ℕ → Set Ω := fun n =>
    {ω | Ev κ r δ Λ (c / 2) (M * (4 * C / c) ^ 2) (drive κ B ω) (hgt n) (siz κ r n)} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_ev hBm hBc hB0 κ r δ Λ _ _ (hgt_pos n) _
  have hAP : ∀ n, ENNReal.ofReal (c ^ 2 / (16 * M * C)) ≤ P (A n) := by
    intro n
    have hy := hgt_pos n
    have hy1 := hgt_le_one n
    set y := hgt n
    set N := siz κ r n
    have hN : 0 < N := siz_pos κ r n
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set X := (N : ℝ) * y ^ rsZeta κ r with hX
    have hX0 : 0 < X := by positivity
    have h1 := second_moment (P := P) (measurable_occ hBm hBc hB0 κ Λ δ (rsLam κ r) hy N)
      (measurable_ene hBm hBc hB0 κ Λ δ (rsLam κ r) hy N) hM0 (C := C * X ^ 2) (by positivity)
      (c := c * X) (by positivity)
      (fun ω => occ_sq_le_const ha.le hΛ hp.hδ1 (continuous_drive_path (hBc ω))
        (drive_zero (hB0 ω)) hy hy1 N) ?_
      (hE hB hBc hBm hB0 y N hy hy1 hN (Nat.le_ceil _))
    · have e1 : (c * X) ^ 2 / (16 * M * (C * X ^ 2)) = c ^ 2 / (16 * M * C) := by field_simp
      have e2 : M * (4 * (C * X ^ 2) / (c * X)) ^ 2 = M * (4 * C / c) ^ 2 * X ^ 2 := by field_simp
      have e3 : c * X / 2 = c / 2 * X := by ring
      rw [e1, e2, e3] at h1
      exact h1
    · unfold occ
      rw [lintegral_finsetSum _ fun i hi => measurable_dens hBm hBc hB0 κ Λ δ _ hy
        (by linarith [(grid_mem (Finset.mem_range.1 hi)).1])]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i hi =>
        hZ hB hBc hBm hB0 y (grid N i) hy hy1 (grid_mem (Finset.mem_range.1 hi)))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul hN'.le]
      congr 1; rw [hX]; ring
  have e : {ω | Often κ r δ Λ (c / 2) (M * (4 * C / c) ^ 2) (drive κ B ω)} =
      ⋂ m : ℕ, ⋃ n ≥ m, A n := by
    ext ω; simp [Often, hA]
  rw [e]
  have hanti : Antitone fun m : ℕ => ⋃ n ≥ m, A n := fun m m' h =>
    biUnion_mono (fun n hn => le_trans h hn) fun _ _ => subset_rfl
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := fun m : ℕ => ⋃ n ≥ m, A n)
    (fun m => (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hAm n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  exact ge_of_tendsto' ht fun m => (hAP m).trans (measure_mono (subset_biUnion_of_mem (u := A)
    (show m ∈ {n | n ≥ m} by simp)))

end IGBlueprint.Lib.ExtBeffara
