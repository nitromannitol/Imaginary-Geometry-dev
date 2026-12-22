import IGBlueprint.Lib.N25_5Fin

/-!
# Node 37.2: fields which vanish at the bank of a half disk

`Nice r X`: the averages of the field `X` against the bank tests of a countable family tend to zero, and the averages over balls
of radius comparable to the height are square integrable on smaller half disks. This is a Borel condition on `X`
(`measurableSet_nice`), it is stable under differences (`Nice.sub`), and a harmonic field with it has an odd reflection
(`oddAcross_of_nice`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib LQGMetric N25_5Fin N26_2 N26_6

/-- The part of the half disk of radius `r` with heights in one dyadic range, off the outer circle. -/
def band (r : ℝ) (n i : ℕ) : Set ℂ :=
  {w | r * (1/2) ^ (i + 1) ≤ w.im ∧ w.im ≤ r * (1/2) ^ i ∧ ‖w‖ ≤ r * ((n + 1) / (n + 2))}

/-- The radius of the averages in a band. -/
def brad (r : ℝ) (n i : ℕ) : ℝ := r * (1/2) ^ i / (8 * (n + 2))

variable {r : ℝ}

theorem brad_pos (hr : 0 < r) (n i : ℕ) : 0 < brad r n i := by unfold brad; positivity

theorem isCompact_band (r : ℝ) (n i : ℕ) : IsCompact (band r n i) := by
  refine (isCompact_closedBall (0 : ℂ) (r * ((n + 1) / (n + 2)))).of_isClosed_subset ?_ fun w hw =>
    mem_closedBall_zero_iff.2 hw.2.2
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le Complex.continuous_im continuous_const).inter (isClosed_le continuous_norm continuous_const))

/-- Numbers for one band. -/
theorem band_num (hr : 0 < r) {n i : ℕ} {w : ℂ} (hw : w ∈ band r n i) :
    4 * (n + 2) * brad r n i ≤ w.im ∧ w.im ≤ 8 * (n + 2) * brad r n i ∧ ‖w‖ + 8 * brad r n i ≤ r := by
  have h2 : (0 : ℝ) < n + 2 := by positivity
  have h3 : 8 * (n + 2) * brad r n i = r * (1/2) ^ i := by unfold brad; field_simp
  have h4 : ((1 : ℝ)/2) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h5 : 8 * brad r n i ≤ r / (n + 2) := by
    rw [le_div_iff₀ h2]; nlinarith
  have h6 : r * ((n + 1) / (n + 2)) + r / (n + 2) = r := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have := hw.1; rw [pow_succ] at this; linarith
  · rw [h3]; exact hw.2.1
  · linarith [hw.2.2]

theorem ball_band (hr : 0 < r) {n i : ℕ} {w : ℂ} (hw : w ∈ band r n i) :
    closedBall w (brad r n i) ⊆ points (hCap r) := by
  obtain ⟨h1, -, h3⟩ := band_num hr hw
  have h4 := brad_pos hr n i
  intro v hv
  show v ∈ ((hCap r : Window) : Set ℂ)
  rw [coe_hCap]
  rw [mem_closedBall, dist_eq_norm] at hv
  have h5 := abs_le.1 ((Complex.abs_im_le_norm (v - w)).trans hv)
  rw [Complex.sub_im] at h5
  have h6 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨show 0 < v.im by nlinarith [h5.1], mem_ball_zero_iff.2 ?_⟩
  have := norm_le_norm_add_norm_sub' v w
  linarith

theorem thick_band (hr : 0 < r) (n i : ℕ) : cthickening (brad r n i) (band r n i) ⊆ points (hCap r) := by
  rw [(isCompact_band r n i).cthickening_eq_biUnion_closedBall (brad_pos hr n i).le]
  exact iUnion₂_subset fun w hw => ball_band hr hw

theorem band_sub (hr : 0 < r) (n i : ℕ) : band r n i ⊆ points (hCap r) := fun _ hw =>
  ball_band hr hw (mem_closedBall_self (brad_pos hr n i).le)

theorem cover_band (hr : 0 < r) (n : ℕ) : halfDisk (r * ((n + 1) / (n + 2))) ⊆ ⋃ i, band r n i := by
  intro w hw
  have h1 : 0 < w.im := hw.1
  have h2 := mem_ball_zero_iff.1 hw.2
  have h3 : r * (((n : ℝ) + 1) / (n + 2)) ≤ r :=
    mul_le_of_le_one_right hr.le ((div_le_one (by positivity)).2 (by linarith))
  have h4 : w.im ≤ r := ((le_abs_self _).trans (Complex.abs_im_le_norm w)).trans (h2.le.trans h3)
  obtain ⟨i, h5, h6⟩ := exists_nat_pow_near_of_lt_one (div_pos h1 hr) ((div_le_one hr).2 h4)
    (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)
  refine mem_iUnion.2 ⟨i, ?_, ?_, h2.le⟩
  · have := (lt_div_iff₀ hr).1 h5; linarith
  · have := (div_le_iff₀ hr).1 h6; linarith

/-- The averages of the field in one band. -/
def bav (hr : 0 < r) (n i : ℕ) (X : Fld (hCap r)) (w : ℂ) : ℝ :=
  bumpField (band r n i) (brad_pos hr n i) (thick_band hr n i) X w

/-- The square integral of the averages. -/
def sqi (hr : 0 < r) (n : ℕ) (X : Fld (hCap r)) : ℝ≥0∞ :=
  ∑' i, ∫⁻ w in band r n i, ENNReal.ofReal (bav hr n i X w ^ 2)

/-- The densities on the diameter. -/
def den (r : ℝ) (j : ℕ × ℕ) : ℝ → ℝ := dI (oddPart (distGen ⟨ball 0 r, isOpen_ball⟩ j))

/-- **The field vanishes at the bank.** -/
def Nice (r : ℝ) (X : Fld (hCap r)) : Prop :=
  ∃ hr : 0 < r, (∀ j, Tendsto (fun n => X (bankTest (hCap r) (den r j) n)) atTop (𝓝 0)) ∧ ∀ n, sqi hr n X < ⊤

theorem den_ok (hr : 0 < r) (j : ℕ × ℕ) :
    smoothReal (den r j) ∧ ∃ ρ, 0 < ρ ∧ ρ < r ∧ tsupport (den r j) ⊆ Ioo (-ρ) ρ := by
  let V : TopologicalSpace.Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
  obtain ⟨h1, -, h3⟩ := oddPart_mem (r := r) (φ := distGen V j)
    ⟨(distGen V j).contDiff, (distGen V j).hasCompactSupport, (distGen V j).tsupport_subset⟩
  exact trace_support h1 h3 hr

theorem measurable_bav (hr : 0 < r) (n i : ℕ) {Ω : Type} [MeasurableSpace Ω] {X : Ω → Fld (hCap r)} (hX : Measurable X) :
    Measurable fun p : Ω × ℂ => bav hr n i (X p.1) p.2 :=
  measurable_bumpField (isCompact_band r n i) (brad_pos hr n i) (thick_band hr n i) hX

theorem measurable_sqi (hr : 0 < r) (n : ℕ) : Measurable (sqi hr n) := by
  refine Measurable.tsum fun i => ?_
  exact Measurable.lintegral_prod_right' (f := fun p : Fld (hCap r) × ℂ => ENNReal.ofReal (bav hr n i p.1 p.2 ^ 2))
    ((measurable_bav hr n i measurable_id).pow_const 2).ennreal_ofReal

/-- **A Borel condition.** -/
theorem measurableSet_nice (r : ℝ) : MeasurableSet {X | Nice r X} := by
  by_cases hr : 0 < r
  · have : {X | Nice r X} = (⋂ j, {X | Tendsto (fun n => X (bankTest (hCap r) (den r j) n)) atTop (𝓝 0)}) ∩
        ⋂ n, {X | sqi hr n X < ⊤} := by
      ext X
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hr, h1, h2⟩⟩
    rw [this]
    refine (MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun n =>
      measurableSet_lt (measurable_sqi hr n) measurable_const)
    exact measurableSet_tendsto (𝓝 0) fun n => measurable_distOn_apply _
  · have : {X | Nice r X} = ∅ := eq_empty_of_forall_notMem fun X h => hr h.1
    rw [this]; exact MeasurableSet.empty

theorem bav_sub (hr : 0 < r) (n i : ℕ) (X Y : Fld (hCap r)) (w : ℂ) :
    bav hr n i (X - Y) w = bav hr n i X w - bav hr n i Y w := by
  unfold bav bumpField
  split_ifs
  · rw [← sub_div]; rfl
  · simp

/-- **Differences.** -/
theorem Nice.sub {X Y : Fld (hCap r)} (hX : Nice r X) (hY : Nice r Y) : Nice r (X - Y) := by
  obtain ⟨hr, h1, h2⟩ := hX
  obtain ⟨_, h3, h4⟩ := hY
  refine ⟨hr, fun j => ?_, fun n => ?_⟩
  · have := (h1 j).sub (h3 j)
    rw [sub_zero] at this
    exact this
  · have hm : ∀ (Z : Fld (hCap r)) i, Measurable fun w => ENNReal.ofReal (bav hr n i Z w ^ 2) := fun Z i =>
      (((measurable_bav hr n i (X := fun _ : Unit => Z) measurable_const).comp
        (measurable_const (a := ()) |>.prodMk measurable_id)).pow_const 2).ennreal_ofReal
    have h5 : sqi hr n (X - Y) ≤ 2 * sqi hr n X + 2 * sqi hr n Y := by
      unfold sqi
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [← lintegral_const_mul _ (hm X i), ← lintegral_const_mul _ (hm Y i),
        ← lintegral_add_left ((hm X i).const_mul 2)]
      refine lintegral_mono fun w => ?_
      show ENNReal.ofReal (bav hr n i (X - Y) w ^ 2) ≤ _
      have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [bav_sub, e2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (bav hr n i X w + bav hr n i Y w)])
    exact h5.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (h2 n), ENNReal.mul_lt_top (by simp) (h4 n)⟩)

/-- **Odd reflection.** -/
theorem oddAcross_of_nice {X : Fld (hCap r)} (hX : Nice r X) {g : ℂ → ℝ} (hg : Harmonic (halfDisk r) g)
    (hrep : Represents X (halfDisk r) g) : oddAcross r g := by
  obtain ⟨hr, h1, h2⟩ := hX
  have hV : ((hCap r : Window) : Set ℂ) = halfDisk r := coe_hCap r
  have hu : Tendsto (fun n : ℕ => r * (((n : ℝ) + 1) / (n + 2))) atTop (𝓝 r) := by
    have h3 : Tendsto (fun n : ℕ => r * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (r * (1 - 0))) := by
      refine (tendsto_const_nhds.sub ?_).const_mul r
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    rw [sub_zero, mul_one] at h3
    refine h3.congr fun n => ?_
    have : (n : ℝ) + 2 ≠ 0 := by positivity
    congr 1; field_simp; ring
  have hsub : ∀ n : ℕ, halfDisk (r * (((n : ℝ) + 1) / (n + 2))) ⊆ halfDisk r := fun n w hw =>
    ⟨hw.1, ball_subset_ball (mul_le_of_le_one_right hr.le ((div_le_one (by positivity)).2 (by linarith))) hw.2⟩
  have hcont : ContinuousOn g (halfDisk r) := fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
  have hF : LocallyIntegrableOn (oddExt g) (ball (0 : ℂ) r) := by
    refine locallyIntegrableOn_of_halfDisks hu fun n => ?_
    refine integrableOn_of_sq (isOpen_hd _) ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)
      (hcont.mono (hsub n)) ?_
    refine lt_of_le_of_lt ?_ (h2 n)
    refine (lintegral_mono_set (cover_band hr n)).trans ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun i => ?_))
    refine (setLIntegral_congr_fun (isCompact_band r n i).isClosed.measurableSet fun w hw => ?_).le
    show ENNReal.ofReal (g w ^ 2) = ENNReal.ofReal (bav hr n i X w ^ 2)
    unfold bav
    rw [bumpField_eq (brad_pos hr n i) (thick_band hr n i) (isOpen_hd r) hg hrep hw (by
      have := ball_band hr hw
      rwa [show points (hCap r) = halfDisk r from hV] at this)]
  refine oddAcross_of_countable hr hg hF fun j => (h1 j).congr fun n => ?_
  exact hrep _ (hV ▸ (bankTest (hCap r) (den r j) n).tsupport_subset)

end IGBlueprint.Lib.N37_2Fin
