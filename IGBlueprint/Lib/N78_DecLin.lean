import IGBlueprint.Lib.N78_DecLog
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-! Node 78.1, the true marks: the middle angle and the logarithm of a line. `Seen`: the middle of each receiver arc is seen from the receiving
side. Under it `midAngle` is a true middle angle (`mid_spec`) and `lineLift` is a true logarithm of the line (`lift_spec`), the only one
(`lift_unique`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum

/-- The middle of the arc of `j` is seen from the receiving side at the angle `x` of one turn. -/
def IsMid (e : Exp) (m : Curve × Curve) (j : Bool) (x : ℝ) : Prop :=
  x ∈ Ico (0 : ℝ) fullTurn ∧ x ∈ receiverSet e m j ∧ (lineOf m j).run (midTime e j) = edge e m x

/-- The middle of each receiver arc is seen from the receiving side. -/
def Seen (e : Exp) (m : Curve × Curve) : Prop := ∀ j, ∃ x, IsMid e m j x

section
variable {e : Exp} {m : Curve × Curve}

theorem mid_spec (hs : Seen e m) (j : Bool) : IsMid e m j (midAngle e m j) := Classical.epsilon_spec (hs j)

theorem mid_only (h : Fine e m) (hs : Seen e m) {j : Bool} {x : ℝ} (hx : IsMid e m j x) : x = midAngle e m j :=
  mid_unique h j hx.1 (mid_spec hs j).1 hx.2.1 (mid_spec hs j).2.1 hx.2.2 (mid_spec hs j).2.2

/-- The angle at which the logarithm of the line is fixed. -/
def baseAngle (e : Exp) (m : Curve × Curve) (j : Bool) : ℝ := midAngle e m j + fullTurn * (offsets e m j : ℝ)

theorem cis_turn (y : ℝ) (k : ℤ) : cis (y + fullTurn * k) = cis y := by
  unfold cis fullTurn
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

theorem edge_base (hs : Seen e m) (j : Bool) : edge e m (baseAngle e m j) = (lineOf m j).run (midTime e j) := by
  rw [(mid_spec hs j).2.2]
  unfold edge baseAngle
  rw [cis_turn]

theorem exp_edgeLog (h : Fine e m) {y : ℝ} (hy : edge e m y ≠ pole) : Complex.exp (edgeLog e m y) = value (edge e m y) := by
  obtain ⟨L, -, hLe, -, hL⟩ := edgeLog_eq h
  have h1 : cis y ∈ finSet (bare e m).diskChart := ⟨mem_closedBall_zero_iff.2 (norm_cis y).le, hy⟩
  rw [hL y hy, Complex.exp_add, mul_comm]
  exact hLe _ h1

theorem edgeLog_cont (h : Fine e m) : ContinuousOn (edgeLog e m) {y | edge e m y ≠ pole} := by
  obtain ⟨L, hLc, -, -, hL⟩ := edgeLog_eq h
  have h1 : ContinuousOn (fun y : ℝ => (y : ℂ) * Complex.I + L (cis y)) {y | edge e m y ≠ pole} := by
    refine ContinuousOn.add (by fun_prop) (hLc.comp continuous_cis.continuousOn fun y hy => ?_)
    exact ⟨mem_closedBall_zero_iff.2 (norm_cis y).le, hy⟩
  exact h1.congr fun y hy => hL y hy

theorem lift_exists (h : Fine e m) (hs : Seen e m) (j : Bool) : ∃ Λ, IsLineLift e m j Λ := by
  have hm := h.mid_mem j
  have hneg : ∀ t : ℝ, t < 0 → (lineOf m j).run t = (lineOf m j).run 0 := by
    intro t ht
    have h1 : t ∉ unitInterval := fun h => absurd h.1 (not_le.2 ht)
    unfold Curve.run
    rw [dite_eq_right h1, ite_eq_left ht, dite_eq_left ⟨le_rfl, zero_le_one⟩]
    rfl
  have hfin : ∀ t ∈ Iio (1 : ℝ), (lineOf m j).run t ≠ pole ∧ (lineOf m j).run t ≠ pt 0 := by
    intro t ht
    rcases lt_or_ge t 0 with h0 | h0
    · rw [hneg t h0]
      exact ⟨h.ne_pole j ⟨le_rfl, one_pos⟩, h.ne_zero j ⟨le_rfl, zero_le_one⟩⟩
    · exact ⟨h.ne_pole j ⟨h0, ht⟩, h.ne_zero j ⟨h0, (mem_Iio.1 ht).le⟩⟩
  have hc : ContinuousOn (fun t => value ((lineOf m j).run t)) (Iio 1) := fun t ht =>
    ((value_cont (hfin t ht).1).comp (run_cont _).continuousAt).continuousWithinAt
  have hsc : IsSimplyConnected (Iio (1 : ℝ)) := by
    have := (convex_Iio (1 : ℝ)).contractibleSpace ⟨0, mem_Iio.2 one_pos⟩
    exact (inferInstance : SimplyConnectedSpace (Iio (1 : ℝ)))
  obtain ⟨Λ, hΛc, hΛe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_Iio hc (by
    rintro ⟨t, ht, h0⟩
    refine (hfin t ht).2 ?_
    rw [← pt_value (hfin t ht).1]
    exact congrArg pt h0)
  have hbp : edge e m (baseAngle e m j) ≠ pole := by rw [edge_base hs]; exact h.ne_pole j ⟨hm.1.le, hm.2⟩
  have h1 : Complex.exp (edgeLog e m (baseAngle e m j)) = Complex.exp (Λ (midTime e j)) := by
    rw [exp_edgeLog h hbp, edge_base hs]
    exact (hΛe hm.2).symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨fun t => Λ t + n * tpi, (hΛc.mono fun t ht => ht.2).add continuousOn_const, fun t ht => ?_, hn.symm⟩
  rw [Complex.exp_periodic.int_mul n (Λ t)]
  exact hΛe ht.2

theorem lift_spec (h : Fine e m) (hs : Seen e m) (j : Bool) : IsLineLift e m j (lineLift e m j) :=
  Classical.epsilon_spec (lift_exists h hs j)

/-- A path of logarithms from the middle time gives the value of `lineLift`. -/
theorem lift_unique (h : Fine e m) (hs : Seen e m) (j : Bool) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (h0 : γ 0 = edgeLog e m (baseAngle e m j))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (γ s) = value ((lineOf m j).run ((1 - s) * midTime e j + s * t))) : γ 1 = lineLift e m j t := by
  obtain ⟨h1, h2, h3⟩ := lift_spec h hs j
  have hm := h.mid_mem j
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * midTime e j + s * t ∈ Ico (0 : ℝ) 1 := fun s hs =>
    (convex_Ico (0 : ℝ) 1) ⟨hm.1.le, hm.2⟩ ht (by linarith [hs.2]) hs.1 (by ring)
  obtain ⟨n, hn⟩ := exp_const (B := fun s => lineLift e m j ((1 - s) * midTime e j + s * t)) (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) hγ
    (h1.comp (Continuous.continuousOn (by fun_prop)) hmem) (fun s hs => (he s hs).trans (h2 _ (hmem s hs)).symm)
  have h4 := hn 0 ⟨le_rfl, zero_le_one⟩
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h4
  rw [h0, h3] at h4
  have h5 := hn 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_self, zero_mul, one_mul, zero_add] at h5
  have h6 : (n : ℂ) * tpi = 0 := by
    have h7 : edgeLog e m (midAngle e m j + fullTurn * (offsets e m j : ℝ)) = edgeLog e m (baseAngle e m j) := rfl
    rw [h7] at h4
    exact left_eq_add.1 h4
  rw [h5, h6, add_zero]

/-- A path of logarithms along the radius gives the value of `edgeLog`. -/
theorem edgeLog_unique (h : Fine e m) {y : ℝ} (hy : edge e m y ≠ pole) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : (γ 0).im = 0)
    (he : ∀ s ∈ Ioo (0 : ℝ) 1, Complex.exp (γ s) * (s * cis y) = localCoord (bare e m).diskChart (s * cis y)) :
    (y : ℂ) * Complex.I + γ 1 = edgeLog e m y := by
  obtain ⟨L, hLc, hLe, hL0, hL⟩ := edgeLog_eq h
  have hf := disk_spec h
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * cis y ∈ finSet (bare e m).diskChart := by
    intro s hs
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, Complex.ofReal_one, one_mul]
      exact ⟨mem_closedBall_zero_iff.2 (norm_cis y).le, hy⟩
    · exact ball_fin h hf (rad_mem ⟨hs.1, h1⟩)
  have hB : ContinuousOn (fun s : ℝ => L (s * cis y)) (Icc 0 1) := hLc.comp (Continuous.continuousOn (by fun_prop)) hmem
  obtain ⟨n, hn⟩ := exp_const (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1)) (hγ.mono Ioo_subset_Icc_self) (hB.mono Ioo_subset_Icc_self) (by
    intro s hs
    have h1 : (s : ℂ) * cis y ≠ 0 := mul_ne_zero (by exact_mod_cast hs.1.ne') (Complex.exp_ne_zero _)
    exact mul_right_cancel₀ h1 ((he s hs).trans (hLe _ (hmem s (Ioo_subset_Icc_self hs))).symm))
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, γ s = L (s * cis y) + n * tpi := by
    have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo (zero_ne_one)
    have := (show EqOn γ (fun s : ℝ => L (s * cis y) + n * tpi) (Ioo 0 1) from hn).of_subset_closure hγ (hB.add continuousOn_const)
      Ioo_subset_Icc_self (by rw [hcl])
    exact fun s hs => this hs
  have h2 := hall 0 ⟨le_rfl, zero_le_one⟩
  rw [Complex.ofReal_zero, zero_mul] at h2
  have h3 : ((n : ℂ) * tpi).im = 0 := by
    have := congrArg Complex.im h2
    rwa [h0, Complex.add_im, hL0, zero_add, eq_comm] at this
  have h4 : n = 0 := by
    have h5 : ((n : ℂ) * tpi).im = n * (2 * π) := by
      have : (n : ℂ) * tpi = ((n * (2 * π) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [h5] at h3
    rcases mul_eq_zero.1 h3 with h6 | h6
    · exact_mod_cast h6
    · exact absurd h6 Real.two_pi_pos.ne'
  have h5 := hall 1 ⟨zero_le_one, le_rfl⟩
  rw [Complex.ofReal_one, one_mul, h4, Int.cast_zero, zero_mul, add_zero] at h5
  rw [h5, hL y hy]

/-- Such a path exists. -/
theorem edgeLog_path (h : Fine e m) {y : ℝ} (hy : edge e m y ≠ pole) : ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ (γ 0).im = 0 ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, Complex.exp (γ s) * (s * cis y) = localCoord (bare e m).diskChart (s * cis y)) ∧
    (y : ℂ) * Complex.I + γ 1 = edgeLog e m y := by
  obtain ⟨L, hLc, hLe, hL0, hL⟩ := edgeLog_eq h
  have hf := disk_spec h
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * cis y ∈ finSet (bare e m).diskChart := by
    intro s hs
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1, Complex.ofReal_one, one_mul]
      exact ⟨mem_closedBall_zero_iff.2 (norm_cis y).le, hy⟩
    · exact ball_fin h hf (rad_mem ⟨hs.1, h1⟩)
  refine ⟨fun s => L (s * cis y), hLc.comp (Continuous.continuousOn (by fun_prop)) hmem, by simpa using hL0,
    fun s hs => hLe _ (hmem s (Ioo_subset_Icc_self hs)), ?_⟩
  rw [hL y hy]; simp

end

end IGBlueprint.Lib.N78_Dec
