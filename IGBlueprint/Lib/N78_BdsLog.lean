import IGBlueprint.Lib.N78_BdsPts
import IGBlueprint.Lib.N78_DecLog

/-!
# 78.1, `boundary_steps`: the logarithms of the chart and of the two lines exist

`logs_of`: `Logs` from the fact that the middle of each free arc is seen (`MidSeen`). The logarithm of the chart is `N78_DecLog.exists_radLog`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3 N78_Dec

variable {e : Exp} {m : Curve × Curve}

theorem cis_shift (y : ℝ) (k : ℤ) : cis (y + fullTurn * k) = cis y := by
  unfold cis fullTurn
  rw [show ((y + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I = y * Complex.I + k * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem edge_shift (y : ℝ) (k : ℤ) : Datum.edge e m (y + fullTurn * k) = Datum.edge e m y := by
  unfold Datum.edge; rw [cis_shift]

theorem receiver_shift {j : Bool} {y : ℝ} (hy : y ∈ Datum.receiverSet e m j) (k : ℤ) : y + fullTurn * k ∈ Datum.receiverSet e m j := by
  have mv : ∀ {ε z : ℝ}, z ∈ Ioo (y + fullTurn * k - ε) (y + fullTurn * k + ε) → z - fullTurn * k ∈ Ioo (y - ε) (y + ε) :=
    fun hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have he : ∀ z, Datum.edge e m (z - fullTurn * k) = Datum.edge e m z := fun z => by
    rw [← edge_shift (z - fullTurn * k) k, sub_add_cancel]
  refine ⟨by rw [edge_shift]; exact hy.1, ?_⟩
  have h2 := hy.2
  split_ifs at h2 ⊢
  · obtain ⟨ε, hε, τ, hτ, hr⟩ := h2
    exact ⟨ε, hε, fun z => τ (z - fullTurn * k), fun a ha b hb hab => hτ (mv ha) (mv hb) (by linarith),
      fun z hz => ⟨(hr _ (mv hz)).1, (hr _ (mv hz)).2.trans (he z)⟩⟩
  · obtain ⟨ε, hε, τ, hτ, hr⟩ := h2
    exact ⟨ε, hε, fun z => τ (z - fullTurn * k), fun a ha b hb hab => hτ (mv ha) (mv hb) (by linarith),
      fun z hz => ⟨(hr _ (mv hz)).1, (hr _ (mv hz)).2.trans (he z)⟩⟩

theorem mid_spec {j : Bool} (h : ∃ y ∈ Datum.receiverSet e m j, Datum.edge e m y = (Datum.lineOf m j).run (Datum.midTime e j)) :
    (Datum.lineOf m j).run (Datum.midTime e j) = Datum.edge e m (Datum.midAngle e m j) := by
  obtain ⟨y, hy, hye⟩ := h
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  have hex : ∃ x, x ∈ Ico (0 : ℝ) fullTurn ∧ x ∈ Datum.receiverSet e m j ∧ (Datum.lineOf m j).run (Datum.midTime e j) = Datum.edge e m x := by
    refine ⟨y + fullTurn * (-⌊y / fullTurn⌋ : ℤ), ?_, receiver_shift hy _, by rw [edge_shift, hye]⟩
    have h1 := Int.floor_le (y / fullTurn)
    have h2 := Int.lt_floor_add_one (y / fullTurn)
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    push_cast
    constructor <;> nlinarith
  exact (Classical.epsilon_spec hex).2.2

/-- A line without 0 and the pole has a continuous logarithm. -/
theorem exists_line_log (h : Fine e m) (j : Bool) :
    ∃ Λ : ℝ → ℂ, ContinuousOn Λ (Ico (0 : ℝ) 1) ∧ ∀ t ∈ Ico (0 : ℝ) 1, Complex.exp (Λ t) = value ((Datum.lineOf m j).run t) := by
  have hm : ∀ t ∈ Iio (1 : ℝ), max t 0 ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨le_max_right _ _, max_lt ht one_pos⟩
  have hs : IsSimplyConnected (Iio (1 : ℝ)) := by
    have := (convex_Iio (1 : ℝ)).contractibleSpace ⟨0, mem_Iio.2 one_pos⟩
    exact (inferInstance : SimplyConnectedSpace (Iio (1 : ℝ)))
  obtain ⟨Λ, hc, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_Iio (g := fun t : ℝ => value ((Datum.lineOf m j).run (max t 0)))
    ((N78_Dec.line_cont h j).comp (by fun_prop) hm) (by
      rintro ⟨t, ht, h0⟩
      have h1 := hm t ht
      exact h.ne_zero j ⟨h1.1, h1.2.le⟩ (value_inj (h.ne_pole j h1) (OnePoint.coe_ne_infty _) h0))
  refine ⟨Λ, hc.mono fun t ht => ht.2, fun t ht => ?_⟩
  have := he (show t ∈ Iio (1 : ℝ) from ht.2)
  simpa [max_eq_left ht.1] using this

/-- **The logarithms.** -/
theorem logs_of (h : Fine e m) (hM : ∀ j, ∃ y ∈ Datum.receiverSet e m j, Datum.edge e m y = (Datum.lineOf m j).run (Datum.midTime e j)) :
    Logs e m := by
  have hf := disk_spec h
  have hG : Datum.IsLogChart e m (Datum.logChart e m) := by
    obtain ⟨L, h1, h2, h3⟩ := exists_radLog h hf
    exact Classical.epsilon_spec ⟨_, (logChart_unique h1 h2 h3 (ball_fin h hf (mem_ball_self one_pos)) (ball_fin h hf)).1⟩
  refine ⟨hG, fun j => ?_⟩
  obtain ⟨Λ, hc, he⟩ := exists_line_log h j
  have hmt : Datum.midTime e j ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self (h.mid_mem j)
  set a := Datum.midAngle e m j + fullTurn * (Datum.offsets e m j : ℝ) with ha
  have hea : Datum.edge e m a = (Datum.lineOf m j).run (Datum.midTime e j) := by
    rw [ha, edge_shift]; exact (mid_spec (hM j)).symm
  have h1 : Complex.exp (Datum.edgeLog e m a) = Complex.exp (Λ (Datum.midTime e j)) := by
    rw [he _ hmt, ← hea]
    refine hG.2.1 _ ⟨by simp, ?_⟩
    show Datum.edge e m a ≠ pole
    rw [hea]; exact h.ne_pole j hmt
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine Classical.epsilon_spec (p := Datum.IsLineLift e m j) ⟨fun t => Λ t + n * (2 * Real.pi * Complex.I), hc.add continuousOn_const,
    fun t ht => ?_, hn.symm⟩
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, he t ht]

end IGBlueprint.Lib.N78_Bds
