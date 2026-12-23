import IGBlueprint.Lib.Stm56_12
import IGBlueprint.Lib.N56_12FinDefs
import IGBlueprint.Lib.N56_6Fin
import IGBlueprint.Lib.N3_2FreeLaw
import IGBlueprint.Lib.N27_4FinRecover

/-!
# Node 56.12: ordinary disk argument and the first circle level

`n56_12`: the frozen statement, without hypotheses. The steps are in `N56_12FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_12Fin

open IGBlueprint IGBlueprint.Lib

theorem lam_eq (k : ℝ) : lam k = π / Real.sqrt k := rfl

theorem chi_eq (k : ℝ) : chi k = 2 / Real.sqrt k - Real.sqrt k / 2 := rfl

/-- The weight of the disk flow. -/
theorem disk_rho {k : ℝ} (hk : 0 < k) (a β : ℝ) : (diskFlow k a β).ρ + 2 = fullTurn * (a - chi k) / lam k := by
  have hs := Real.sqrt_pos.2 hk
  have h2 := Real.sq_sqrt hk.le
  have hp := Real.pi_pos
  simp only [diskFlow, Seed.flow, lam_eq, chi_eq, fullTurn]
  field_simp
  linear_combination h2

theorem paramStep : ParamStep := by
  intro k a β hk
  have hl : 0 < lam k := N56_6Fin.lam_pos hk
  have hp := Real.pi_pos
  have h1 := disk_rho hk.1 a β
  have hr : (diskFlow k a β).r = fullTurn * (a - chi k) := by
    change ((diskFlow k a β).ρ + 2) * lam k = _
    rw [h1, div_mul_cancel₀ _ hl.ne']
  refine ⟨?_, hr, ?_, ?_⟩
  · unfold Seed.a Seed.A
    rw [hr]
    change 2 * chi k + (fullTurn * (a - chi k) / fullTurn - chi k) = a
    unfold fullTurn
    field_simp
    ring
  · have h3 : (diskFlow k a β).good ↔ 0 < (diskFlow k a β).ρ + 2 :=
      ⟨fun h => by linarith [h.2], fun h => ⟨hk.1, by linarith⟩⟩
    rw [h3, h1, div_pos_iff_of_pos_right hl]
    unfold fullTurn
    rw [mul_pos_iff_of_pos_left (by positivity), sub_pos]
  · have h4 := disk_rho hk.1 0 β
    have hs := Real.sqrt_pos.2 hk.1
    have h2 := Real.sq_sqrt hk.1.le
    have h5 : fullTurn * (0 - chi k) / lam k = k - 4 := by
      simp only [lam_eq, chi_eq, fullTurn]
      field_simp
      linear_combination h2
    linarith

theorem numStep : NumStep := by
  intro β
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.pi_pos
  have hc : chi 3 = 1 / (2 * Real.sqrt 3) := by
    rw [chi_eq]
    field_simp
    linarith
  have hl : lam 3 = 2 * π * chi 3 := by
    rw [hc, lam_eq]
    field_simp
  have hc0 : 0 < chi 3 := by rw [hc]; positivity
  have hd : 2 * lp 3 = 3 / 2 * lam 3 := N54_1Fin.half_lam (by unfold flowing; norm_num)
  have h1 := disk_rho (by norm_num : (0 : ℝ) < 3) (3 * chi 3 / 2) β
  have h3 : fullTurn * (3 * chi 3 / 2 - chi 3) / lam 3 = 1 / 2 := by
    rw [hl]
    unfold fullTurn
    field_simp
    ring
  have h4 : (diskFlow 3 (3 * chi 3 / 2) β).ρ = -3/2 := by linarith
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · change ((diskFlow 3 (3 * chi 3 / 2) β).ρ + 2) * lam 3 / chi 3 = π
    rw [h4, hl]
    field_simp
    ring
  · change (2 - 3 + fullTurn * (3 * chi 3 / 2) / lam 3 + 2) * lam 3 / chi 3 = 5 * π
    rw [hl]
    unfold fullTurn
    field_simp
    ring
  · rw [hd, hl]
    field_simp
  · rw [hl]
    field_simp
    ring

theorem levelStep : LevelStep := by
  intro μ w v hv
  have hk : flowing 3 := by unfold flowing; norm_num
  have hr : (-2 : ℝ) < -3/2 := by norm_num
  have hM : 1 < N56_6Fin.Mx 3 (-3/2) := (N56_6Fin.lt_M hk hr).2 (by norm_num)
  have h := ((N56_6Fin.n56_6 3 (-3/2) μ hk hr).2.2 w v hv).2.2
  filter_upwards [h] with a ha
  rw [ha.2 1 le_rfl hM (ha.1 hM)]
  congr 1
  unfold circleDimension
  norm_num

/-- A chord which is simple and off both rays stays inside between its ends. -/
theorem inside {c : Curve} (hs : c.Simple) (hc : halfChord c) (hl : Disjoint c.realTrace Side.left.ray)
    (hr : Disjoint c.realTrace Side.right.ray) : c.openTrace ⊆ half := by
  rintro _ ⟨t, ht, rfl⟩
  have ht' : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have h1 : c.run t ∈ closure half := hc.2.2 ⟨t, ht', rfl⟩
  have h2 : c.run t ≠ pole := fun h => ht.2.ne (hs ht' ⟨zero_le_one, le_rfl⟩ (h.trans hc.2.1.symm))
  have h3 : c.run t ≠ pt 0 := fun h => ht.1.ne' (hs ht' ⟨le_rfl, zero_le_one⟩ (h.trans hc.1.symm))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h2
  change pt z = c.run t at hz
  rw [← hz] at h1 h3 ⊢
  have h4 := N27_4Fin.closure_half_im' h1
  refine ⟨z, lt_of_le_of_ne h4 fun h => ?_, rfl⟩
  have h5 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using h)
  have h6 : z.re ∈ c.realTrace := ⟨t, ht', by rw [← hz]; unfold realPt; rw [h5]⟩
  rcases lt_trichotomy z.re 0 with h7 | h7 | h7
  · exact disjoint_left.1 hl h6 (by change 0 < (-1 : ℝ) * z.re; linarith)
  · exact h3 (by rw [← h5, h7]; rfl)
  · exact disjoint_left.1 hr h6 (by change 0 < (1 : ℝ) * z.re; linarith)

theorem avoidStep : AvoidStep := by
  intro k l r hk hl hr al ar
  have hg : (Word.adjacent l r).legal := by
    refine ⟨N3_2.ordered_adj _ _, fun s u hu => ?_⟩
    rw [N3_2.cum_adjacent_side _ _ _ hu]
    cases s
    · exact hl
    · exact hr
  have hw := N5_2.ready_of_legal hg
  have e1 : Side.left.ray = Iio 0 := by ext x; change 0 < (-1 : ℝ) * x ↔ x < 0; constructor <;> intro h <;> linarith
  have e2 : Side.right.ray = Ioi 0 := by ext x; change 0 < (1 : ℝ) * x ↔ 0 < x; rw [one_mul]
  have j1 : OpenReading (Word.adjacent l r) .left Side.left.ray l :=
    ⟨e1 ▸ isOpen_Iio, e1 ▸ isConnected_Iio, subset_rfl, fun _ _ => N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  have j2 : OpenReading (Word.adjacent l r) .right Side.right.ray r :=
    ⟨e2 ▸ isOpen_Ioi, e2 ▸ isConnected_Ioi, subset_rfl, fun _ _ => N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  filter_upwards [N3_2.good_adjacent hk hl hr, N5_1Full.n5_1_full _ _ _ _ _ hk hw j1 al, N5_1Full.n5_1_full _ _ _ _ _ hk hw j2 ar]
    with c h1 h2 h3
  exact inside h1.1 h1.2 h2 h3

/-- **Node 56.12.** -/
theorem n56_12 : IGBlueprint.Lib.Stm.n56_12 := frozen (assembly paramStep numStep levelStep avoidStep)

end IGBlueprint.Lib.N56_12Fin
