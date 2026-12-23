import IGBlueprint.Lib.N72_11FinDefs
import IGBlueprint.Lib.N72_2FinFpA
import IGBlueprint.Lib.N24_1FinCalB
import IGBlueprint.Lib.N13_1FinUniq

/-!
# Node 72.11, ChartStep

`chartStep`: **`ChartStep`**: a chart of the disk from the opening to the pole `e` is the chart `Fo.chS` of an opening after a dilation
(`N13_1Fin.chord_unique`), and this one is explicit on the line (`Fo.loc`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_11Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N24_1Fin

theorem ray_mem (y : ℝ) : realPt y ∈ closure half := N7_4Fin.pt_mem_closed (z := (y : ℂ)) (by simp)

/-- An angle of a point of the circle which is not `1`. -/
theorem exists_angle {v : ℂ} (hv : ‖v‖ = 1) (h1 : v ≠ 1) : ∃ x ∈ Ioo 0 (2 * Real.pi), v = cis x := by
  obtain ⟨b, hb⟩ := (Complex.norm_eq_one_iff _).1 hv
  have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 b
  have he : v = cis (toIcoMod Real.two_pi_pos 0 b) := by
    rw [← hb]
    unfold cis
    rw [toIcoMod]
    push_cast
    rw [sub_mul, Complex.exp_sub, zsmul_eq_mul, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, div_one]
  refine ⟨_, ⟨lt_of_le_of_ne hm.1 fun h => h1 ?_, by linarith [hm.2]⟩, he⟩
  rw [he, ← h]; simp [cis]

/-- The opening with the pole at the angle `e`. -/
def op (e : ℝ) : Wop := wp (markedWord ⟨0, 0, 0, .bare, 0⟩) (ze e) [] 0 0

variable {e : ℝ}

theorem op_z (he : e ∈ Ioo 0 (2 * Real.pi)) : 0 < (op e).z.im := ze_im he

theorem op_w : (op e).a.w = 0 := rfl

theorem op_pole : (op e).poleImage = cis e := ze_pole (p := ⟨0, 0, 0, .bare, 0⟩) e [] 0 0

theorem op_pivot (he : e ∈ Ioo 0 (2 * Real.pi)) : (op e).pivot = e := by
  obtain ⟨h1, h2⟩ := pivot_spec (op e).toOpening (op_z he)
  rw [th0, op_w, zero_add, op_pole] at h2
  exact cis_inj h1 ⟨he.1.le, he.2.le⟩ h2

/-- The chart is the one of the opening after a dilation. -/
theorem chart_form (he : e ∈ Ioo 0 (2 * Real.pi)) {f : SphereMap} (hf : ChordChart f disc (pt 1) (cpt e)) :
    ∃ a : ℝ, 0 < a ∧ ∀ y : ℝ, f (realPt y) = pt ((op e).f ((a * y : ℝ) : ℂ)) := by
  have hz := op_z he
  have hch := chS_chart hz op_w op_pole.symm
  have hU : pole ∉ disc := by rintro ⟨v, -, h⟩; exact OnePoint.coe_ne_infty v h
  obtain ⟨a, ha, hfa⟩ := N13_1Fin.chord_unique hU hf hch
    (fun p hp h => chS_inj hz hp (ray_mem 0) (h.trans hch.2.1.symm))
    (fun p hp h => chS_inj hz hp N17_2Chart.pole_mem (h.trans hch.2.2.symm))
  refine ⟨a, ha, fun y => ?_⟩
  rw [hfa (ray_mem y)]
  show chS (op e).toOpening (N17_2Chart.aff a 0 (pt (y : ℂ))) = _
  rw [N17_2Chart.aff_pt, chS_pt]
  simp

/-- The angle of a point of the line, and the point of an angle. -/
theorem line_angle (he : e ∈ Ioo 0 (2 * Real.pi)) {x : ℝ} (hx : x ≠ 0) :
    ∃ t ∈ Ioo 0 (2 * Real.pi), (op e).f x = cis t ∧ x = loc (op e).toOpening t ∧ t ≠ e := by
  have hz := op_z he
  obtain ⟨t, ht, h⟩ := exists_angle (norm_f_real hz x) fun h => by
    have h1 := inv_f hz (show 0 ≤ (x : ℂ).im by simp)
    have h2 := inv_f hz (show 0 ≤ (0 : ℂ).im by simp)
    rw [h] at h1
    rw [f_zero hz op_w, h1] at h2
    exact hx (by exact_mod_cast h2)
  have hne : cis t ≠ (op e).poleImage := by rw [← h]; exact f_ne_pole hz (by simp)
  have h1 := inv_cis hz op_w hne
  rw [← h, inv_f hz (by simp)] at h1
  exact ⟨t, ht, h, by exact_mod_cast h1, fun h => hne (by rw [h, op_pole])⟩

theorem line_side (he : e ∈ Ioo 0 (2 * Real.pi)) {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    (t < e → 0 < loc (op e).toOpening t) ∧ (e < t → loc (op e).toOpening t < 0) := by
  have hz := op_z he
  constructor
  · intro h
    have := loc_right hz le_rfl ht.1 (by rwa [op_pivot he])
    rwa [loc_zero hz] at this
  · intro h
    have := loc_left hz (by rwa [op_pivot he]) ht.2 le_rfl
    rwa [loc_full hz] at this

theorem line_back (he : e ∈ Ioo 0 (2 * Real.pi)) {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) (hte : t ≠ e) :
    (op e).f (loc (op e).toOpening t) = cis t := by
  have hz := op_z he
  have hn : cis t ≠ (op e).poleImage := fun h => hte (cis_inj ht ⟨he.1.le, he.2.le⟩ (h.trans op_pole))
  rw [← inv_cis hz op_w hn, f_inv hz hn]

/-- **`ChartStep`.** -/
theorem chartStep : ChartStep := by
  intro f e he hf
  obtain ⟨a, ha, hfy⟩ := chart_form he hf
  have hz := op_z he
  have hpe := op_pivot he
  have hang : ∀ y : ℝ, ∃ t, y ≠ 0 → t ∈ Ioo 0 (2 * Real.pi) ∧ (op e).f ((a * y : ℝ) : ℂ) = cis t ∧ a * y = loc (op e).toOpening t ∧ t ≠ e := fun y => by
    by_cases hy : y = 0
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨t, h1, h2⟩ := line_angle he (mul_ne_zero ha.ne' hy)
      exact ⟨t, fun _ => ⟨h1, h2⟩⟩
  choose θ hθ using hang
  have hR : ∀ y > 0, θ y < e := fun y hy => by
    obtain ⟨h1, -, h3, h4⟩ := hθ y hy.ne'
    by_contra hc
    have := (line_side he h1).2 (lt_of_le_of_ne (not_lt.1 hc) h4.symm)
    rw [← h3] at this
    exact lt_asymm (mul_pos ha hy) this
  have hL : ∀ y < 0, e < θ y := fun y hy => by
    obtain ⟨h1, -, h3, h4⟩ := hθ y hy.ne
    by_contra hc
    have := (line_side he h1).1 (lt_of_le_of_ne (not_lt.1 hc) h4)
    rw [← h3] at this
    exact lt_asymm (mul_neg_of_pos_of_neg ha hy) this
  have hback : ∀ t ∈ Ioo 0 (2 * Real.pi), t ≠ e → loc (op e).toOpening t ≠ 0 → θ (loc (op e).toOpening t / a) = t := fun t ht hte h0 => by
    obtain ⟨h1, h2, -, -⟩ := hθ _ (div_ne_zero h0 ha.ne')
    rw [mul_div_cancel₀ _ ha.ne', line_back he ht hte] at h2
    exact (cis_inj ht ⟨h1.1.le, h1.2.le⟩ h2).symm
  have hle : ∀ y ≠ 0, ∀ y' ≠ 0, y < y' → ¬ loc (op e).toOpening (θ y') ≤ loc (op e).toOpening (θ y) := fun y hy y' hy' h hc => by
    rw [← (hθ y hy).2.2.1, ← (hθ y' hy').2.2.1] at hc
    exact absurd h (not_lt.2 (le_of_mul_le_mul_left hc ha))
  refine ⟨θ, fun y hy => ⟨(hθ y hy).1, by rw [hfy, (hθ y hy).2.1]; rfl⟩, hR, hL, ?_, ?_, ?_, ?_⟩
  · intro y (hy : 0 < y) y' (hy' : 0 < y') h
    by_contra hc
    refine hle y hy.ne' y' hy'.ne' h ?_
    rcases (not_lt.1 hc).eq_or_lt with h2 | h2
    · rw [h2]
    · exact (loc_right hz (hθ y' hy'.ne').1.1.le h2 (by rw [hpe]; exact hR y hy)).le
  · intro y (hy : y < 0) y' (hy' : y' < 0) h
    by_contra hc
    refine hle y hy.ne y' hy'.ne h ?_
    rcases (not_lt.1 hc).eq_or_lt with h2 | h2
    · rw [h2]
    · exact (loc_left hz (by rw [hpe]; exact hL y' hy') h2 (hθ y hy.ne).1.2.le).le
  · intro t ht
    have ht' : t ∈ Ioo 0 (2 * Real.pi) := ⟨ht.1, ht.2.trans he.2⟩
    have h1 := (line_side he ht').1 ht.2
    exact ⟨_, div_pos h1 ha, hback t ht' ht.2.ne h1.ne'⟩
  · intro t ht
    have ht' : t ∈ Ioo 0 (2 * Real.pi) := ⟨he.1.trans ht.1, ht.2⟩
    have h1 := (line_side he ht').2 ht.1
    exact ⟨_, div_neg_of_neg_of_pos h1 ha, hback t ht' ht.1.ne' h1.ne⟩

end IGBlueprint.Lib.N72_11Fin
