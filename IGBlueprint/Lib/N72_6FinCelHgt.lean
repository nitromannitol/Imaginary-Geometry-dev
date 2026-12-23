import IGBlueprint.Lib.N72_5FinHgt
import IGBlueprint.Lib.N65_4FinIRcv

/-!
# Node 72.6, the cells: the heights of the cover

`cover_loc`: off the marks the height of the cover is constant near a point. `marks_fin`: there are finitely many marks off a neighbourhood of zero.
`low_side`, `up_side`: the bounds of the heights on the two sides. No condition on `p.c` is used here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (marks_side mark_cover cover_val)

variable {p : ConeProfile} {t a : ℝ}

theorem turn_pos : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity

theorem sites_fin (w : Word) (s : Side) : (w.sites s).Finite := by
  refine ((w.atSide s).map Prod.fst).finite_toSet.subset ?_
  rintro x ⟨b, hb⟩
  exact List.mem_map.2 ⟨_, hb, rfl⟩

theorem circle_fin (p : ConeProfile) : {a : ℝ | N72_2Fin.circleMark p a}.Finite := by
  have h1 : ((fun a => a - fullTurn) ⁻¹' p.word.sites .left).Finite := (sites_fin p.word .left).preimage (sub_left_injective.injOn)
  refine (((finite_singleton p.closing).union (sites_fin p.word .right)).union h1).subset ?_
  rintro a (h | h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- The sums on the circle are constant near a point which is no mark. -/
theorem sum_loc (hp : p.good) (ha : a ∈ Ioo (0 : ℝ) fullTurn) (hm : ¬N72_2Fin.circleMark p a) : ∀ᶠ z in 𝓝 a, p.clockwiseSum z = p.clockwiseSum a := by
  obtain ⟨-, -, -, hw, -⟩ := hp
  have hne : a ≠ p.closing := fun e => hm (Or.inl e)
  have hord := N8_4Fin.ordered_iff _ |>.1 hw
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : a ∈ Side.right.ray := by show 0 < (1 : ℝ) * a; linarith [ha.1]
    have h2 : a ∉ p.word.marks := fun h2 => by
      rcases marks_side.1 h2 with h3 | ⟨s, b, hb⟩
      · exact ha.1.ne' h3
      · cases s
        · have h4 : 0 ≤ (-1 : ℝ) * a := (hord .left).2 _ hb
          linarith [ha.1]
        · exact hm (Or.inr (Or.inl ⟨b, hb⟩))
    filter_upwards [N65_4Fin.cum_marks hw h1 h2, Iio_mem_nhds h, Ioi_mem_nhds ha.1] with z h3 h4 h5
    rw [abs_of_pos h5, abs_of_pos ha.1] at h3
    unfold ConeProfile.clockwiseSum
    rw [ite_eq_left (show z < p.closing from h4), ite_eq_left h, h3]
  · have h1 : a - fullTurn ∈ Side.left.ray := by show 0 < (-1 : ℝ) * (a - fullTurn); linarith [ha.2]
    have h2 : a - fullTurn ∉ p.word.marks := fun h2 => by
      rcases marks_side.1 h2 with h3 | ⟨s, b, hb⟩
      · linarith [ha.2]
      · cases s
        · exact hm (Or.inr (Or.inr ⟨b, hb⟩))
        · have h4 : 0 ≤ (1 : ℝ) * (a - fullTurn) := (hord .right).2 _ hb
          linarith [ha.2]
    have hc : Tendsto (fun z : ℝ => z - fullTurn) (𝓝 a) (𝓝 (a - fullTurn)) := (continuous_id.sub continuous_const).tendsto a
    filter_upwards [hc.eventually (N65_4Fin.cum_marks hw h1 h2), Ioi_mem_nhds h, Iio_mem_nhds ha.2] with z h3 h4 h5
    rw [abs_of_neg (by linarith [show z < fullTurn from h5]), abs_of_neg (by linarith [ha.2]), neg_sub, neg_sub] at h3
    unfold ConeProfile.clockwiseSum
    rw [ite_eq_right (not_lt.2 (le_of_lt h4)), ite_eq_right (not_lt.2 h.le), h3]

/-- The sums on the circle are in the range of a good profile. -/
theorem sum_range (hp : p.good) (ha : a ∈ Ioo (0 : ℝ) fullTurn) : p.clockwiseSum a ∈ Ioo (-2) (p.c + 2) := by
  obtain ⟨-, -, -, -, -, -, h⟩ := hp
  unfold ConeProfile.clockwiseSum
  split_ifs with h1
  · exact h .right a ha.1.le
  · have := h .left (fullTurn - a) (by linarith [ha.2])
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem lap_eq (t : ℝ) : fullTurn * coverLap t = -1 / t := by
  have := turn_pos
  unfold coverLap
  by_cases h : t = 0
  · simp [h]
  · field_simp

/-- The place on the circle of a point which is no mark. -/
theorem place (hp : p.good) (hm : ¬p.realMark t) : ∃ (a : ℝ) (j : ℤ), t ≠ 0 ∧ a ∈ Ioo (0 : ℝ) fullTurn ∧ -1 / t = a + fullTurn * j ∧ ¬N72_2Fin.circleMark p a := by
  have hF := turn_pos
  have h0 : t ≠ 0 := fun e => hm (Or.inl e)
  set j : ℤ := ⌊coverLap t⌋ with hj
  have h1 := lap_eq t
  have h2 : (j : ℝ) ≤ coverLap t := Int.floor_le _
  have h3 : coverLap t < j + 1 := Int.lt_floor_add_one _
  set a := fullTurn * (coverLap t - j) with had
  have e : -1 / t = a + fullTurn * j := by rw [← h1, had]; ring
  have ha0 : a ≠ 0 := fun e0 => hm (Or.inr ⟨j, 0, Or.inl rfl, by
    have : coverLap t - j = 0 := (mul_eq_zero.1 e0).resolve_left hF.ne'
    simp; linarith⟩)
  have ha : a ∈ Ioo (0 : ℝ) fullTurn := ⟨lt_of_le_of_ne (mul_nonneg hF.le (by linarith)) (Ne.symm ha0), by rw [had]; nlinarith⟩
  refine ⟨a, j, h0, ha, e, fun h => hm ((mark_cover hp (φ := -1 / t) ?_ ha e ?_).2 h)⟩
  · field_simp
  · exact div_ne_zero (by norm_num) h0

/-- **The height of the cover is constant near a point which is no mark.** -/
theorem cover_loc (hp : p.good) (hm : ¬p.realMark t) : ∀ᶠ z in 𝓝 t, p.coverHeight z = p.coverHeight t ∧ ¬p.realMark z := by
  obtain ⟨a, j, h0, ha, e, hc⟩ := place hp hm
  have hφ : ContinuousAt (fun z : ℝ => -1 / z - fullTurn * j) t := (continuousAt_const.div continuousAt_id h0).sub continuousAt_const
  have hφt : -1 / t - fullTurn * j = a := by rw [e]; ring
  have ht : Tendsto (fun z : ℝ => -1 / z - fullTurn * j) (𝓝 t) (𝓝 a) := by have := hφ.tendsto; rwa [hφt] at this
  have hs : ∀ᶠ z : ℝ in 𝓝 t, z ≠ 0 ∧ (z : ℂ).arg = (t : ℂ).arg := by
    rcases lt_or_gt_of_ne h0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      exact ⟨ne_of_lt hz, by rw [Complex.arg_ofReal_of_neg hz, Complex.arg_ofReal_of_neg h]⟩
    · filter_upwards [Ioi_mem_nhds h] with z hz
      exact ⟨ne_of_gt hz, by rw [Complex.arg_ofReal_of_nonneg (le_of_lt hz), Complex.arg_ofReal_of_nonneg h.le]⟩
  filter_upwards [ht.eventually (sum_loc hp ha hc), ht.eventually (Ioo_mem_nhds ha.1 ha.2),
    ht.eventually ((circle_fin p).isClosed.isOpen_compl.mem_nhds hc), hs] with z h1 h2 h3 ⟨h4, h5⟩
  have hd : ∀ {z : ℝ}, z ≠ 0 → z = -1 / (-1 / z) := fun hz => by field_simp
  have hn : ∀ {z : ℝ}, z ≠ 0 → (-1 : ℝ) / z ≠ 0 := fun hz => div_ne_zero (by norm_num) hz
  have hz : -1 / z = (-1 / z - fullTurn * j) + fullTurn * j := by ring
  refine ⟨?_, fun h => h3 ((mark_cover hp (hd h4) h2 hz (hn h4)).1 h)⟩
  rw [cover_val (hd h4) h2 hz (hn h4), cover_val (hd h0) ha e (hn h0), h1, h5]

/-- **Finitely many marks are off a neighbourhood of zero.** -/
theorem marks_fin (p : ConeProfile) {δ : ℝ} (hδ : 0 < δ) : {t : ℝ | p.realMark t ∧ δ ≤ |t|}.Finite := by
  have hF := turn_pos
  set A : Set ℝ := {0} ∪ {a : ℝ | N72_2Fin.circleMark p a}
  have hA : A.Finite := (finite_singleton _).union (circle_fin p)
  obtain ⟨B, hB⟩ := hA.isBounded.exists_norm_le
  set M : ℝ := 1 / (fullTurn * δ) + |B| / fullTurn
  have hJ : (Icc (-⌈M⌉) ⌈M⌉ : Set ℤ).Finite := finite_Icc _ _
  refine ((hJ.image2 (fun (j : ℤ) (a : ℝ) => -1 / (fullTurn * (j + a / fullTurn))) hA)).subset ?_
  rintro t ⟨h | ⟨j, a, ha, h⟩, ht⟩
  · rw [h, abs_zero] at ht; exact absurd hδ (not_lt.2 ht)
  have h0 : t ≠ 0 := fun e => by rw [e, abs_zero] at ht; exact absurd hδ (not_lt.2 ht)
  have haA : a ∈ A := by
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr ha
  have h1 : |coverLap t| ≤ 1 / (fullTurn * δ) := by
    unfold coverLap
    rw [abs_div, abs_neg, abs_one, abs_mul, abs_of_pos hF]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h2 : |a / fullTurn| ≤ |B| / fullTurn := by
    rw [abs_div, abs_of_pos hF]
    exact div_le_div_of_nonneg_right ((hB a haA).trans (le_abs_self B)) hF.le
  have h3 : |(j : ℝ)| ≤ M := by
    have : (j : ℝ) = coverLap t - a / fullTurn := by rw [h]; ring
    rw [this]; exact (abs_sub _ _).trans (add_le_add h1 h2)
  have h4 := abs_le.1 (h3.trans (Int.le_ceil M))
  refine ⟨j, ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩, a, haA, ?_⟩
  show -1 / (fullTurn * (j + a / fullTurn)) = t
  rw [← h, lap_eq]; field_simp

/-! ### The bounds -/

/-- **The lower bound on the two sides.** -/
theorem low_side (hp : p.good) (hr : p.a₀ ≤ p.r) {s : Side} (ht : 0 < s.sign * t) (hm : ¬p.realMark t) :
    -(lam p.K * (crit p.K + 3)) < s.sign * p.coverHeight t := by
  obtain ⟨a, j, h0, ha, e, -⟩ := place hp hm
  have hF := turn_pos
  have hK0 : 0 < p.K := by linarith [hp.1]
  have hl := N17_1Fin.lam_pos hK0
  obtain ⟨k0, k1, k2, -⟩ := N69_4Use.consts hp.1
  have hd : dual p.K * p.K = 16 := by unfold dual; field_simp
  have k3 : p.r = lam p.K * (p.c + 2) := by unfold ConeProfile.c; field_simp; ring
  have hr0 : 0 < p.r := lt_of_lt_of_le (by unfold ConeProfile.a₀ period; have := Real.pi_pos; have := N27_5Fin.chi_pos (N47_2Fin.dual_flowing hp.1); positivity) hr
  have hc : 0 < p.c + 2 := by rw [k3] at hr0; exact (mul_pos_iff_of_pos_left hl).1 hr0
  have hS := sum_range hp ha
  set S := p.clockwiseSum a
  have hv := cover_val (p := p) (t := t) (φ := -1 / t) (by field_simp) ha e (div_ne_zero (by norm_num) h0)
  have k4 : π * chi (dual p.K) = (crit p.K + 2) * lam p.K := N17_1Fin.chi_crit hK0
  have k5 : lam (dual p.K) = lam p.K + π * chi (dual p.K) / 2 := by rw [k1, k2]; ring
  rw [hv, k3]
  cases s
  · have h1 : t < 0 := by have : 0 < (-1 : ℝ) * t := ht; linarith
    have hj : (0 : ℝ) ≤ j := by
      have h2 : 0 < -1 / t := div_pos_of_neg_of_neg (by norm_num) h1
      have h3 : (-1 : ℝ) < j := by by_contra h; nlinarith [ha.2, not_lt.1 h]
      have h4 : (-1 : ℤ) < j := by exact_mod_cast h3
      exact_mod_cast (show (0 : ℤ) ≤ j by omega)
    rw [Complex.arg_ofReal_of_neg h1]
    show _ < (-1 : ℝ) * _
    have h5 := mul_pos hl (by linarith [hS.1] : 0 < S + 2)
    have h6 := mul_nonneg (mul_nonneg hj hl.le) hc.le
    nlinarith
  · have h1 : 0 < t := by have : 0 < (1 : ℝ) * t := ht; linarith
    have hj : (j : ℝ) ≤ -1 := by
      have h2 : -1 / t < 0 := div_neg_of_neg_of_pos (by norm_num) h1
      have h3 : (j : ℝ) < 0 := by by_contra h; nlinarith [ha.1, not_lt.1 h]
      have h4 : j < 0 := by exact_mod_cast h3
      exact_mod_cast (show j ≤ -1 by omega)
    rw [Complex.arg_ofReal_of_nonneg h1.le]
    show _ < (1 : ℝ) * _
    have h5 := mul_pos hl (by linarith [hS.2] : 0 < p.c + 2 - S)
    have h6 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ -1 - (j : ℝ)) hl.le) hc.le
    nlinarith

/-- **The upper bound from the reading of a walk.** -/
theorem up_side (hK : 4 < p.K) {s : Side} {v : ℝ} (h : s.sign * (v + s.θ * chi (dual p.K)) ≤ -lam (dual p.K)) : s.sign * v ≤ -lam p.K := by
  obtain ⟨c1, c2, c3⟩ := N47_2Fin.consts hK
  have h4 : s.θ * chi (dual p.K) = -s.sign * ((2 - dual p.K / 2) * lam (dual p.K) / 2) := by rw [← c2]; unfold Side.θ; ring
  rw [h4] at h
  cases s <;> simp only [Side.sign] at h ⊢ <;> rw [c1] <;> nlinarith

end IGBlueprint.Lib.N72_6Fin.Cel
