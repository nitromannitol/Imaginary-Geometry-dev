import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N5_2FinC

/-!
# Node 62.7: the data of the slit and of the chords

`slitStep : SlitStep`. `slit_valid`: the boundary data of the slit are piecewise constant. `data_valid`: so are the data of
every chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin

theorem port_left (a : Arrival) : a.port .left = a.corners.1 := rfl
theorem port_right (a : Arrival) : a.port .right = a.corners.2 := rfl

/-- **The law of the jumps and the seam give the data of the slit.** -/
theorem slitStep : SlitStep := by
  intro a hz hr hj hs
  obtain ⟨⟨⟨-, -, hst, -⟩, hop, hfi⟩, -⟩ := hr
  obtain ⟨-, ⟨-, hhy, htip, hl, hrr⟩, -⟩ := hj.1
  exact ⟨hz, hst, hop, hfi, hhy, hs.1, htip, hl, hrr, fun s => (hs.2 s).1, fun s => (hs.2 s).2⟩

section Slit

variable {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam)
include S

theorem re_cont : Continuous fun t : ℝ => (value (a.stem.hydroChart (realPt t))).re := by
  have h : ∀ t : ℝ, (value (a.stem.hydroChart (realPt t))).re = (hf a.stem t).re := fun t => by rw [S.f_real, value_pt]
  simp only [h]
  exact Complex.continuous_re.comp (S.cont.comp_continuous Complex.continuous_ofReal ofReal_mem_Hc)

theorem old_eq {t w : ℝ} (ht : t ∉ Icc (a.port .left) (a.port .right)) (hw : (value (a.stem.hydroChart (realPt t))).re = w) :
    a.oldVertex w = t := by
  rw [S.f_real, value_pt] at hw
  obtain ⟨h1, h2⟩ := S.out_real ht
  have h3 : a.stem.hydroChart (realPt t) = realPt w := by rw [S.f_real, h2, hw]; rfl
  have h4 : a.stem.hydroChart (realPt (a.oldVertex w)) = realPt w :=
    Classical.epsilon_spec (p := fun t : ℝ => a.stem.hydroChart (realPt t) = realPt w) ⟨t, h3⟩
  by_cases h5 : a.oldVertex w ∈ Icc (a.port .left) (a.port .right)
  · exfalso
    have h6 := S.inner_mem h5
    rw [h4] at h6
    have h7 : (w : ℂ) = a.x := S.trace_real (w := (w : ℂ)) h6 (by simp)
    exact h1 (by rw [hw]; exact_mod_cast h7)
  · refine S.re_inj h5 ht ?_
    rw [S.f_real] at h4
    rw [show hf a.stem (a.oldVertex w) = (w : ℂ) from pt_inj h4, hw]; simp

/-- **The data of the slit are piecewise constant.** -/
theorem slit_valid (hb : a.b.valid) : a.slitData.valid := by
  intro y hy
  have hy' : y ∉ insert a.corners.1 (insert a.seam (insert a.corners.2 (a.angleData.changes.image a.oldVertex))) := hy
  simp only [Finset.mem_insert, not_or] at hy'
  obtain ⟨h1, h2, h3, h4⟩ := hy'
  have hm : a.corners.1 < a.seam ∧ a.seam < a.corners.2 := S.mid
  have hout : (∀ᶠ z in 𝓝 y, z < a.corners.1 ∨ a.corners.2 < z) → y < a.corners.1 ∨ a.corners.2 < y →
      ∀ᶠ z in 𝓝 y, a.slitData.value z = a.slitData.value y := by
    intro h5 h6
    have h7 : y ∉ Icc (a.port .left) (a.port .right) := fun h => by
      rcases h6 with h6 | h6
      · exact absurd h.1 (not_le.2 h6)
      · exact absurd h.2 (not_le.2 h6)
    have h8 : (value (a.stem.hydroChart (realPt y))).re ∉ a.b.changes := fun h =>
      h4 (Finset.mem_image.2 ⟨_, h, old_eq S h7 rfl⟩)
    have h9 := ((re_cont S).tendsto y).eventually (hb _ h8)
    filter_upwards [h5, h9] with z hz hz'
    show (if z < a.corners.1 ∨ a.corners.2 < z then _ else _) = (if y < a.corners.1 ∨ a.corners.2 < y then _ else _)
    rw [ite_eq_left hz, ite_eq_left h6]
    show a.b.value _ + _ = a.b.value _ + _
    rw [hz']
  have hin : ∀ z, a.corners.1 < z → z < a.corners.2 →
      a.slitData.value z = arriveHeight a.k a.index (if z < a.seam then .left else .right) := fun z hz hz' =>
    ite_eq_right (not_or.2 ⟨not_lt.2 hz.le, not_lt.2 hz'.le⟩)
  rcases lt_or_gt_of_ne h1 with h5 | h5
  · exact hout ((gt_mem_nhds h5).mono fun z hz => .inl hz) (.inl h5)
  rcases lt_or_gt_of_ne h3 with h6 | h6
  · rcases lt_or_gt_of_ne h2 with h7 | h7
    · filter_upwards [lt_mem_nhds h5, gt_mem_nhds h7] with z hz hz'
      rw [hin z hz (hz'.trans hm.2), hin y h5 h6, ite_eq_left hz', ite_eq_left h7]
    · filter_upwards [lt_mem_nhds h7, gt_mem_nhds h6] with z hz hz'
      rw [hin z (hm.1.trans hz) hz', hin y h5 h6, ite_eq_right (not_lt.2 hz.le), ite_eq_right (not_lt.2 h7.le)]
  · exact hout ((lt_mem_nhds h6).mono fun z hz => .inr hz) (.inr h6)

omit S in
theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

omit S in
theorem sign_cancel (s : Side) (y : ℝ) : s.sign * (s.sign * y) = y := by rw [← mul_assoc, sign_sq, one_mul]

omit S in
theorem viewed_valid (hb : a.slitData.valid) (s : Side) (u : ℝ) : ((a.viewedData s).withHeight u).valid := by
  intro y hy
  have h1 : a.port s + s.sign * y ∉ a.slitData.changes := fun h =>
    hy (Finset.mem_image.2 ⟨_, h, by rw [add_sub_cancel_left, sign_cancel]⟩)
  have hc : Continuous fun y : ℝ => a.port s + s.sign * y := by fun_prop
  filter_upwards [(hc.tendsto y).eventually (hb _ h1)] with z hz
  show s.sign * a.slitData.value (a.port s + s.sign * z) + u = s.sign * a.slitData.value (a.port s + s.sign * y) + u
  rw [hz]

omit S in
theorem target_real {r x : ℝ} (hx : x ≠ r) : (value (targetMap (-r) (realPt x))).re = r * x / (r - x) := by
  have h1 : ¬ ((x : ℂ) = -((-r : ℝ) : ℂ)) := fun h => hx (by
    have : (x : ℂ) = (r : ℂ) := by rw [h]; push_cast; ring
    exact_mod_cast this)
  show (value (if (x : ℂ) = -((-r : ℝ) : ℂ) then pole else pt (((-r : ℝ) : ℂ) * x / (((-r : ℝ) : ℂ) + x)))).re = _
  rw [ite_eq_right h1, value_pt]
  have h2 : ((-r : ℝ) : ℂ) * x / (((-r : ℝ) : ℂ) + x) = ((r * x / (r - x) : ℝ) : ℂ) := by
    have h3 : (r : ℂ) - x ≠ 0 := by
      intro h; exact hx (by exact_mod_cast (sub_eq_zero.1 h).symm)
    have h4 : (((-r : ℝ) : ℂ) + x) ≠ 0 := by
      intro h; apply h3; rw [← neg_eq_zero, ← h]; push_cast; ring
    push_cast at h4 ⊢
    field_simp
    ring
  rw [h2, Complex.ofReal_re]

omit S in
theorem intermediate_valid {b : Steps} (hb : b.valid) (k : ℝ) {r : ℝ} (hr : 0 < r) : (Arrival.intermediate k r b).valid := by
  intro y hy
  have hy' : y ∉ insert r ((b.changes.erase (-r)).image (fun x => r*x/(x+r))) := hy
  simp only [Finset.mem_insert, not_or] at hy'
  obtain ⟨h1, h2⟩ := hy'
  have h0 : r - y ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h3 : r * y / (r - y) ∉ b.changes := fun h => by
    refine h2 (Finset.mem_image.2 ⟨_, Finset.mem_erase.2 ⟨fun h4 => ?_, h⟩, ?_⟩)
    · rw [div_eq_iff h0] at h4
      have : r * r = 0 := by linarith
      exact hr.ne' (mul_self_eq_zero.1 this)
    · have h5 : r * y / (r - y) + r = r * r / (r - y) := by field_simp; ring
      show r * (r * y / (r - y)) / (r * y / (r - y) + r) = y
      rw [h5]; field_simp
  have hc : ContinuousAt (fun y : ℝ => r * y / (r - y)) y := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) h0
  have h4 : ∀ᶠ z in 𝓝 y, (r < z ↔ r < y) := by
    rcases lt_or_gt_of_ne h1 with h | h
    · filter_upwards [gt_mem_nhds h] with z hz using ⟨fun h' => absurd h' (not_lt.2 hz.le), fun h' => absurd h' (not_lt.2 h.le)⟩
    · filter_upwards [lt_mem_nhds h] with z hz using ⟨fun _ => h, fun _ => hz⟩
  filter_upwards [hc.tendsto.eventually (hb _ h3), h4, isOpen_ne.mem_nhds h1] with z hz hz' hz1
  show b.value (value (targetMap (-r) (realPt z))).re - (if r < z then period k else 0) =
    b.value (value (targetMap (-r) (realPt y))).re - (if r < y then period k else 0)
  rw [target_real hz1, target_real h1, hz]
  simp only [hz']

theorem width_pos : 0 < a.width := sub_pos.2 (S.mid.1.trans S.mid.2)

/-- **The data of every chord are piecewise constant.** -/
theorem data_valid (hb : a.b.valid) (j : ℕ) : (a.data j).valid := by
  have h := viewed_valid (slit_valid S hb) a.chosen (a.tilt j)
  show (if j < a.turns then _ else _ : Steps).valid
  split_ifs
  · exact intermediate_valid h _ (width_pos S)
  · exact h

end Slit

end IGBlueprint.Lib.N62_7Fin
