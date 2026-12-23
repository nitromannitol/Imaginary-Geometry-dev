import IGBlueprint.Lib.ExtYuFlowDet

/-! # The side ratio and the side derivative change little at late times -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtYuFlow

open IGBlueprint.Lib.ExtYuOne

variable {β W U Y Yu Yv Z : ℝ → ℝ} {a b c x L s t T ε : ℝ}

/-- The pointwise bound of both logarithmic derivatives. -/
theorem pt {p z : ℝ} (hz : 0 < z) (hp : z ≤ p) (ha : z ≤ a) (hab : a ≤ b) (hL : b - a ≤ L)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ 2 / (p * a) - 2 / (p * b) ∧
      2 / (p * a) - 2 / (p * b) ≤ 2 * L ^ s * z ^ (-(2 + s)) := by
  have hp0 := hz.trans_le hp
  have ha0 := hz.trans_le ha
  have hb0 := ha0.trans_le hab
  have hd : 0 ≤ b - a := by linarith
  have hL0 := hd.trans hL
  have e : 2 / (p * a) - 2 / (p * b) = 2 * (b - a) / b * (1 / (p * a)) := by field_simp
  have h1 : b - a ≤ L ^ s * b ^ (1 - s) := by
    calc b - a = (b - a) ^ s * (b - a) ^ (1 - s) := by
          rw [← Real.rpow_add_of_nonneg hd hs (by linarith), add_sub_cancel, Real.rpow_one]
      _ ≤ L ^ s * b ^ (1 - s) := by gcongr; linarith
  have h2 : b ^ (1 - s) = b * b ^ (-s) := by
    rw [show 1 - s = 1 + -s by ring, Real.rpow_add hb0, Real.rpow_one]
  have h3 : b ^ (-s) ≤ z ^ (-s) := Real.rpow_le_rpow_of_nonpos hz (ha.trans hab) (by linarith)
  have h4 : z ^ (-(2 + s)) = z ^ (-s) * (1 / (z * z)) := by
    rw [show -(2 + s) = -s + -2 by ring, Real.rpow_add hz, Real.rpow_neg hz.le 2, Real.rpow_two, one_div,
      pow_two]
  have h5 : 0 ≤ L ^ s := Real.rpow_nonneg hL0 s
  rw [e]
  refine ⟨by positivity, ?_⟩
  have h6 : 2 * (b - a) / b ≤ 2 * L ^ s * z ^ (-s) := by
    rw [div_le_iff₀ hb0]
    calc 2 * (b - a) ≤ 2 * (L ^ s * (b * b ^ (-s))) := by rw [← h2]; linarith
      _ ≤ 2 * (L ^ s * (b * z ^ (-s))) := by gcongr
      _ = _ := by ring
  rw [h4]
  calc 2 * (b - a) / b * (1 / (p * a)) ≤ 2 * L ^ s * z ^ (-s) * (1 / (z * z)) := by gcongr
    _ = _ := by ring

theorem exp_inc {q I e : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hI : 0 ≤ I) (hIe : I ≤ e) :
    |q * Real.exp (-I) - q| ≤ e := by
  have h1 := Real.add_one_le_exp (-I)
  have h2 : Real.exp (-I) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem pow_int (hZ : Tk β 0 Z) (hT : 0 < T) (hTt : T ≤ t) (p : ℝ) :
    IntervalIntegrable (fun r => Z r ^ p) volume T t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hTt]
  exact hZ.cont.continuousOn.rpow_const fun r hr => Or.inl (hZ.pos r (hT.trans_le hr.1)).ne'

theorem gap_bd {A B : ℝ → ℝ} (hA : Tk W a A) (hB : Tk W b B) (ha : 0 ≤ a) (hab : a < b) (ht : 0 ≤ t) :
    0 < B t - A t ∧ B t - A t ≤ b - a := by
  have hb := ha.trans_lt hab
  rw [(gap hA hB hb ht).2]
  have h0 : 0 < b - a := by linarith
  refine ⟨mul_pos h0 (Real.exp_pos _), mul_le_of_le_one_right h0.le (Real.exp_le_one_iff.2 ?_)⟩
  rw [neg_nonpos]
  exact intervalIntegral.integral_nonneg ht fun s hs => div_nonneg zero_le_two
    (mul_nonneg (Tk.nonneg hA ha hs.1) (Tk.nonneg hB hb.le hs.1))

theorem rq_mem (hU : Tk W a U) (hu : Tk W b Yu) (hv : Tk W c Yv) (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (ht : 0 ≤ t) : 0 ≤ rq U Yu Yv t ∧ rq U Yu Yv t ≤ 1 := by
  have h1 := gap_bd hU hu ha hab ht
  have h2 := gap_bd hu hv (ha.trans hab.le) hbc ht
  have h3 : 0 < Yv t - U t := by linarith
  exact ⟨div_nonneg h1.1.le h3.le, (div_le_one h3).2 (by linarith)⟩

/-- The side ratio at late times. -/
theorem rq_inc (hZ : Tk β 0 Z) (hZU : ∀ t, 0 ≤ t → Z t ≤ U t) (hU : Tk W a U) (hu : Tk W b Yu)
    (hv : Tk W c Yv) (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hL : c - b ≤ L) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hT : 0 < T) (hTt : T ≤ t) (htail : ∫ r in T..t, Z r ^ (-(2 + s)) ≤ ε) :
    |rq U Yu Yv t - rq U Yu Yv T| ≤ 2 * L ^ s * ε := by
  have hb := ha.trans_lt hab
  have hc := hb.trans hbc
  have ht := hT.le.trans hTt
  obtain ⟨i1, g1⟩ := gap hU hu hb ht
  obtain ⟨i1', g1'⟩ := gap hU hu hb hT.le
  obtain ⟨i2, g2⟩ := gap hU hv hc ht
  obtain ⟨i2', g2'⟩ := gap hU hv hc hT.le
  have j1 := i1'.symm.trans i1
  have j2 := i2'.symm.trans i2
  have a1 := intervalIntegral.integral_add_adjacent_intervals i1' j1
  have a2 := intervalIntegral.integral_add_adjacent_intervals i2' j2
  have hI := intervalIntegral.integral_sub j1 j2
  set I := ∫ r in T..t, (2 / (U r * Yu r) - 2 / (U r * Yv r)) with hId
  have e : rq U Yu Yv t = rq U Yu Yv T * Real.exp (-I) := by
    have h1 : c - a ≠ 0 := by linarith
    have h2 : b - a ≠ 0 := by linarith
    rw [rq, rq, g1, g1', g2, g2', ← a1, ← a2, hI]
    rw [mul_div_mul_comm, mul_div_mul_comm, ← Real.exp_sub, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hp : ∀ r ∈ Icc T t, 0 ≤ 2 / (U r * Yu r) - 2 / (U r * Yv r) ∧
      2 / (U r * Yu r) - 2 / (U r * Yv r) ≤ 2 * L ^ s * Z r ^ (-(2 + s)) := fun r hr => by
    have hr0 := hT.trans_le hr.1
    have h1 := gap_bd hU hu ha hab hr0.le
    have h2 := gap_bd hu hv hb.le hbc hr0.le
    have h3 := hZU r hr0.le
    exact pt (hZ.pos r hr0) h3 (by linarith) (by linarith) (by linarith) hs hs1
  have hL0 : 0 ≤ L := by linarith
  have hI1 : I ≤ 2 * L ^ s * ε := by
    refine (intervalIntegral.integral_mono_on hTt (j1.sub j2) ((pow_int hZ hT hTt _).const_mul _)
      fun r hr => (hp r hr).2).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left htail (by positivity)
  obtain ⟨m1, m2⟩ := rq_mem hU hu hv ha hab hbc hT.le
  rw [e]
  exact exp_inc m1 m2 (intervalIntegral.integral_nonneg hTt fun r hr => (hp r hr).1) hI1

/-- The side derivative without the singular factor. -/
theorem dq_form (hU : Tk W 0 U) (hY : Tk W x Y) (hx : 0 < x) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => 2 / Y s ^ 2) volume 0 t ∧
    IntervalIntegrable (fun s => 2 * (Y s - U s) / (Y s ^ 2 * U s)) volume 0 t ∧
    dq U Y t = (Y t - U t) / x * Real.exp (∫ s in (0 : ℝ)..t, 2 / Y s ^ 2) := by
  obtain ⟨i1, g1⟩ := gap hU hY hx ht
  have i2 : IntervalIntegrable (fun s => 2 / Y s ^ 2) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact continuousOn_const.div (hY.cont.pow 2).continuousOn fun s hs =>
      (pow_pos (Tk.pos' hY hx hs.1) 2).ne'
  have e : ∀ s ∈ uIoc 0 t, 2 / (U s * Y s) - 2 / Y s ^ 2 = 2 * (Y s - U s) / (Y s ^ 2 * U s) := by
    intro s hs
    rw [uIoc_of_le ht] at hs
    have h1 := (hU.pos s hs.1).ne'
    have h2 := (hY.pos s hs.1).ne'
    field_simp
  refine ⟨i2, (i1.sub i2).congr e, ?_⟩
  rw [dq, ← intervalIntegral.integral_congr_ae (ae_of_all _ e), intervalIntegral.integral_sub i1 i2, g1,
    sub_zero, mul_div_assoc, mul_comm x, div_mul_cancel₀ _ hx.ne', ← Real.exp_add]
  congr 1; ring

/-- The side derivative at late times. -/
theorem dq_inc (hZ : Tk β 0 Z) (hZU : ∀ t, 0 ≤ t → Z t ≤ U t) (hU : Tk W 0 U) (hY : Tk W x Y)
    (hx : 0 < x) (hL : x ≤ L) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hT : 0 < T) (hTt : T ≤ t)
    (htail : ∫ r in T..t, Z r ^ (-(2 + s)) ≤ ε) : |dq U Y t - dq U Y T| ≤ 2 * L ^ s * ε := by
  have ht := hT.le.trans hTt
  have i := (dq_form hU hY hx ht).2.1
  have i' := (dq_form hU hY hx hT.le).2.1
  have j := i'.symm.trans i
  have a1 := intervalIntegral.integral_add_adjacent_intervals i' j
  have hp : ∀ r, 0 < r → 0 ≤ 2 * (Y r - U r) / (Y r ^ 2 * U r) ∧
      2 * (Y r - U r) / (Y r ^ 2 * U r) ≤ 2 * L ^ s * Z r ^ (-(2 + s)) := fun r hr0 => by
    have h1 := gap_bd hU hY le_rfl hx hr0.le
    have h3 := hZU r hr0.le
    have h4 := hZ.pos r hr0
    have h5 : U r ≠ 0 := (hU.pos r hr0).ne'
    have h6 : Y r ≠ 0 := (hY.pos r hr0).ne'
    have e : 2 * (Y r - U r) / (Y r ^ 2 * U r) = 2 / (Y r * U r) - 2 / (Y r * Y r) := by field_simp
    rw [e]
    exact pt h4 (by linarith) h3 (by linarith) (by linarith) hs hs1
  have hL0 : 0 ≤ L := by linarith
  have e : dq U Y t = dq U Y T * Real.exp (-∫ s in T..t, 2 * (Y s - U s) / (Y s ^ 2 * U s)) := by
    rw [dq, dq, ← a1, neg_add, Real.exp_add]
  rw [e]
  refine exp_inc (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)) ?_ ?_
  · refine intervalIntegral.integral_nonneg_of_ae_restrict hT.le ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => (hp s hs.1).1)
  · exact intervalIntegral.integral_nonneg hTt fun r hr => (hp r (hT.trans_le hr.1)).1
  · refine (intervalIntegral.integral_mono_on hTt j ((pow_int hZ hT hTt _).const_mul _)
      fun r hr => (hp r (hT.trans_le hr.1)).2).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left htail (by positivity)

end IGBlueprint.Lib.ExtYuFlow
