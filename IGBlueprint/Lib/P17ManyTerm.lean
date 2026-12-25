import IGBlueprint.Lib.P17ManyLog

/-!
# The term of one force point

`2 ∫ 1 / (Z D)` for the distance `Z` of the image of `y` and the signed distance `D` of one force point: bounded for a point on the
left and for a point beyond `y`; for a point below `y` which has met the driver it is `log (y - a) - log Z`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.BoundaryPoint.Many

/-- A solution of the centred equation, in integral form, with a null set of zeros. -/
structure ManyRow (V D : ℝ → ℝ) (a t : ℝ) : Prop where
  cont : ContinuousOn D (Icc 0 t)
  int : IntervalIntegrable (fun s => (D s)⁻¹) volume 0 t
  eq : ∀ r ∈ Icc 0 t, D r = a - V r + 2 * ∫ s in (0 : ℝ)..r, (D s)⁻¹
  ne : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → D s ≠ 0

variable {V D Z : ℝ → ℝ} {a y t M c U : ℝ}

theorem manyRow_left (ht : 0 ≤ t) (hD : ManyRow V D a t) (hZ : ManyRow V Z y t) (hV0 : V 0 = 0)
    (hV : ∀ r ∈ Icc 0 t, |V r| ≤ M) (ha : a ≤ 0) (hy : 0 < y) (hD0 : ∀ r ∈ Icc 0 t, D r ≤ 0)
    (hZ0 : ∀ r ∈ Icc 0 t, 0 < Z r) (hU : max 1 y + max 1 (-a) + 4 * M + 4 * t ≤ U) :
    |2 * ∫ s in (0 : ℝ)..t, (Z s)⁻¹ * (D s)⁻¹| ≤
      |Real.log (y - a)| + (|Real.log (y - a)| + |Real.log U|) := by
  have hm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have h1 := (manyLog_gap ht hD.cont hZ.cont hD.int hD.eq hZ.eq (ha.trans_lt hy) hZ0 hD.ne).2
  have hneg : ∀ r, ∫ s in (0 : ℝ)..r, (-D s)⁻¹ = -∫ s in (0 : ℝ)..r, (D s)⁻¹ := fun r => by
    simp only [inv_neg, intervalIntegral.integral_neg]
  have h2 := le_of_reflected (e := Z) (U := fun r => -V r) (c := y) (M := M) hZ.cont hZ.int
    (fun r hr => (hZ.eq r hr).trans (by ring)) (by simp [hV0])
    (fun r hr => by rw [abs_neg]; exact hV r hr) t hm
  have h3 := le_of_reflected (e := fun r => -D r) (U := V) (c := -a) (M := M) hD.cont.neg
    (hD.int.neg.congr_ae (ae_of_all _ fun s => by simp))
    (fun r hr => by
      have h := hD.eq r hr
      have h' := hneg r
      show -D r = -a + V r + 2 * ∫ s in (0 : ℝ)..r, (-D s)⁻¹
      rw [h']
      linarith) hV0 hV t hm
  have h4 : 0 ≤ ∫ s in (0 : ℝ)..t, (Z s)⁻¹ :=
    intervalIntegral.integral_nonneg ht fun s hs => inv_nonneg.2 (hZ0 s hs).le
  have h5 : 0 ≤ ∫ s in (0 : ℝ)..t, (-D s)⁻¹ :=
    intervalIntegral.integral_nonneg ht fun s hs => inv_nonneg.2 (neg_nonneg.2 (hD0 s hs))
  rw [hneg t] at h5
  have h6 := abs_le.1 (manyLog_abs (l := y - a) (g := Z t - D t) (u := U) (by linarith)
    (by linarith [hZ.eq t hm, hD.eq t hm]) (by linarith))
  rw [h1, abs_le]
  constructor <;> linarith [h6.1, h6.2, neg_abs_le (Real.log (y - a)), le_abs_self (Real.log (y - a))]

theorem manyRow_far (ht : 0 ≤ t) (hD : ManyRow V D a t) (hZ : ManyRow V Z y t) (hya : y < a)
    (hD0 : ∀ r ∈ Icc 0 t, 0 ≤ D r) (hZ0 : ∀ r ∈ Icc 0 t, 0 < Z r) (hc : 0 < c) (hcD : c ≤ D t - Z t) :
    |2 * ∫ s in (0 : ℝ)..t, (Z s)⁻¹ * (D s)⁻¹| ≤
      |Real.log (a - y)| + (|Real.log c| + |Real.log (a - y)|) := by
  have hm : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hle := loewner_le hZ.cont hD.cont hZ.int hD.int hZ.eq hD.eq hya.le hD0 hD.ne
  have h1 := (manyLog_gap ht hZ.cont hD.cont hZ.int hZ.eq hD.eq hya
    (fun r hr => (hZ0 r hr).trans_le (hle r hr)) hZ.ne).2
  have e : ∫ s in (0 : ℝ)..t, (Z s)⁻¹ * (D s)⁻¹ = ∫ s in (0 : ℝ)..t, (D s)⁻¹ * (Z s)⁻¹ :=
    intervalIntegral.integral_congr fun s _ => mul_comm _ _
  have h2 : ∫ s in (0 : ℝ)..t, (D s)⁻¹ ≤ ∫ s in (0 : ℝ)..t, (Z s)⁻¹ :=
    intervalIntegral.integral_mono_on ht hD.int hZ.int fun s hs => inv_anti₀ (hZ0 s hs) (hle s hs)
  have h6 := abs_le.1 (manyLog_abs (l := c) (g := D t - Z t) (u := a - y) hc hcD
    (by linarith [hZ.eq t hm, hD.eq t hm]))
  rw [e, h1, abs_le]
  constructor <;> linarith [h6.1, h6.2, neg_abs_le (Real.log (a - y)), le_abs_self (Real.log (a - y))]

theorem manyRow_near (ht : 0 ≤ t) (hD : ManyRow V D a t) (hZ : ManyRow V Z y t) (hay : a < y)
    (hZ0 : ∀ r ∈ Icc 0 t, 0 < Z r) (hDt : D t = 0) :
    2 * ∫ s in (0 : ℝ)..t, (Z s)⁻¹ * (D s)⁻¹ = Real.log (y - a) - Real.log (Z t) := by
  have h1 := (manyLog_gap ht hD.cont hZ.cont hD.int hD.eq hZ.eq hay hZ0 hD.ne).2
  rwa [hDt, sub_zero] at h1

/-- A force point of a path, up to a time before the end of its life. -/
theorem manyRow_of {w v : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {x : ℝ} {T : ℝ≥0} (hT : (T : ℝ≥0∞) < ζ)
    (hw : ContinuousOn w {r : ℝ≥0 | (r : ℝ≥0∞) < ζ}) (hv : ContinuousOn v {r : ℝ≥0 | (r : ℝ≥0∞) < ζ})
    (hi : IntervalIntegrable (fun s : ℝ => (w s.toNNReal - v s.toNNReal)⁻¹) volume 0 T)
    (hq : ∀ r : ℝ≥0, (r : ℝ≥0∞) < ζ → v r = x + ∫ s in (0 : ℝ)..r, 2 / (v s.toNNReal - w s.toNNReal))
    (hz : volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = v s.toNNReal} = 0) :
    ManyRow (fun u : ℝ => w u.toNNReal) (fun u : ℝ => v u.toNNReal - w u.toNNReal) x T := by
  have hlt : ∀ {r : ℝ}, r ≤ T → ((r.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ := fun hr =>
    (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr)).trans_lt hT
  have hcomp : ∀ {f : ℝ≥0 → ℝ}, ContinuousOn f {r : ℝ≥0 | (r : ℝ≥0∞) < ζ} →
      ContinuousOn (fun r : ℝ => f r.toNNReal) (Icc (0 : ℝ) T) := fun hf =>
    hf.comp continuous_real_toNNReal.continuousOn fun r hr => hlt hr.2
  refine ⟨(hcomp hv).sub (hcomp hw), hi.neg.congr_ae (ae_of_all _ fun s => ?_), fun r hr => ?_, ?_⟩
  · simp only [Pi.neg_apply, ← inv_neg, neg_sub]
  · have h3 := hq r.toNNReal (hlt hr.2)
    rw [Real.coe_toNNReal r hr.1] at h3
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at h3
    linarith
  · have h4 : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = v s.toNNReal} :=
      measure_eq_zero_iff_ae_notMem.1 hz
    filter_upwards [h4] with s hs hsT h0
    exact hs ⟨hsT.1.le, hlt hsT.2, (sub_eq_zero.1 h0).symm⟩

/-- The integral of a finite sum with weights. -/
theorem manyTerm_sum {ι : Type*} (s : Finset ι) (q : ι → ℝ) (f : ι → ℝ → ℝ)
    (h : ∀ i, IntervalIntegrable (f i) volume 0 t) :
    IntervalIntegrable (fun r => ∑ i ∈ s, q i * f i r) volume 0 t ∧
      ∫ r in (0 : ℝ)..t, ∑ i ∈ s, q i * f i r = ∑ i ∈ s, q i * ∫ r in (0 : ℝ)..t, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Finset.sum_insert hi]
    refine ⟨((h i).const_mul _).add h1, ?_⟩
    rw [intervalIntegral.integral_add ((h i).const_mul _) h1, intervalIntegral.integral_const_mul, h2]

/-- One bounded term. -/
theorem manyTerm_bound {p r J K : ℝ} (h : |2 * J| ≤ K) : p * (r * J) ≤ |p| * (|r| * K) := by
  have h1 : |J| ≤ K := by
    rw [abs_mul, abs_two] at h
    linarith [abs_nonneg J]
  calc p * (r * J) ≤ |p * (r * J)| := le_abs_self _
    _ = |p| * (|r| * |J|) := by rw [abs_mul, abs_mul]
    _ ≤ |p| * (|r| * K) := by gcongr

end IGBlueprint.Lib.BoundaryPoint.Many
