import IGBlueprint.Lib.N4_1ImageRealChart

/-!
# Node 4.1, the law of the image: the `RChart` of a `Setup`
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

/-- The bound of the chart data. It does not depend on the path. -/
def bigM (K c : ℝ) : ℝ := |c| + 2 * K ^ 5 + 6 * K ^ 3 + 2 * K ^ 2 + 3 * K

theorem end_continuous (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ} (hx : x ≠ 0)
    (h : a.toDrive.exposed x S) : Continuous (endAt a S x) := by
  have h1 := (end_facts hW hW0 hx h).2.2.1
  have h2 : Continuous fun u : ℝ => ((min u.toNNReal S : ℝ≥0) : ℝ) := by fun_prop
  have h3 := h1.comp_continuous h2 fun u => ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right _ _)⟩
  refine h3.congr fun u => ?_
  show (flow a ((min u.toNNReal S : ℝ≥0) : ℝ).toNNReal x).re = _
  rw [Real.toNNReal_coe]
  rfl

theorem end_deriv (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ} (hx : x ≠ 0)
    (h : a.toDrive.exposed x S) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) S) :
    HasDerivAt (endAt a S x) (2 / (endAt a S x t - a.toDrive.realDriver t)) t := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := end_facts hW hW0 hx h
  have hw : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hne : ∀ t ∈ Icc (0 : ℝ) S, (flow a t.toNNReal x).re - a.toDrive.realDriver t ≠ 0 := by
    intro t ht
    rcases lt_or_gt_of_ne hx with h | h
    · exact (sub_neg.2 (h6 h t ht)).ne
    · exact (sub_pos.2 (h5 h t ht)).ne'
  have := hasDerivAt_prim (F := endAt a S x) (T := S) (c := x)
    (φ := fun u => 2 / ((flow a u.toNNReal x).re - a.toDrive.realDriver u))
    (continuousOn_const.div (h3.sub hw.continuousOn) hne)
    (fun t ht => by rw [endAt_eq ht, h4 t ht]) ht
  rwa [endAt_eq (Ioo_subset_Icc_self ht)]

theorem seen_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) :
    seen A l r a t.toNNReal = Icc (endAt a S (A.wall l) t) (endAt a S (A.wall r) t) := by
  rw [endAt_eq ht, endAt_eq ht]; rfl

variable (H : Setup N A B l r K a b S s f)
include H

/-- The image of the left end is bounded. -/
theorem Setup.left_bound {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (s S)) :
    |(flow b u.toNNReal (B.wall l)).re| ≤ |B.wall l| + 2 * K ^ 5 := by
  have hK0 : 0 < K := by linarith [H.one]
  obtain ⟨-, -, h3, h4, h5, h6⟩ := end_facts H.cW H.W0 H.Bl.ne (H.chart.ends l (Or.inl rfl)).2.1
  rw [h4 u hu]
  have h1 : ‖∫ v in (0 : ℝ)..u, 2 / ((flow b v.toNNReal (B.wall l)).re -
      b.toDrive.realDriver v)‖ ≤ 2 * K ^ 2 * |u - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    rw [uIoc_of_le hu.1] at hv
    have hg := (H.image_gap ⟨hv.1.le, hv.2.trans hu.2⟩).1
    have hp : 0 < K⁻¹ * K⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_two, abs_sub_comm, abs_of_pos (hp.trans_le hg)]
    calc _ ≤ 2 / (K⁻¹ * K⁻¹) := div_le_div_of_nonneg_left zero_le_two hp hg
      _ = 2 * K ^ 2 := by field_simp
  rw [sub_zero, abs_of_nonneg hu.1, Real.norm_eq_abs] at h1
  calc _ ≤ |B.wall l| + |_| := abs_add_le _ _
    _ ≤ |B.wall l| + 2 * K ^ 2 * u := by gcongr
    _ ≤ |B.wall l| + 2 * K ^ 2 * K ^ 3 := by gcongr; exact hu.2.trans H.clock_le
    _ = _ := by ring

theorem Setup.value_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) {x : ℝ}
    (hx : x ∈ seen A l r a t.toNNReal) : |gR f t x| ≤ |B.wall l| + 2 * K ^ 5 + 2 * K ^ 2 := by
  have hK0 : 0 < K := by linarith [H.one]
  have hτ : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
  have hL : (flow a t.toNNReal (A.wall l)).re ∈ seen A l r a t.toNNReal :=
    left_mem_Icc.2 (hx.1.trans hx.2)
  have h1 := H.slope ht hL hx hx.1
  have h2 := abs_le.1 (H.bounds ht _ hL).2.2.2.2
  have h3 := abs_le.1 (H.bounds ht _ hx).2.2.2.2
  have hsm : (s t.toNNReal : ℝ) ∈ Icc (0 : ℝ) (s S) :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (H.chart.mono.monotoneOn hτ (mem_Iic.2 le_rfl) hτ)⟩
  have h4 := H.left_bound hsm
  rw [Real.toNNReal_coe, ← (H.ends ht).1] at h4
  have h5 : 0 ≤ K⁻¹ * (x - (flow a t.toNNReal (A.wall l)).re) :=
    mul_nonneg (inv_pos.2 hK0).le (by linarith [hx.1])
  have h6 : K * (x - (flow a t.toNNReal (A.wall l)).re) ≤ K * (2 * K) :=
    mul_le_mul_of_nonneg_left (by linarith [h2.1, h3.2]) hK0.le
  have h7 := abs_le.1 h4
  rw [abs_le]
  constructor <;> nlinarith [h7.1, h7.2, h1.1, h1.2]

/-- **The real chart of an image chart.** -/
theorem Setup.real : RChart S K (bigM K (B.wall l)) a.toDrive.realDriver b.toDrive.realDriver
    (clockAt s S) (endAt a S (A.wall l)) (endAt a S (A.wall r)) (gR f) (dR f) (hR f) (jR f)
    (vR a f) := by
  have hK := H.one
  have hK0 : 0 < K := by linarith
  have hEl := (H.chart.ends l (Or.inl rfl)).1
  have hEr := (H.chart.ends r (Or.inr rfl)).1
  have hp5 : 0 ≤ K ^ 5 := by positivity
  have hp3 : 0 ≤ K ^ 3 := by positivity
  have hp2 : 0 ≤ K ^ 2 := by positivity
  have hsl := fun {t : ℝ} (ht : t ∈ Icc (0 : ℝ) S) => slice_facts H.chart hK0 H.cw ht
  have hU : ∀ {t x : ℝ}, t ∈ Icc (0 : ℝ) S →
      (t, x) ∈ {p : ℝ × ℝ | endAt a S (A.wall l) p.1 < p.2 ∧ p.2 < endAt a S (A.wall r) p.1} →
      x ∈ seen A l r a t.toNNReal := fun ht hx => by
    rw [seen_eq ht]; exact ⟨hx.1.le, hx.2.le⟩
  have hcont : ∀ {G : ℝ≥0 → ℂ → ℂ}, (∀ t₀ ≤ S, ∃ (O : Set ℂ) (δ : ℝ), IsOpen O ∧ 0 < δ ∧
      (∀ x ∈ seen A l r a t₀, (x : ℂ) ∈ O) ∧
      ContinuousOn (fun p : ℝ≥0 × ℂ => G p.1 p.2) (nearT S t₀ δ ×ˢ O)) →
      ContinuousOn (fun p : ℝ × ℝ => (G p.1.toNNReal p.2).re)
        (Icc (0 : ℝ) S ×ˢ univ ∩
          {p | endAt a S (A.wall l) p.1 < p.2 ∧ p.2 < endAt a S (A.wall r) p.1}) := fun h =>
    (contOn_seen h).mono fun p hp => ⟨hp.1.1, hU hp.1.1 hp.2⟩
  refine ⟨hK, by unfold bigM; positivity, S.2, H.chart.size.1,
    H.cw.comp continuous_real_toNNReal, H.cW.comp continuous_real_toNNReal, H.clock_continuous,
    H.clock_zero, fun t ht => H.clock_deriv ht, end_continuous H.cw H.w0 H.Al.ne hEl,
    end_continuous H.cw H.w0 H.Ar.ne' hEr, fun t ht => end_deriv H.cw H.w0 H.Al.ne hEl ht,
    fun t ht => end_deriv H.cw H.w0 H.Ar.ne' hEr ht, fun t ht => ?_, fun t ht => ?_,
    ⟨fun t ht x hx => ((hsl ht).2 x (hU ht hx)).2.1,
      fun t ht x hx => ((hsl ht).2 x (hU ht hx)).2.2.1,
      fun t ht x hx => ((hsl ht).2 x (hU ht hx)).2.2.2.1,
      fun t ht x hx => ((hsl (Ioo_subset_Icc_self ht)).2 x
        (hU (Ioo_subset_Icc_self ht) hx)).2.2.2.2.2.2 ht.1 ht.2, hcont ?_,
      hcont (G := fun t => deriv (f t)) ?_, hcont (G := fun t => deriv (deriv (f t))) ?_,
      hcont (G := fun t => chartVelocity (f t) (a.W t)) ?_, fun t ht x hx => ?_⟩,
    fun t ht x hx => ?_, fun t ht => H.driver ht, fun t ht x hx y hy hxy => ?_,
    fun t ht x hx hxw => ?_, fun t ht => ((hsl ht).2 _ (hsl ht).1).2.2.2.2.2.1⟩
  · rw [endAt_eq ht]; exact (H.chart.gap _ (Real.toNNReal_le_iff_le_coe.2 ht.2)).1
  · rw [endAt_eq ht]; exact (H.chart.gap _ (Real.toNNReal_le_iff_le_coe.2 ht.2)).2
  · intro t₀ ht₀
    obtain ⟨O, δ, hO, -, hδ, h1, h0, -⟩ := chart_local H.chart hK0 H.cw ht₀
    exact ⟨O, δ, hO, hδ, (h1 t₀ ⟨ht₀, by simpa using hδ⟩).1, h0⟩
  · intro t₀ ht₀
    obtain ⟨O, δ, hO, -, hδ, h1, -, h2, -⟩ := chart_local H.chart hK0 H.cw ht₀
    exact ⟨O, δ, hO, hδ, (h1 t₀ ⟨ht₀, by simpa using hδ⟩).1, h2⟩
  · intro t₀ ht₀
    obtain ⟨O, δ, hO, -, hδ, h1, -, -, h2, -⟩ := chart_local H.chart hK0 H.cw ht₀
    exact ⟨O, δ, hO, hδ, (h1 t₀ ⟨ht₀, by simpa using hδ⟩).1, h2⟩
  · intro t₀ ht₀
    obtain ⟨O, δ, hO, -, hδ, h1, -, -, -, h2, -⟩ := chart_local H.chart hK0 H.cw ht₀
    exact ⟨O, δ, hO, hδ, (h1 t₀ ⟨ht₀, by simpa using hδ⟩).1, h2⟩
  · have hxs := hU ht hx
    obtain ⟨b1, b2, b3, b4, -⟩ := H.bounds ht x hxs
    have hKi : 0 < K⁻¹ := inv_pos.2 hK0
    have hc : 0 ≤ |B.wall l| := abs_nonneg _
    have hKM : K ≤ bigM K (B.wall l) := by unfold bigM; linarith
    refine ⟨(H.value_bound ht hxs).trans (by unfold bigM; linarith),
      (abs_le.2 ⟨by linarith, b2⟩).trans hKM, b3.trans hKM, b4.trans hKM, ?_⟩
    obtain ⟨hw, hs⟩ := hsl ht
    by_cases hxw : x = a.toDrive.realDriver t
    · rw [hxw, (hs _ hw).2.2.2.2.2.1, abs_mul]
      have := (H.bounds ht _ hw).2.2.1
      have h3 : |(-3 : ℝ)| = 3 := by norm_num
      rw [h3]; unfold bigM; linarith
    · rw [(hs x hxs).2.2.2.2.1 hxw]
      refine (velocity_bound (K := K) (g := gR f t) (h := hR f t) hK hw
        (fun y hy => (hs y hy).2.1) (fun y hy => (hs y hy).2.2.1)
        (fun y hy => ⟨(H.bounds ht y hy).1, (H.bounds ht y hy).2.1, (H.bounds ht y hy).2.2.1⟩)
        (fun y hy z hz hyz => H.slope ht hy hz hyz) hxs hxw).trans ?_
      unfold bigM; linarith
  · rw [← seen_eq ht] at hx
    obtain ⟨b1, b2, b3, -, b5⟩ := H.bounds ht x hx
    exact ⟨b1, b2, b3, b5⟩
  · rw [← seen_eq ht] at hx hy
    exact H.slope ht hx hy hxy
  · rw [← seen_eq ht] at hx
    exact ((hsl ht).2 x hx).2.2.2.2.1 hxw

end IGBlueprint.Lib.N4_1Image
