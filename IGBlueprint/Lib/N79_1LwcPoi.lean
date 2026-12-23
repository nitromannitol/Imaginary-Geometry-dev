import IGBlueprint.Lib.N79_2Glue

/-!
# Node 79.1, `LawCode`: the regular mean of a cut as an explicit Poisson integral

`N79_2Glue` gives a bounded periodic harmonic function on the strip with prescribed heights of the two edges. The function is written out here, so
that it can be seen to depend measurably on the data. The proofs are those of `N79_2StripPoisson`, `N79_2Cylinder` and `N79_2Glue`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Lwc

open IGBlueprint IGBlueprint.Lib.N79_2

variable {m : ℝ}

/-- The Poisson integral of `gL` on the left edge and `gR` on the right edge. -/
def cyl (m : ℝ) (gL gR : ℝ → ℝ) (z : ℂ) : ℝ := V m gL z + V m (fun s => gR (-s)) ((m : ℂ) - z)

theorem cyl_harmonic (hm : 0 < m) {gL gR : ℝ → ℝ} (hL : Measurable gL)
    (hR : Measurable gR) {C : ℝ} (hbL : ∀ s, |gL s| ≤ C) (hbR : ∀ s, |gR s| ≤ C) {T : ℝ}
    (hpL : Function.Periodic gL T) (hpR : Function.Periodic gR T) :
    InnerProductSpace.HarmonicOnNhd (cyl m gL gR) {z : ℂ | z.re ∈ Ioo 0 m} ∧
      (∀ z, cyl m gL gR (z + T * I) = cyl m gL gR z) ∧ (∀ z : ℂ, z.re ∈ Ioo 0 m → |cyl m gL gR z| ≤ C) ∧
      (∀ y, ContinuousAt gL y → Tendsto (fun x : ℝ => cyl m gL gR (x + y * I)) (𝓝[>] 0) (𝓝 (gL y))) ∧
      (∀ y, ContinuousAt gR y → Tendsto (fun x : ℝ => cyl m gL gR (x + y * I)) (𝓝[<] m) (𝓝 (gR y))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbL 0)
  set h : ℝ → ℝ := fun s => gR (-s) with hh
  have hh1 : Measurable h := hR.comp measurable_neg
  have hh2 : ∀ s, |h s| ≤ C := fun s => hbR _
  have hh3 : Function.Periodic h T := fun s => by
    simp only [hh]
    rw [neg_add, ← sub_eq_add_neg]
    exact hpR.sub_eq _
  have hmem {z : ℂ} (hz : z.re ∈ Ioo 0 m) : ((m : ℂ) - z).re ∈ Ioo 0 m := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hrefl : InnerProductSpace.HarmonicOnNhd (fun z => V m h ((m : ℂ) - z))
      {z : ℂ | z.re ∈ Ioo 0 m} := by
    intro z hz
    have hw := hmem hz
    have hU : IsOpen {z : ℂ | z.re ∈ Ioo 0 m} := isOpen_Ioo.preimage Complex.continuous_re
    have ha : AnalyticAt ℂ (fun z => F m h ((m : ℂ) - z)) z := by
      refine DifferentiableOn.analyticAt (s := {z : ℂ | z.re ∈ Ioo 0 m})
        (fun v hv => ?_) (hU.mem_nhds hz)
      exact ((differentiableAt_F hm (hmem hv) hh1 hh2).comp v
        (differentiableAt_id.const_sub _)).differentiableWithinAt
    have ha' := ha.harmonicAt_re.const_smul (c := (2 * m)⁻¹)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha'
    filter_upwards [hU.mem_nhds hz] with v hv
    change (2 * m)⁻¹ * (F m h ((m : ℂ) - v)).re = V m h ((m : ℂ) - v)
    rw [re_F hm (hmem hv) hh1 hh2, inv_mul_cancel_left₀ (mul_pos two_pos hm).ne']
  have hbd {z : ℂ} (hz : z.re ∈ Ioo 0 m) : |V m h ((m : ℂ) - z)| ≤ C * (z.re / m) := by
    have := abs_V_le hm (hmem hz) hh2
    rw [Complex.sub_re, Complex.ofReal_re, sub_div, div_self hm.ne', sub_sub_cancel] at this
    exact this
  refine ⟨fun z hz => (harmonicOnNhd_V hm hL hbL z hz).add (hrefl z hz), fun z => ?_, fun z hz => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · have h2 : (m : ℂ) - (z + T * I) + T * I = (m : ℂ) - z := by ring
    have h3 := V_periodic (m := m) hh3 ((m : ℂ) - (z + T * I))
    rw [h2] at h3
    show V m gL (z + T * I) + V m h ((m : ℂ) - (z + T * I)) = V m gL z + V m h ((m : ℂ) - z)
    rw [V_periodic hpL, ← h3]
  · have h1 := abs_V_le hm hz hbL
    have h2 := hbd hz
    refine (abs_add_le _ _).trans ?_
    nlinarith
  · have hzero : Tendsto (fun x : ℝ => V m h ((m : ℂ) - (x + y * I))) (𝓝[>] 0) (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => C * (x / m)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun x : ℝ => C * (x / m) := by fun_prop
        have h0 := hc.tendsto 0
        simp only [zero_div, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      have h := hbd (z := x + y * I) (by simpa using hx)
      simpa using h
    have := (tendsto_V hm hL hbL hy).add hzero
    rwa [add_zero] at this
  · have hsub : Tendsto (fun x : ℝ => m - x) (𝓝[<] m) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun x : ℝ => m - x) (𝓝 m) (𝓝 0) :=
          (continuous_const.sub continuous_id : Continuous fun x : ℝ => m - x).tendsto' m 0
            (sub_self m)
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 (mem_Iio.1 hx)
    have hzero : Tendsto (fun x : ℝ => V m gL (x + y * I)) (𝓝[<] m) (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => C * (1 - x / m)) (𝓝[<] m) (𝓝 0) := by
        have hc : Continuous fun x : ℝ => C * (1 - x / m) := by fun_prop
        have h0 := hc.tendsto m
        rw [div_self hm.ne', sub_self, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [Ioo_mem_nhdsLT hm] with x hx
      have h := abs_V_le hm (w := x + y * I) (by simpa using hx) hbL
      simpa using h
    have hcont : ContinuousAt h (-y) := by
      have h1 : ContinuousAt gR (- -y) := by rwa [neg_neg]
      exact h1.comp continuousAt_neg
    have hmain := (tendsto_V hm hh1 hh2 hcont).comp hsub
    rw [show h (-y) = gR y by simp only [hh, neg_neg]] at hmain
    have := hzero.add hmain
    rw [zero_add] at this
    refine this.congr fun x => ?_
    have h1 : (m : ℂ) - (x + y * I) = ((m - x : ℝ) : ℂ) + (-y : ℝ) * I := by
      push_cast; ring
    show V m gL (x + y * I) + V m h (((m - x : ℝ) : ℂ) + (-y : ℝ) * I) = V m gL (x + y * I) + V m h ((m : ℂ) - (x + y * I))
    rw [h1]

theorem cyl_cylinder {m : ℝ} (hm : 0 < m) (r driver force a b₁ b₂ : ℝ) {b : ℝ → ℝ}
    {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) (hbm : Measurable b) {C : ℝ} (hbb : ∀ u, |b u| ≤ C)
    (hbc : ∀ u ∈ Ioo (0 : ℝ) (2 * π), u ∉ S → ContinuousAt b u) :
    let u := (cyl m (fun y => leftData r driver force a b₁ b₂ y + r / (2 * π) * y) fun y => rightData r b y + r / (2 * π) * y)
    InnerProductSpace.HarmonicOnNhd u {z : ℂ | z.re ∈ Ioo 0 m} ∧
      (∀ z, u (z + (2 * π : ℝ) * I) = u z) ∧
      (∃ C, ∀ z : ℂ, z.re ∈ Ioo 0 m → |u z| ≤ C) ∧
      (∀ y : ℝ, (∀ j : ℤ, y ≠ driver + 2 * π * j ∧ y ≠ force + 2 * π * j) →
        Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0)
          (𝓝 (leftData r driver force a b₁ b₂ y + r / (2 * π) * y))) ∧
      (∀ y : ℝ, y - 2 * π * (⌊y / (2 * π)⌋ : ℤ) ∉ S →
        Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[<] m) (𝓝 (rightData r b y + r / (2 * π) * y))) := by
  set gL := fun y => leftData r driver force a b₁ b₂ y + r / (2 * π) * y with hgL
  set gR := fun y => rightData r b y + r / (2 * π) * y with hgR
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hbdL : ∀ y ∈ Ico (0 : ℝ) (2 * π), |gL y| ≤
      |a| + (|b₁| + |b₂|) + (|(⌊(-driver) / (2 * π)⌋ : ℝ)| + 2) * |r| + |r| := fun y hy => by
    have hn : |((⌊(y - driver) / (2 * π)⌋ : ℤ) : ℝ)| ≤
        |(⌊(-driver) / (2 * π)⌋ : ℝ)| + 2 := by
      have h1 : ⌊(-driver) / (2 * π)⌋ ≤ ⌊(y - driver) / (2 * π)⌋ :=
        Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith [hy.1]) h2.le)
      have h3 : ⌊(y - driver) / (2 * π)⌋ ≤ ⌊(-driver) / (2 * π)⌋ + 1 := by
        have h4 : (y - driver) / (2 * π) ≤ (-driver) / (2 * π) + 1 := by
          rw [div_add_one h2.ne']
          exact div_le_div_of_nonneg_right (by linarith [hy.2]) h2.le
        have := Int.floor_le_floor h4
        rwa [Int.floor_add_one] at this
      have h1' : ((⌊(-driver) / (2 * π)⌋ : ℤ) : ℝ) ≤ (⌊(y - driver) / (2 * π)⌋ : ℤ) := by
        exact_mod_cast h1
      have h3' : ((⌊(y - driver) / (2 * π)⌋ : ℤ) : ℝ) ≤
          (⌊(-driver) / (2 * π)⌋ : ℤ) + 1 := by exact_mod_cast h3
      have h5 := le_abs_self ((⌊(-driver) / (2 * π)⌋ : ℤ) : ℝ)
      have h6 := neg_abs_le ((⌊(-driver) / (2 * π)⌋ : ℤ) : ℝ)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hif : |if y - 2 * π * (⌊(y - driver) / (2 * π)⌋ : ℤ) < force then b₁ else b₂| ≤
        |b₁| + |b₂| := by
      split_ifs
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    have hl : |r / (2 * π) * y| ≤ |r| := by
      rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_of_nonneg hy.1, abs_of_pos h2,
        div_le_iff₀ h2]
      exact mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg _)
    have hnr : |((⌊(y - driver) / (2 * π)⌋ : ℤ) : ℝ) * r| ≤
        (|(⌊(-driver) / (2 * π)⌋ : ℝ)| + 2) * |r| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
    simp only [hgL, leftData]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl hif)) hnr)) hl)
  have hbdR : ∀ y ∈ Ico (0 : ℝ) (2 * π), |gR y| ≤ C + |r| := fun y hy => by
    have hf : ⌊y / (2 * π)⌋ = 0 :=
      Int.floor_eq_zero_iff.2 ⟨div_nonneg hy.1 h2.le, (div_lt_one h2).2 hy.2⟩
    have hl : |r / (2 * π) * y| ≤ |r| := by
      rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_of_nonneg hy.1, abs_of_pos h2,
        div_le_iff₀ h2]
      exact mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg _)
    simp only [hgR, rightData, hf, Int.cast_zero, mul_zero, zero_mul, sub_zero]
    exact (abs_add_le _ _).trans (add_le_add (hbb _) hl)
  have hpL : Function.Periodic gL (2 * π) := leftData_periodic r driver force a b₁ b₂
  have hpR : Function.Periodic gR (2 * π) := rightData_periodic r b
  have hmL : Measurable gL :=
    (measurable_leftData r driver force a b₁ b₂).add (measurable_id.const_mul _)
  have hmR : Measurable gR := (measurable_rightData r hbm).add (measurable_id.const_mul _)
  set CL := |a| + (|b₁| + |b₂|) + (|(⌊(-driver) / (2 * π)⌋ : ℝ)| + 2) * |r| + |r|
  obtain ⟨hu, hper, hub, hL, hR⟩ := cyl_harmonic hm hmL hmR
    (C := max CL (C + |r|))
    (fun y => (bounded_of_periodic h2 hpL hbdL y).trans (le_max_left _ _))
    (fun y => (bounded_of_periodic h2 hpR hbdR y).trans (le_max_right _ _)) hpL hpR
  exact ⟨hu, hper, ⟨_, hub⟩, fun y hy => hL y (continuousAt_leftData hy),
    fun y hy => hR y (continuousAt_rightData h0 hbc hy)⟩

theorem cyl_isCylinder {m : ℝ} (hm : 0 < m) (r driver force a b₁ b₂ : ℝ) (jumps : List (ℝ × ℝ))
    {e : ℝ → ℝ} (hec : Continuous e) (hei : Function.Injective e) :
    IsCylinder m r driver force a b₁ b₂ (readSteps (jumpSteps jumps) e (2 * π))
      (cyl m (fun y => leftData r driver force a b₁ b₂ y + r / (2 * π) * y)
        fun y => rightData r (readSteps (jumpSteps jumps) e (2 * π)).value y + r / (2 * π) * y) := by
  set bank := readSteps (jumpSteps jumps) e (2 * π) with hbank
  have h0 : (0 : ℝ) ∈ (bank.changes : Set ℝ) := by
    rw [hbank]; exact Finset.mem_insert_self _ _
  have hbm : Measurable bank.value := by
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact (measurable_jumpSteps jumps).comp hec.measurable
  obtain ⟨C, hC⟩ : ∃ C, ∀ u, |bank.value u| ≤ C := by
    refine ⟨(jumps.map fun m => |m.2|).sum, fun u => ?_⟩
    change |if u ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e u) else 0| ≤ _
    split_ifs
    · exact abs_jumpSteps_le jumps _
    · rw [abs_zero]
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _
  have hbc : ∀ u ∈ Ioo (0 : ℝ) (2 * π), u ∉ (bank.changes : Set ℝ) → ContinuousAt bank.value u := by
    intro u hu hn
    have h := eventually_readSteps (valid_of_jumps jumps) hec.continuousOn hei.injOn hu hn
    exact continuousAt_const.congr (h.mono fun z hz => hz.symm)
  obtain ⟨hu, hper, ⟨C', hC'⟩, hl, hr⟩ :=
    cyl_cylinder hm r driver force a b₁ b₂ h0 hbm hC hbc
  exact ⟨hu, fun z _ => hper z, ⟨C', fun z hz => hC' z hz⟩, hl,
    fun y hy => hr y (by simpa using hy)⟩

end IGBlueprint.Lib.N79_1Lwc
