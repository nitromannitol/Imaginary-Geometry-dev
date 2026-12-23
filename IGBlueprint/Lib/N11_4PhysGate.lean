import IGBlueprint.Lib.N11_4GateBound

/-!
# Node 11.4: the physical picture of a gate from a Jordan quadrilateral

`exists_physGate` turns a Jordan quadrilateral of the upper half plane, with four boundary points,
into the physical picture of a gate, at any scale `c`: the two rails lie on two opposite sides, and
the free length and the lower bound of the derivative, which `GateBounds` asks, depend only on a lower
bound `l` of the distances between opposite sides and on a radius `R` of a disc containing the
quadrilateral.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Complex Filter MeasureTheory
open scoped Topology

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N11_4RectChart
open QuantumZipper.CA.Koebe

theorem exists_physGate {R l : ℝ} (hR : 0 < R) (hl : 0 < l) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ {f : SphereMap} {D : Set ℂ}, Extended f half (pt '' D) → InjOn f (closure half) →
    D ⊆ closedBall 0 R → D ⊆ {z : ℂ | 0 < z.im} →
    ∀ {x0 x1 x2 x3 : ℝ}, x0 < x1 → x1 < x2 → x2 < x3 →
    (∀ u ∈ Icc x1 x2, ∀ v ∈ Iic x0 ∪ Ici x3, l ≤ dist (edge f u) (edge f v)) →
    (∀ u ∈ Icc x0 x1, ∀ v ∈ Icc x2 x3, l ≤ dist (edge f u) (edge f v)) →
    ∀ {c : ℝ}, 0 < c → ∃ a ∈ Icc δ 1, ∃ W : ℂ → Sph,
      ContinuousOn W withRails ∧ InjOn W withRails ∧
      MapsTo W rect ((fun z : ℂ => pt (c * z)) '' D) ∧
      (∀ z ∈ withRails, z.im = 0 → W z ∈ (fun u => pt (c * edge f u)) '' Icc x0 x1) ∧
      (∀ z ∈ withRails, z.im = 1 → W z ∈ (fun u => pt (c * edge f u)) '' Icc x2 x3) ∧
      DifferentiableOn ℂ (value ∘ W ∘ stretch a) (rectA a) ∧
      δ ≤ ‖deriv (value ∘ W ∘ stretch a) rCenter‖ / ‖(value ∘ W ∘ stretch a) rCenter‖ := by
  set M0 : ℝ := l ^ 2 / (Real.pi * R ^ 2) / 2 with hM0
  have hM00 : 0 < M0 := by
    have := Real.pi_pos
    positivity
  set m : ℝ := min M0 (1/4) with hm
  have hm0 : 0 < m := lt_min hM00 (by norm_num)
  set a : ℝ := min M0 1 / 4 with ha
  have ha0 : 0 < a := div_pos (lt_min hM00 one_pos) (by norm_num)
  have ha1 : a ≤ 1 := by
    have := min_le_right M0 1
    rw [ha]
    linarith
  set k : ℝ := l * Real.exp (-(2 * Real.pi / m)) / 2 ^ koebeDistExp / R with hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < 2 ^ koebeDistExp := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨min a k, lt_min ha0 hk0, (min_le_left _ _).trans ha1, ?_⟩
  intro f D hf hinj hDR hDh x0 x1 x2 x3 h01 h12 h23 hends hsides c hc
  obtain ⟨M, P, hM, hPd, hPc, hPi, hPD, hP0, hP1, -⟩ :=
    exists_rectChart hf hinj hDR h01 h12 h23 hl hends
  have hMM : M0 ≤ M := by
    rw [hM0]
    linarith
  have h4a : 4 * a ≤ M := by
    have := min_le_left M0 1
    rw [ha]
    linarith
  set q : ℂ → ℂ := fun z => ⟨a * z.re, z.im⟩ with hq
  have hqc : Continuous q := by
    have e : q = fun z => ((a * z.re : ℝ) : ℂ) + (z.im : ℂ) * I := by
      funext z
      exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    fun_prop
  have hqm : ∀ z ∈ withRails, q z ∈ closedRect M := by
    intro z hz
    refine ⟨?_, hz.2⟩
    show |a * z.re| ≤ M
    rw [abs_mul, abs_of_pos ha0]
    have : a * |z.re| ≤ a * 4 := mul_le_mul_of_nonneg_left hz.1.le ha0.le
    linarith
  have hqi : Function.Injective q := by
    intro z w h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    exact Complex.ext (mul_left_cancel₀ ha0.ne' h1) h2
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  set W : ℂ → Sph := fun z => pt (c * P (q z)) with hW
  have hrect : ∀ z ∈ rect, q z ∈ openRect M := by
    intro z hz
    refine ⟨?_, hz.2⟩
    show |a * z.re| < M
    rw [abs_mul, abs_of_pos ha0]
    have : a * |z.re| < a * 4 := mul_lt_mul_of_pos_left hz.1 ha0
    linarith
  have hsA : rectA a ⊆ openRect M := fun z hz => ⟨hz.1.trans_le h4a, hz.2⟩
  have he : EqOn (value ∘ W ∘ stretch a) (fun z => (c : ℂ) * P z) (rectA a) := by
    intro z _
    have e : q (stretch a z) = z := by
      apply Complex.ext
      · show a * (z.re / a) = z.re
        field_simp
      · rfl
    show (c : ℂ) * P (q (stretch a z)) = (c : ℂ) * P z
    rw [e]
  have hcen : rCenter ∈ rectA a := rCenter_rectA ha0
  have he' : value ∘ W ∘ stretch a =ᶠ[𝓝 rCenter] fun z => (c : ℂ) * P z :=
    eventuallyEq_of_mem ((isOpen_rectA a).mem_nhds hcen) he
  refine ⟨a, ⟨min_le_left _ _, ha1⟩, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OnePoint.continuous_coe.comp_continuousOn
      (continuousOn_const.mul (hPc.comp hqc.continuousOn hqm))
  · intro z hz w hw h
    have h1 := OnePoint.coe_injective h
    exact hqi (hPi (hqm z hz) (hqm w hw) (mul_left_cancel₀ hcc h1))
  · intro z hz
    exact ⟨P (q z), hPD ▸ mem_image_of_mem P (hrect z hz), rfl⟩
  · intro z hz h0
    have h1 : P (q z) ∈ edge f '' Icc x0 x1 := hP0 ▸ mem_image_of_mem P ⟨h0, (hqm z hz).1⟩
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, hu, by show pt (c * edge f u) = pt (c * P (q z)); rw [e]⟩
  · intro z hz h0
    have h1 : P (q z) ∈ edge f '' Icc x2 x3 := hP1 ▸ mem_image_of_mem P ⟨h0, (hqm z hz).1⟩
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, hu, by show pt (c * edge f u) = pt (c * P (q z)); rw [e]⟩
  · exact (((hPd.mono hsA).const_mul (c : ℂ))).congr he
  · rw [he'.deriv_eq, he'.eq_of_nhds]
    have hI : (rCenter : ℂ) = I / 2 := rfl
    have hIm : rCenter ∈ openRect M := hsA hcen
    have hderiv : deriv (fun z => (c : ℂ) * P z) rCenter = c * deriv P (I / 2) := by
      rw [hI]
      exact deriv_const_mul_field _
    rw [hderiv, norm_mul, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 hcc)]
    have hPmem : P rCenter ∈ D := hPD ▸ mem_image_of_mem P hIm
    have hP0' : 0 < ‖P rCenter‖ := by
      refine norm_pos_iff.2 fun e => ?_
      have := hDh hPmem
      rw [e] at this
      exact lt_irrefl (0 : ℝ) this
    have hPR : ‖P rCenter‖ ≤ R := by
      simpa using hDR hPmem
    have hfar : ∀ y1 y2 : ℝ, |y1| ≤ m → |y2| ≤ m → l ≤ dist (P y1) (P (y2 + I)) := by
      intro y1 y2 hy1 hy2
      have hmM : m ≤ M := (min_le_left _ _).trans hMM
      have h1 : P y1 ∈ edge f '' Icc x0 x1 :=
        hP0 ▸ mem_image_of_mem P ⟨ofReal_im y1, by simpa using hy1.trans hmM⟩
      have h2 : P (y2 + I) ∈ edge f '' Icc x2 x3 :=
        hP1 ▸ mem_image_of_mem P ⟨by simp, by simpa using hy2.trans hmM⟩
      obtain ⟨u, hu, e1⟩ := h1
      obtain ⟨v, hv, e2⟩ := h2
      rw [← e1, ← e2]
      exact hsides u hu v hv
    have hge := norm_deriv_center_ge hm0 ((min_le_left _ _).trans hMM) (min_le_right _ _) hl hPd hPc
      (hPi.mono (show openRect M ⊆ closedRect M from
        fun z hz => ⟨hz.1.le, Ioo_subset_Icc_self hz.2⟩)) hfar
    refine (min_le_right _ _).trans ?_
    rw [hk]
    exact div_le_div₀ (norm_nonneg _) hge hP0' hPR

end IGBlueprint.Lib.N11_4
