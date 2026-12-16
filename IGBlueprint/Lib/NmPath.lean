import IGBlueprint.Lib.NmHit
import IGBlueprint.Lib.GapContraction

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Pathwise facts for the `q = 2`, `ρ = 0` gap equation

* `exit_of_hit`: a solution of `GapEq 2 0 μ` started at `x ∈ (ε, 2π - ε)` that leaves
  `(ε, 2π - ε)` before `T` agrees with the regularized gap `NmHit.Xr` up to its first exit, so the
  regularized gap leaves `(ε, 2π - ε)` before `T` too.
* `ne_of_interior`: two solutions driven by the same path that stay in `(0, 2π)` and start apart
  never meet. On `[0, t]` both stay in some `[δ, 2π - δ]`, where `cot(·/2)` is Lipschitz; then
  `(X - Y)² e^{2Lr}` is nondecreasing. -/

namespace IGBlueprint.Lib.NmPath

open IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapEst IGBlueprint.Lib.NmHit InteractingSLE.Bessel

/-- The gap equation with `q = 2`, `ρ = 0`, written out. -/
theorem gapEq_eq {μ : ℝ} {b X : Angle} (h : GapEq 2 0 μ b X) (t : ℝ≥0) :
    X t = X 0 + Real.sqrt 2 * b t - 2 * μ * t +
      ∫ u in (0 : ℝ)..t, Real.cot (X u.toNNReal / 2) := by
  have e := (h.2.2 t).2.2
  rw [e, cotInt]
  ring

/-- `cot(X/2)` along a path in `(0, 2π)` is continuous in real time. -/
theorem continuous_cot_comp {X : Angle} (hc : Continuous X) (hi : ∀ t, X t ∈ Ioo 0 (2 * π)) :
    Continuous fun u : ℝ => Real.cot (X u.toNNReal / 2) := by
  have e : (fun u : ℝ => Real.cot (X u.toNNReal / 2)) =
      fun u => Real.cos (X u.toNNReal / 2) / Real.sin (X u.toNNReal / 2) :=
    funext fun u => Real.cot_eq_cos_div_sin _
  rw [e]
  have hY : Continuous fun u : ℝ => X u.toNNReal / 2 :=
    (hc.comp continuous_real_toNNReal).div_const 2
  refine (Real.continuous_cos.comp hY).div (Real.continuous_sin.comp hY) fun u => ?_
  have h := hi u.toNNReal
  exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])).ne'

section Exit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}

/-- **A solution leaving `(ε, 2π - ε)` forces the regularized gap to leave it.** -/
theorem exit_of_hit (hBc : ∀ ω, Continuous (B · ω)) {μ ε x : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {ω : Ω} {X : Angle} (hX : GapEq 2 0 μ (fun t => B t ω) X) (hx : X 0 = x)
    (hxε : x ∈ Ioo ε (2 * π - ε)) {T : ℝ≥0} (hT : ∃ t ≤ T, X t ∉ Ioo ε (2 * π - ε)) :
    ∃ t ≤ T, Xr μ ε x B t ω ∉ Ioo ε (2 * π - ε) := by
  have hXc : Continuous X := hX.1
  set S : Set ℝ≥0 := Iic T ∩ (X ⁻¹' Ioo ε (2 * π - ε))ᶜ with hS
  have hSc : IsClosed S := isClosed_Iic.inter (isOpen_Ioo.preimage hXc).isClosed_compl
  obtain ⟨t0, ht0T, ht0⟩ := hT
  have hSne : S.Nonempty := ⟨t0, ht0T, ht0⟩
  set t1 := sInf S with ht1def
  have ht1 : t1 ∈ S := hSc.csInf_mem hSne (OrderBot.bddBelow S)
  have hlt : ∀ s < t1, X s ∈ Ioo ε (2 * π - ε) := fun s hs => by
    by_contra hns
    exact absurd (csInf_le (OrderBot.bddBelow S) ⟨le_trans hs.le ht1.1, hns⟩) (not_le.2 hs)
  have ht10 : t1 ≠ 0 := by
    intro h
    have h2 : X t1 ∉ Ioo ε (2 * π - ε) := ht1.2
    rw [h, hx] at h2
    exact h2 hxε
  have hIcc : ∀ s ≤ t1, X s ∈ Icc ε (2 * π - ε) := by
    have hcl : IsClosed (X ⁻¹' Icc ε (2 * π - ε)) := isClosed_Icc.preimage hXc
    have hsub : Ico 0 t1 ⊆ X ⁻¹' Icc ε (2 * π - ε) := fun s hs =>
      Ioo_subset_Icc_self (hlt s hs.2)
    have hcl2 := closure_minimal hsub hcl
    rw [closure_Ico (Ne.symm ht10)] at hcl2
    exact fun s hs => hcl2 ⟨zero_le, hs⟩
  -- the solution in real time solves the regularized equation on `[0, t1]`
  set Y : ℝ → ℝ := fun r => X r.toNNReal with hYdef
  set w : ℝ → ℝ := fun s => Real.sqrt 2 * realPath B ω s with hw
  have hYc : Continuous Y := hXc.comp continuous_real_toNNReal
  have hwc : Continuous w := continuous_const.mul (continuous_realPath hBc ω)
  have hgc : Continuous fun s => gDrift 1 (2 * μ) ε (Y s) :=
    (continuous_gDrift zero_le_one hε hεπ).comp hYc
  have hY : ∀ r ∈ Icc (0 : ℝ) t1, Y r = x + w r + ∫ s in (0 : ℝ)..r, gDrift 1 (2 * μ) ε (Y s) := by
    intro r hr
    have hcongr : ∀ s ∈ uIcc (0 : ℝ) r,
        Real.cot (X s.toNNReal / 2) = gDrift 1 (2 * μ) ε (Y s) + 2 * μ := by
      intro s hs
      rw [uIcc_of_le hr.1] at hs
      have hst : s.toNNReal ≤ t1 := Real.toNNReal_le_iff_le_coe.2 (le_trans hs.2 hr.2)
      simp only [hYdef]
      rw [gDrift_of_mem (hIcc _ hst)]
      ring
    have hi : ∫ s in (0 : ℝ)..r, Real.cot (X s.toNNReal / 2) =
        (∫ s in (0 : ℝ)..r, gDrift 1 (2 * μ) ε (Y s)) + r * (2 * μ) := by
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (hgc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have e := gapEq_eq hX r.toNNReal
    rw [Real.coe_toNNReal r hr.1, hi, hx] at e
    simp only [hYdef, hw, realPath]
    rw [e]
    ring
  have hP := eq_pathSol (admissible_gDrift (m := 2 * μ) zero_le_one hε hεπ) hwc
    (NNReal.coe_nonneg t1) hYc.continuousOn hY
  refine ⟨t1, ht1.1, ?_⟩
  have h1 := hP t1 ⟨NNReal.coe_nonneg t1, le_rfl⟩
  simp only [hYdef, Real.toNNReal_coe] at h1
  have h2 : Xr μ ε x B t1 ω = pathSol (gDrift 1 (2 * μ) ε) x w t1 := rfl
  rw [h2, ← h1]
  exact ht1.2

end Exit

/-- A path in `(0, 2π)` stays in some `[δ, 2π - δ]` on `[0, t]`. -/
theorem exists_margin {X : Angle} (hc : Continuous X) (hi : ∀ t, X t ∈ Ioo 0 (2 * π))
    (t : ℝ≥0) : ∃ δ, 0 < δ ∧ δ < π ∧ ∀ s ≤ t, X s ∈ Icc δ (2 * π - δ) := by
  have hφ : Continuous fun s => min (X s) (2 * π - X s) :=
    hc.min (continuous_const.sub hc)
  obtain ⟨s0, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn
    (nonempty_Icc.2 zero_le) hφ.continuousOn
  have h0 := hi s0
  have hpos : 0 < min (X s0) (2 * π - X s0) := lt_min h0.1 (by linarith [h0.2])
  refine ⟨min (min (X s0) (2 * π - X s0)) (π / 2), lt_min hpos (by positivity),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun s hs => ?_⟩
  have h := hmin ⟨zero_le, hs⟩
  simp only [mem_setOf_eq] at h
  have h1 := min_le_left (min (X s0) (2 * π - X s0)) (π / 2)
  have h2 := min_le_left (X s) (2 * π - X s)
  have h3 := min_le_right (X s) (2 * π - X s)
  exact ⟨by linarith, by linarith⟩

/-- **Two interior solutions driven by the same path never meet.** -/
theorem ne_of_interior {μ : ℝ} {b X Y : Angle} (hX : GapEq 2 0 μ b X) (hY : GapEq 2 0 μ b Y)
    (hXi : ∀ t, X t ∈ Ioo 0 (2 * π)) (hYi : ∀ t, Y t ∈ Ioo 0 (2 * π)) (h0 : X 0 ≠ Y 0)
    (t : ℝ≥0) : X t ≠ Y t := by
  intro heq
  obtain ⟨δ1, hδ1, hδ1π, hX1⟩ := exists_margin hX.1 hXi t
  obtain ⟨δ2, hδ2, hδ2π, hY1⟩ := exists_margin hY.1 hYi t
  set δ := min δ1 δ2 with hδ
  have hδ0 : 0 < δ := lt_min hδ1 hδ2
  have hδπ : δ < π := lt_of_le_of_lt (min_le_left _ _) hδ1π
  have hXδ : ∀ s ≤ t, X s ∈ Icc δ (2 * π - δ) := fun s hs =>
    ⟨le_trans (min_le_left _ _) (hX1 s hs).1,
      le_trans (hX1 s hs).2 (by linarith [min_le_left δ1 δ2])⟩
  have hYδ : ∀ s ≤ t, Y s ∈ Icc δ (2 * π - δ) := fun s hs =>
    ⟨le_trans (min_le_right _ _) (hY1 s hs).1,
      le_trans (hY1 s hs).2 (by linarith [min_le_right δ1 δ2])⟩
  have hLip := lipschitzOnWith_cot_half hδ0 hδπ
  set L : ℝ := ((Real.toNNReal (1 / (2 * Real.sin (δ / 2) ^ 2)) : ℝ≥0) : ℝ) with hL
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  have hcX := continuous_cot_comp hX.1 hXi
  have hcY := continuous_cot_comp hY.1 hYi
  set h : ℝ → ℝ := fun u => Real.cot (X u.toNNReal / 2) - Real.cot (Y u.toNNReal / 2) with hh
  have hhc : Continuous h := hcX.sub hcY
  set F : ℝ → ℝ := fun r => (X 0 - Y 0) + ∫ u in (0 : ℝ)..r, h u with hF
  have hFd : ∀ r, HasDerivAt F (h r) r := fun r =>
    ((hhc.integral_hasStrictDerivAt 0 r).hasDerivAt).const_add _
  have hFZ : ∀ r : ℝ, 0 ≤ r → F r = X r.toNNReal - Y r.toNNReal := by
    intro r hr
    have e1 := gapEq_eq hX r.toNNReal
    have e2 := gapEq_eq hY r.toNNReal
    rw [Real.coe_toNNReal r hr] at e1 e2
    simp only [hF, hh]
    rw [intervalIntegral.integral_sub (hcX.intervalIntegrable _ _) (hcY.intervalIntegrable _ _),
      e1, e2]
    ring
  set g : ℝ → ℝ := fun r => F r ^ 2 * Real.exp (2 * L * r) with hg
  have hgd : ∀ r, HasDerivAt g (2 * F r * h r * Real.exp (2 * L * r) +
      F r ^ 2 * (Real.exp (2 * L * r) * (2 * L))) r := by
    intro r
    have h1 := (hFd r).pow 2
    have h2 := ((hasDerivAt_id r).const_mul (2 * L)).exp
    have := h1.mul h2
    refine this.congr_deriv ?_
    norm_num [id] <;> ring
  have hmono : MonotoneOn g (Icc 0 (t : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (hgd r).continuousAt.continuousWithinAt)
      (fun r _ => (hgd r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hgd r).deriv]
    have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2.le
    have hd := hLip.dist_le_mul (X r.toNNReal) (hXδ _ hrt) (Y r.toNNReal) (hYδ _ hrt)
    rw [Real.dist_eq, Real.dist_eq] at hd
    have hFr := hFZ r hr.1.le
    have hb : |h r| ≤ L * |F r| := by rw [hFr]; exact hd
    have hab : -(L * F r ^ 2) ≤ F r * h r := by
      have h1 : |F r * h r| ≤ L * F r ^ 2 := by
        rw [abs_mul]
        calc |F r| * |h r| ≤ |F r| * (L * |F r|) :=
              mul_le_mul_of_nonneg_left hb (abs_nonneg _)
          _ = L * F r ^ 2 := by rw [← sq_abs (F r)]; ring
      linarith [neg_abs_le (F r * h r)]
    have he := Real.exp_pos (2 * L * r)
    nlinarith
  have hle := hmono ⟨le_rfl, NNReal.coe_nonneg t⟩ ⟨NNReal.coe_nonneg t, le_rfl⟩
    (NNReal.coe_nonneg t)
  have hg0 : g 0 = (X 0 - Y 0) ^ 2 := by
    simp only [hg, hF, intervalIntegral.integral_same, add_zero, mul_zero, Real.exp_zero, mul_one]
  have hgt : g t = 0 := by
    simp only [hg]
    rw [hFZ t (NNReal.coe_nonneg t), Real.toNNReal_coe, heq, sub_self]
    ring
  rw [hg0, hgt] at hle
  have : (X 0 - Y 0) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  have h3 : X 0 - Y 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 this
  exact h0 (sub_eq_zero.1 h3)

end IGBlueprint.Lib.NmPath
