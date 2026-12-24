import IGBlueprint.Lib.N80_5FinJnDsk1

/-! # Node 80.5: `DiskLimit` (2 of 4)

Taken over from the other group, `80.5/P21_diskLimit.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

section Limit

open Complex IGBlueprint.Lib.N79_2

/-- A harmonic periodic bounded function on a strip is read from its two boundary values. -/
theorem strip_repr {L : ℝ} (hL : 0 < L) {gl gr : ℝ → ℝ} (hgl : Measurable gl) (hgr : Measurable gr)
    (hpl : Function.Periodic gl (2 * π)) (hpr : Function.Periodic gr (2 * π)) {a0 a1 Cl Cr : ℝ}
    (hbl : ∀ s, |gl s - a0| ≤ Cl) (hbr : ∀ s, |gr s - a1| ≤ Cr) {f : ℂ → ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f {z : ℂ | z.re ∈ Ioo 0 L})
    (hper : ∀ z : ℂ, z.re ∈ Ioo 0 L → f (z + (2 * π : ℝ) * I) = f z)
    {C : ℝ} (hC : ∀ z : ℂ, z.re ∈ Ioo 0 L → |f z| ≤ C) {E : Set ℝ} (hE : E.Countable)
    (hcl : ∀ y ∉ E, ContinuousAt gl y) (hcr : ∀ y ∉ E, ContinuousAt gr y)
    (hl : ∀ y ∉ E, Tendsto (fun x : ℝ => f (x + y * I)) (𝓝[>] 0) (𝓝 (gl y)))
    (hr : ∀ y ∉ E, Tendsto (fun x : ℝ => f (x + y * I)) (𝓝[<] L) (𝓝 (gr y)))
    {z : ℂ} (hz : z.re ∈ Ioo 0 L) :
    f z = a0 * (1 - z.re / L) + a1 * (z.re / L) + V L (fun s => gl s - a0) z +
      V L (fun s => gr (-s) - a1) (L - z) := by
  set gl' : ℝ → ℝ := fun s => gl s - a0 with hgl'
  set g' : ℝ → ℝ := fun s => gr (-s) - a1 with hg'
  have m1 : Measurable gl' := hgl.sub_const _
  have m2 : Measurable g' := (hgr.comp measurable_neg).sub_const _
  have b2 : ∀ s, |g' s| ≤ Cr := fun s => hbr _
  have p1 : Function.Periodic gl' (2 * π) := fun s => by simp only [hgl', hpl s]
  have p2 : Function.Periodic g' (2 * π) := fun s => by
    simp only [hg']
    rw [neg_add, ← sub_eq_add_neg, hpr.sub_eq]
  have hmem {w : ℂ} (hw : w.re ∈ Ioo 0 L) : ((L : ℂ) - w).re ∈ Ioo 0 L := by
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hU : IsOpen {z : ℂ | z.re ∈ Ioo 0 L} := isOpen_Ioo.preimage Complex.continuous_re
  have hrefl : InnerProductSpace.HarmonicOnNhd (fun w => V L g' ((L : ℂ) - w))
      {z : ℂ | z.re ∈ Ioo 0 L} := by
    intro w0 hw0
    have ha : AnalyticAt ℂ (fun w => F L g' ((L : ℂ) - w)) w0 := by
      refine DifferentiableOn.analyticAt (s := {z : ℂ | z.re ∈ Ioo 0 L})
        (fun v hv => ?_) (hU.mem_nhds hw0)
      exact ((differentiableAt_F hL (hmem hv) m2 b2).comp v
        (differentiableAt_id.const_sub _)).differentiableWithinAt
    have ha' := ha.harmonicAt_re.const_smul (c := (2 * L)⁻¹)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha'
    filter_upwards [hU.mem_nhds hw0] with v hv
    change (2 * L)⁻¹ * (F L g' ((L : ℂ) - v)).re = V L g' ((L : ℂ) - v)
    rw [re_F hL (hmem hv) m2 b2, inv_mul_cancel_left₀ (mul_pos two_pos hL).ne']
  have haff : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => a0 * (1 - w.re / L) + a1 * (w.re / L))
      {z : ℂ | z.re ∈ Ioo 0 L} := by
    intro w _
    have ha : AnalyticAt ℂ (fun w : ℂ => (a0:ℂ) + ((a1 - a0) / L : ℝ) * w) w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1
      ha.harmonicAt_re
    simp only [add_re, ofReal_re, re_ofReal_mul]
    ring
  set u : ℂ → ℝ := fun w => a0 * (1 - w.re / L) + a1 * (w.re / L) + V L gl' w +
    V L g' ((L : ℂ) - w) with hu
  have huh : InnerProductSpace.HarmonicOnNhd u {z : ℂ | z.re ∈ Ioo 0 L} := fun w hw =>
    ((haff w hw).add (harmonicOnNhd_V hL m1 hbl w hw)).add (hrefl w hw)
  have hup : ∀ w : ℂ, u (w + (2 * π : ℝ) * I) = u w := by
    intro w
    have e1 : (w + (2 * π : ℝ) * I).re = w.re := by simp
    have e2 : (L : ℂ) - (w + (2 * π : ℝ) * I) + (2 * π : ℝ) * I = (L : ℂ) - w := by ring
    have h3 := V_periodic (m := L) p2 ((L : ℂ) - (w + (2 * π : ℝ) * I))
    rw [e2] at h3
    simp only [hu, e1]
    rw [V_periodic p1, ← h3]
  have hub : ∀ w : ℂ, w.re ∈ Ioo 0 L → |u w| ≤ |a0| + |a1| + Cl + Cr := by
    intro w hw
    have hCl : 0 ≤ Cl := (abs_nonneg _).trans (hbl 0)
    have hCr : 0 ≤ Cr := (abs_nonneg _).trans (hbr 0)
    have hq0 : 0 ≤ w.re / L := div_nonneg hw.1.le hL.le
    have hq1 : w.re / L ≤ 1 := (div_le_one hL).2 hw.2.le
    have h1 := abs_V_le hL hw hbl
    have h2 := abs_V_le hL (hmem hw) b2
    have h3 : |a0 * (1 - w.re / L)| ≤ |a0| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hq1)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    have h4 : |a1 * (w.re / L)| ≤ |a1| := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact mul_le_of_le_one_right (abs_nonneg _) hq1
    have h5 : Cl * (1 - w.re / L) ≤ Cl := mul_le_of_le_one_right hCl (by linarith)
    have h6 : Cr * (1 - ((L:ℂ) - w).re / L) ≤ Cr := by
      refine mul_le_of_le_one_right hCr ?_
      have : 0 ≤ ((L:ℂ) - w).re / L := div_nonneg (hmem hw).1.le hL.le
      linarith
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4)) (h1.trans h5))) (h2.trans h6))
  have hxL : ∀ b : ℝ, Tendsto (fun x : ℝ => b * (x / L)) (𝓝[>] 0) (𝓝 0) := by
    intro b
    have h : Continuous fun x : ℝ => b * (x / L) := by fun_prop
    have h0 := h.tendsto 0
    simp only [zero_div, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hxR : ∀ b : ℝ, Tendsto (fun x : ℝ => b * (1 - x / L)) (𝓝[<] L) (𝓝 0) := by
    intro b
    have h : Continuous fun x : ℝ => b * (1 - x / L) := by fun_prop
    have h0 := h.tendsto L
    rw [div_self hL.ne', sub_self, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hre : ∀ x y : ℝ, ((x:ℂ) + y * I).re = x := fun x y => by simp
  have hul : ∀ y ∉ E, Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[>] 0) (𝓝 (gl y)) := by
    intro y hy
    have h1 : Tendsto (fun x : ℝ => a0 * (1 - x / L) + a1 * (x / L)) (𝓝[>] 0) (𝓝 a0) := by
      have h : Continuous fun x : ℝ => a0 * (1 - x / L) + a1 * (x / L) := by fun_prop
      have h0 := h.tendsto 0
      simp only [zero_div, sub_zero, mul_one, mul_zero, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 := tendsto_V hL m1 hbl (y := y) ((hcl y hy).sub continuousAt_const)
    have h3 : Tendsto (fun x : ℝ => V L g' ((L : ℂ) - (x + y * I))) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hxL Cr)
      filter_upwards [Ioo_mem_nhdsGT hL] with x hx
      have h := abs_V_le hL (w := (L : ℂ) - (x + y * I)) (hmem (by rwa [hre])) b2
      rw [Real.norm_eq_abs]
      refine h.trans (le_of_eq ?_)
      rw [Complex.sub_re, Complex.ofReal_re, hre]
      field_simp
      ring
    have h4 := (h1.add h2).add h3
    rw [show a0 + (gl y - a0) + 0 = gl y by ring] at h4
    refine h4.congr fun x => ?_
    simp only [hu, hre]
  have hur : ∀ y ∉ E, Tendsto (fun x : ℝ => u (x + y * I)) (𝓝[<] L) (𝓝 (gr y)) := by
    intro y hy
    have h1 : Tendsto (fun x : ℝ => a0 * (1 - x / L) + a1 * (x / L)) (𝓝[<] L) (𝓝 a1) := by
      have h : Continuous fun x : ℝ => a0 * (1 - x / L) + a1 * (x / L) := by fun_prop
      have h0 := h.tendsto L
      simp only [div_self hL.ne', sub_self, mul_zero, zero_add, mul_one] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => V L gl' (x + y * I)) (𝓝[<] L) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hxR Cl)
      filter_upwards [Ioo_mem_nhdsLT hL] with x hx
      have h := abs_V_le hL (w := (x:ℂ) + y * I) (by rwa [hre]) hbl
      rw [hre] at h
      rwa [Real.norm_eq_abs]
    have hsub : Tendsto (fun x : ℝ => L - x) (𝓝[<] L) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun x : ℝ => L - x) (𝓝 L) (𝓝 0) :=
          (continuous_const.sub continuous_id : Continuous fun x : ℝ => L - x).tendsto' L 0
            (sub_self L)
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 (mem_Iio.1 hx)
    have hcont : ContinuousAt g' (-y) := by
      have h4 : ContinuousAt gr (- -y) := by rw [neg_neg]; exact hcr y hy
      exact (h4.comp continuousAt_neg).sub continuousAt_const
    have h3 := (tendsto_V hL m2 b2 hcont).comp hsub
    have e1 : g' (-y) = gr y - a1 := by simp only [hg', neg_neg]
    rw [e1] at h3
    have h4 := (h1.add h2).add h3
    rw [show a1 + 0 + (gr y - a1) = gr y by ring] at h4
    refine h4.congr fun x => ?_
    have e2 : (L : ℂ) - (x + y * I) = ((L - x : ℝ) : ℂ) + (-y : ℝ) * I := by
      push_cast; ring
    simp only [hu, hre, Function.comp_apply, e2]
  have h := eq_zero_of_zero_limits hL (d := f - u) (C := C + (|a0| + |a1| + Cl + Cr)) (E := E)
    (fun w hw => (hf w hw).sub (huh w hw))
    (fun w hw => by simp only [Pi.sub_apply, hper w hw, hup w])
    (fun w hw => (abs_sub _ _).trans (add_le_add (hC w hw) (hub w hw))) hE
    (fun y hy => by
      have h := (hl y hy).sub (hul y hy)
      rwa [sub_self] at h)
    (fun y hy => by
      have h := (hr y hy).sub (hur y hy)
      rwa [sub_self] at h)
  exact sub_eq_zero.1 (h z hz)

/-- The right data in one turn: the jumps read at the height `e t`, plus the winding. -/
noncomputable def turnData (r : ℝ) (jumps : List (ℝ × ℝ)) (e : ℝ → ℝ) (y : ℝ) : ℝ :=
  rightData r (readSteps (jumpSteps jumps) e (2 * π)).value y + r / (2 * π) * y

/-- The data of the disk. -/
noncomputable def diskData (r : ℝ) (jumps : List (ℝ × ℝ)) (y : ℝ) : ℝ :=
  (jumpSteps jumps).value (turnPart y) + r / (2 * π) * turnPart y

theorem turnData_eq (r : ℝ) (jumps : List (ℝ × ℝ)) (e : ℝ → ℝ) (y : ℝ) :
    turnData r jumps e y =
      (readSteps (jumpSteps jumps) e (2 * π)).value (turnPart y) + r / (2 * π) * turnPart y := by
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  unfold turnData rightData turnPart
  field_simp
  ring

theorem turnData_periodic (r : ℝ) (jumps : List (ℝ × ℝ)) (e : ℝ → ℝ) :
    Function.Periodic (turnData r jumps e) (2 * π) := fun y => by
  rw [turnData_eq, turnData_eq, turnPart_periodic]

theorem diskData_periodic (r : ℝ) (jumps : List (ℝ × ℝ)) :
    Function.Periodic (diskData r jumps) (2 * π) := fun y => by
  unfold diskData; rw [turnPart_periodic]

theorem measurable_diskData (r : ℝ) (jumps : List (ℝ × ℝ)) : Measurable (diskData r jumps) :=
  ((measurable_jumpSteps jumps).comp measurable_turnPart).add (measurable_turnPart.const_mul _)

theorem abs_diskData_le (r : ℝ) (jumps : List (ℝ × ℝ)) (y : ℝ) :
    |diskData r jumps y| ≤ (jumps.map fun m => |m.2|).sum + |r| := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h := turnPart_mem y
  refine (abs_add_le _ _).trans (add_le_add (abs_jumpSteps_le _ _) ?_)
  rw [abs_mul, abs_div, abs_of_pos h2π, abs_of_nonneg h.1, div_mul_eq_mul_div, div_le_iff₀ h2π]
  exact mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _)

theorem abs_turnData_le (r : ℝ) (jumps : List (ℝ × ℝ)) (e : ℝ → ℝ) (y : ℝ) :
    |turnData r jumps e y| ≤ (jumps.map fun m => |m.2|).sum + |r| := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  have h := turnPart_mem y
  have hS : 0 ≤ (jumps.map fun m => |m.2|).sum :=
    (abs_nonneg _).trans (abs_jumpSteps_le jumps 0)
  rw [turnData_eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · change |if turnPart y ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e (turnPart y)) else 0| ≤ _
    split_ifs
    · exact abs_jumpSteps_le _ _
    · rwa [abs_zero]
  · rw [abs_mul, abs_div, abs_of_pos h2π, abs_of_nonneg h.1, div_mul_eq_mul_div, div_le_iff₀ h2π]
    exact mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _)

theorem measurable_turnData (r : ℝ) (jumps : List (ℝ × ℝ)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Ioo 0 (2 * π))) : Measurable (turnData r jumps e) := by
  have h1 : Measurable fun t : ℝ => if t ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e t) else 0 := by
    classical
    set e' : ℝ → ℝ := (Ioo 0 (2 * π)).piecewise e 0 with he'
    have hm : Measurable e' := he.measurable_piecewise continuousOn_const measurableSet_Ioo
    have : (fun t : ℝ => if t ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e t) else 0) =
        fun t => if t ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e' t) else 0 := by
      funext t
      by_cases ht : t ∈ Ioo 0 (2 * π)
      · rw [if_pos ht, if_pos ht, he', Set.piecewise_eq_of_mem _ _ _ ht]
      · rw [if_neg ht, if_neg ht]
    rw [this]
    exact Measurable.ite measurableSet_Ioo ((measurable_jumpSteps jumps).comp hm) measurable_const
  have h2 : Measurable fun y => (readSteps (jumpSteps jumps) e (2 * π)).value (turnPart y) +
      r / (2 * π) * turnPart y :=
    (h1.comp measurable_turnPart).add (measurable_turnPart.const_mul _)
  have e2 : turnData r jumps e = fun y =>
      (readSteps (jumpSteps jumps) e (2 * π)).value (turnPart y) + r / (2 * π) * turnPart y :=
    funext (turnData_eq r jumps e)
  rw [e2]; exact h2

/-- Where the reading `e` of one turn does not meet a jump, the data are continuous. -/
theorem continuousAt_turnData (r : ℝ) (jumps : List (ℝ × ℝ)) {e : ℝ → ℝ}
    (he : ContinuousOn e (Ioo 0 (2 * π))) {y : ℝ} (hy : turnPart y ≠ 0)
    (hj : ∀ m ∈ jumps, m.1 ≠ e (turnPart y)) : ContinuousAt (turnData r jumps e) y := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  set k := ⌊y / (2 * π)⌋ with hk
  have ht : turnPart y ∈ Ioo 0 (2 * π) :=
    ⟨lt_of_le_of_ne (turnPart_mem y).1 hy.symm, (turnPart_mem y).2⟩
  have hty : turnPart y = y - 2 * π * k := rfl
  have hcont : ContinuousAt (fun z : ℝ => z - 2 * π * k) y := by fun_prop
  have hfloor : ∀ᶠ z in 𝓝 y, z - 2 * π * k ∈ Ioo 0 (2 * π) ∧ turnPart z = z - 2 * π * k := by
    have h1 : ∀ᶠ z in 𝓝 y, z - 2 * π * k ∈ Ioo 0 (2 * π) :=
      hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [← hty]; exact ht))
    filter_upwards [h1] with z hz
    refine ⟨hz, ?_⟩
    have : ⌊z / (2 * π)⌋ = k := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ h2π]; have := hz.1; linarith
      · rw [div_lt_iff₀ h2π]; have := hz.2; linarith
    unfold turnPart
    rw [this]
  have hec : ContinuousAt (fun z : ℝ => e (z - 2 * π * k)) y := by
    have h1 : ContinuousAt e (turnPart y) := he.continuousAt (isOpen_Ioo.mem_nhds ht)
    exact ContinuousAt.comp (g := e) (f := fun z : ℝ => z - 2 * π * k) (hty ▸ h1) hcont
  have hstep : ∀ᶠ z in 𝓝 y, (jumpSteps jumps).value (e (z - 2 * π * k)) =
      (jumpSteps jumps).value (e (turnPart y)) := by
    have h1 := eventually_jumpSum jumps (x := e (turnPart y)) hj
    have h2 : e (y - 2 * π * k) = e (turnPart y) := by rw [hty]
    change ∀ᶠ z in 𝓝 y, (jumpSteps jumps).value (e (z - 2 * π * k)) =
      (jumpSteps jumps).value (e (turnPart y))
    have h3 : ∀ᶠ x in 𝓝 (e (y - 2 * π * k)), (jumpSteps jumps).value x =
        (jumpSteps jumps).value (e (turnPart y)) := h2.symm ▸ h1
    exact hec.eventually h3
  have hmain : turnData r jumps e =ᶠ[𝓝 y] fun z =>
      (jumpSteps jumps).value (e (turnPart y)) + r / (2 * π) * (z - 2 * π * k) := by
    filter_upwards [hfloor, hstep] with z hz hs
    rw [turnData_eq, hz.2]
    change (if z - 2 * π * k ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e (z - 2 * π * k))
      else 0) + _ = _
    rw [if_pos hz.1, hs]
  rw [continuousAt_congr hmain]
  fun_prop

theorem continuousAt_diskData (r : ℝ) (jumps : List (ℝ × ℝ)) {y : ℝ} (hy : turnPart y ≠ 0)
    (hj : ∀ m ∈ jumps, m.1 ≠ turnPart y) : ContinuousAt (diskData r jumps) y := by
  have h := continuousAt_turnData r jumps (e := id) continuousOn_id hy hj
  refine h.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ z in 𝓝 y, turnPart z ≠ 0 := by
    have h2π : (0:ℝ) < 2 * π := by positivity
    set k := ⌊y / (2 * π)⌋ with hk
    have hty : turnPart y = y - 2 * π * k := rfl
    have ht : y - 2 * π * k ∈ Ioo 0 (2 * π) :=
      hty ▸ ⟨lt_of_le_of_ne (turnPart_mem y).1 hy.symm, (turnPart_mem y).2⟩
    have hcont : ContinuousAt (fun z : ℝ => z - 2 * π * k) y := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)] with z hz
    have : ⌊z / (2 * π)⌋ = k := by
      rw [Int.floor_eq_iff]
      have hz1 : 0 < z - 2 * π * k := hz.1
      have hz2 : z - 2 * π * k < 2 * π := hz.2
      constructor
      · rw [le_div_iff₀ h2π]; linarith
      · rw [div_lt_iff₀ h2π]; linarith
    unfold turnPart
    rw [this]
    exact hz.1.ne'
  filter_upwards [hne] with z hz
  rw [turnData_eq]
  have hmem : turnPart z ∈ Ioo 0 (2 * π) :=
    ⟨lt_of_le_of_ne (turnPart_mem z).1 hz.symm, (turnPart_mem z).2⟩
  change diskData r jumps z = (if turnPart z ∈ Ioo 0 (2 * π) then
    (jumpSteps jumps).value (id (turnPart z)) else 0) + _
  rw [if_pos hmem]
  rfl

/-- The mean of the data over one turn. -/
noncomputable def turnMean (g : ℝ → ℝ) : ℝ := (∫ y in (0:ℝ)..2 * π, g y) / (2 * π)

private theorem abs_turnMean_le {g : ℝ → ℝ} {B : ℝ} (hg : ∀ y, |g y| ≤ B) : |turnMean g| ≤ B := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  unfold turnMean
  rw [abs_div, abs_of_pos h2π, div_le_iff₀ h2π, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun y _ => by
    rw [Real.norm_eq_abs]; exact hg y).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos h2π]

/-- The kernel of the strip is below a half plane kernel. -/
private theorem P_le_half {m x : ℝ} (hm : 0 < m) (hx : x ∈ Ioo 0 m) (t : ℝ) :
    P m x t ≤ π * x / (4 * (t ^ 2 + x ^ 2)) := by
  set u := π / m * t with hu
  set v := π / m * x with hv
  have hv' := angle_mem hm hx
  rw [← hv] at hv'
  have h1 : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
    have h2 := Real.cosh_two_mul (u / 2)
    have h3 := Real.cosh_sq (u / 2)
    have h4 : (u / 2) ^ 2 ≤ Real.sinh (u / 2) ^ 2 := by
      rw [sq_le_sq, Real.abs_sinh]
      exact Real.self_le_sinh_iff.2 (abs_nonneg _)
    rw [show 2 * (u / 2) = u by ring] at h2
    nlinarith
  have h5 : 2 * v ^ 2 / π ^ 2 ≤ 1 - Real.cos v := by
    have h6 := Real.mul_le_sin (x := v / 2) (by linarith [hv'.1]) (by linarith [hv'.2])
    have h7 : 2 / π * (v / 2) = v / π := by field_simp
    rw [h7] at h6
    have h8 := pow_le_pow_left₀ (div_nonneg hv'.1.le Real.pi_pos.le) h6 2
    have h9 : Real.cos v = 1 - 2 * Real.sin (v / 2) ^ 2 := by
      have := Real.cos_two_mul (v / 2)
      rw [show 2 * (v / 2) = v by ring] at this
      rw [this, Real.cos_sq']; ring
    rw [h9, div_pow] at *
    rw [show 2 * v ^ 2 / π ^ 2 = 2 * (v ^ 2 / π ^ 2) by ring]
    linarith
  have hπ3 : (4:ℝ) ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
  have h10 : 2 * (t ^ 2 + x ^ 2) / m ^ 2 ≤ Real.cosh u - Real.cos v := by
    have e1 : u ^ 2 / 2 = π ^ 2 * t ^ 2 / (2 * m ^ 2) := by rw [hu]; ring
    have e2 : 2 * v ^ 2 / π ^ 2 = 2 * x ^ 2 / m ^ 2 := by
      rw [hv]; field_simp
    have h11 : 2 * t ^ 2 / m ^ 2 ≤ π ^ 2 * t ^ 2 / (2 * m ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ t ^ 2 * m ^ 2 := by positivity
      nlinarith
    rw [e1] at h1
    rw [e2] at h5
    rw [show 2 * (t ^ 2 + x ^ 2) / m ^ 2 = 2 * t ^ 2 / m ^ 2 + 2 * x ^ 2 / m ^ 2 by ring]
    linarith
  have hx0 : 0 < t ^ 2 + x ^ 2 := by
    have := pow_pos hx.1 2
    positivity
  have h12 : 0 < 2 * (t ^ 2 + x ^ 2) / m ^ 2 := by positivity
  have h13 : Real.sin v ≤ v := Real.sin_le hv'.1.le
  have h14 : 0 ≤ Real.sin v := (Real.sin_pos_of_pos_of_lt_pi hv'.1 hv'.2).le
  unfold P
  rw [← hu, ← hv]
  calc Real.sin v / (2 * m * (Real.cosh u - Real.cos v))
      ≤ v / (2 * m * (2 * (t ^ 2 + x ^ 2) / m ^ 2)) := by
        refine div_le_div₀ hv'.1.le h13 (by positivity) ?_
        exact mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = π * x / (4 * (t ^ 2 + x ^ 2)) := by
        rw [hv]; field_simp; ring

/-- **The limit.** Cylinder solutions on strips of length `L n → ∞`, with right data read through
`e n → id` and with slopes tending to `c`, tend at points `exp (w n - L n) → ζ` to the disk solution at
`ζ` plus `c log (1/‖ζ‖)`; and they are bounded by a constant plus slope times the depth. -/
theorem cylinder_limit (r a b₁ b₂ : ℝ) (jumps : List (ℝ × ℝ)) :
    ∃ B : ℝ, ∀ (L driver force : ℕ → ℝ) (e : ℕ → ℝ → ℝ) (u : ℕ → ℂ → ℝ) (c : ℝ) (h : ℂ → ℝ),
      (∀ n, 0 < L n) → Tendsto L atTop atTop →
      (∀ n, ContinuousOn (e n) (Ioo 0 (2 * π))) → (∀ n, InjOn (e n) (Ioo 0 (2 * π))) →
      (∀ y ∈ Ioo 0 (2 * π), Tendsto (fun n => e n y) atTop (𝓝 y)) →
      (∀ n, IsCylinder (L n) r (driver n) (force n) a b₁ b₂
        (readSteps (jumpSteps jumps) (e n) (2 * π)) (u n)) →
      InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 1) →
      (∃ C, ∀ z ∈ Metric.ball (0:ℂ) 1, |h z| ≤ C) →
      (∀ y, turnPart y ≠ 0 → (∀ m ∈ jumps, m.1 ≠ turnPart y) →
        Tendsto h (𝓝[Metric.ball 0 1] cexp (y * I)) (𝓝 (diskData r jumps y))) →
      Tendsto (fun n => (turnMean (fun y => leftData r (driver n) (force n) a b₁ b₂ y +
          r / (2 * π) * y) - turnMean (turnData r jumps (e n))) / L n) atTop (𝓝 c) →
      (∀ n, ∀ w : ℂ, w.re ∈ Ioo 0 (L n) → |u n w| ≤ B +
        |(turnMean (fun y => leftData r (driver n) (force n) a b₁ b₂ y + r / (2 * π) * y) -
          turnMean (turnData r jumps (e n))) / L n| * (L n - w.re)) ∧
      ∀ (ζ : ℂ), ζ ∈ Metric.ball (0:ℂ) 1 → ζ ≠ 0 → ∀ w : ℕ → ℂ,
        (∀ᶠ n in atTop, (w n).re ∈ Ioo 0 (L n)) →
        Tendsto (fun n => cexp (w n - L n)) atTop (𝓝 ζ) →
        Tendsto (fun n => u n (w n)) atTop (𝓝 (h ζ + c * Real.log ‖ζ‖⁻¹)) := by
  have h2π : (0:ℝ) < 2 * π := by positivity
  set BR : ℝ := (jumps.map fun m => |m.2|).sum + |r| with hBR
  set BL : ℝ := |b₁| + |b₂| + |r| with hBL
  have hBR0 : 0 ≤ BR := (abs_nonneg _).trans (abs_diskData_le r jumps 0)
  have hBL0 : 0 ≤ BL := by positivity
  refine ⟨BR + 2 * BL + 2 * BR, ?_⟩
  intro L driver force e u c h hL hLt hec hei het hu hh ⟨C, hC⟩ hlim hslope
  set gl : ℕ → ℝ → ℝ := fun n y => leftData r (driver n) (force n) a b₁ b₂ y + r / (2 * π) * y
    with hgl
  set gr : ℕ → ℝ → ℝ := fun n => turnData r jumps (e n) with hgr
  set G : ℝ → ℝ := diskData r jumps with hG
  set A0 : ℕ → ℝ := fun n => turnMean (gl n) with hA0
  set A1 : ℕ → ℝ := fun n => turnMean (gr n) with hA1
  set a1 : ℝ := turnMean G with ha1
  -- the left data oscillate boundedly
  have hglm : ∀ n, Measurable (gl n) := fun n =>
    (measurable_leftData _ _ _ _ _ _).add (measurable_id.const_mul _)
  have hglp : ∀ n, Function.Periodic (gl n) (2 * π) := by
    intro n y
    have h1 := floor_add_turn y (driver n)
    simp only [hgl, leftData]
    rw [h1]
    have e1 : y + 2 * π - 2 * π * ((⌊(y - driver n) / (2 * π)⌋ + 1 : ℤ) : ℝ) =
        y - 2 * π * (⌊(y - driver n) / (2 * π)⌋ : ℤ) := by push_cast; ring
    rw [e1]
    push_cast
    field_simp
    ring
  have hglb : ∀ n y, |gl n y - (a + r / (2 * π) * driver n)| ≤ BL := by
    intro n y
    set k := ⌊(y - driver n) / (2 * π)⌋ with hk
    set t := y - driver n - 2 * π * k with ht
    have ht' : t ∈ Ico 0 (2 * π) := turnPart_mem (y - driver n)
    have e1 : gl n y - (a + r / (2 * π) * driver n) =
        (if y - 2 * π * (k:ℝ) < force n then b₁ else b₂) + r / (2 * π) * t := by
      simp only [hgl, leftData, ← hk, ht]
      field_simp
      ring
    rw [e1]
    have h2 : |r / (2 * π) * t| ≤ |r| := by
      rw [abs_mul, abs_div, abs_of_pos h2π, abs_of_nonneg ht'.1, div_mul_eq_mul_div, div_le_iff₀ h2π]
      exact mul_le_mul_of_nonneg_left ht'.2.le (abs_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    split_ifs
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hgli : ∀ n, IntervalIntegrable (gl n) volume 0 (2 * π) := by
    intro n
    refine (intervalIntegrable_const (c := BL + |a + r / (2 * π) * driver n|)).mono_fun'
      (hglm n).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have h1 := hglb n y
    have h2 := abs_sub_abs_le_abs_sub (gl n y) (a + r / (2 * π) * driver n)
    change ‖gl n y‖ ≤ BL + |a + r / (2 * π) * driver n|
    rw [Real.norm_eq_abs]; linarith
  have hglA : ∀ n y, |gl n y - A0 n| ≤ 2 * BL := by
    intro n y
    set s := a + r / (2 * π) * driver n with hs
    have h1 : A0 n - s = turnMean (fun y => gl n y - s) := by
      simp only [hA0, turnMean]
      rw [intervalIntegral.integral_sub (hgli n) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp
    have h2 : |A0 n - s| ≤ BL := h1 ▸ abs_turnMean_le (hglb n)
    have h3 := abs_sub_le (gl n y) s (A0 n)
    rw [abs_sub_comm s] at h3
    have h4 := hglb n y
    linarith
  have hA1b : ∀ n, |A1 n| ≤ BR := fun n => abs_turnMean_le (abs_turnData_le r jumps (e n))
  have ha1b : |a1| ≤ BR := abs_turnMean_le (abs_diskData_le r jumps)
  have hgrm : ∀ n, Measurable (gr n) := fun n => measurable_turnData r jumps (hec n)
  have hgrA : ∀ n y, |gr n y - A1 n| ≤ 2 * BR := by
    intro n y
    have h1 := abs_sub (gr n y) (A1 n)
    have h2 : |gr n y| ≤ BR := abs_turnData_le r jumps (e n) y
    have h3 := hA1b n
    linarith
  have hGA : ∀ y, |G y - a1| ≤ 2 * BR := by
    intro y
    have h1 := abs_sub (G y) a1
    have h2 : |G y| ≤ BR := abs_diskData_le r jumps y
    linarith
  -- the exceptional heights
  set J : Set ℝ := ↑((jumps.map Prod.fst).toFinset) with hJ
  have hJc : J.Countable := Finset.countable_toSet _
  have hJm : ∀ (x : ℝ), x ∉ J → ∀ m ∈ jumps, m.1 ≠ x := by
    intro x hx m hm hmx
    exact hx (by
      rw [hJ, Finset.mem_coe, List.mem_toFinset]
      exact hmx ▸ List.mem_map_of_mem (f := Prod.fst) hm)
  -- the representation of the solutions
  have hrep : ∀ n, ∀ w : ℂ, w.re ∈ Ioo 0 (L n) → u n w =
      A0 n * (1 - w.re / L n) + A1 n * (w.re / L n) + V (L n) (fun s => gl n s - A0 n) w +
        V (L n) (fun s => gr n (-s) - A1 n) (L n - w) := by
    intro n w hw
    obtain ⟨huh, hup, ⟨Cu, huC⟩, hul, hur⟩ := hu n
    set bank := readSteps (jumpSteps jumps) (e n) (2 * π) with hbank
    set E : Set ℝ := (range fun j : ℤ => driver n + 2 * π * j) ∪
      (range fun j : ℤ => force n + 2 * π * j) ∪ turnPart ⁻¹' {0} ∪
      turnPart ⁻¹' {t | t ∈ Ioo 0 (2 * π) ∧ e n t ∈ J} ∪ turnPart ⁻¹' (bank.changes : Set ℝ)
      with hE
    have hEc : E.Countable := by
      refine ((((countable_range _).union (countable_range _)).union
        (countable_turnPart (countable_singleton _))).union (countable_turnPart ?_)).union
        (countable_turnPart bank.changes.countable_toSet)
      refine MapsTo.countable_of_injOn (f := e n) (t := J) (fun t ht => ht.2) ?_ hJc
      exact (hei n).mono fun t ht => ht.1
    have hE1 : ∀ y ∉ E, ∀ j : ℤ, y ≠ driver n + 2 * π * j ∧ y ≠ force n + 2 * π * j :=
      fun y hy j => ⟨fun h' => hy (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, h'.symm⟩)))),
        fun h' => hy (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, h'.symm⟩))))⟩
    have hE2 : ∀ y ∉ E, turnPart y ≠ 0 := fun y hy h' => hy (Or.inl (Or.inl (Or.inr h')))
    have hE3 : ∀ y ∉ E, ∀ m ∈ jumps, m.1 ≠ e n (turnPart y) := by
      intro y hy
      refine hJm _ fun h' => hy (Or.inl (Or.inr ⟨?_, h'⟩))
      exact ⟨lt_of_le_of_ne (turnPart_mem y).1 (hE2 y hy).symm, (turnPart_mem y).2⟩
    have hE4 : ∀ y ∉ E, turnPart y ∉ bank.changes := fun y hy h' => hy (Or.inr h')
    have hcl : ∀ y ∉ E, ContinuousAt (gl n) y := by
      intro y hy
      have h1 := continuousAt_leftData (r := r) (driver := driver n) (force := force n) (a := a)
        (b₁ := b₁) (b₂ := b₂) (y := y) (hE1 y hy)
      exact h1
    exact strip_repr (hL n) (hglm n) (hgrm n) (hglp n) (turnData_periodic r jumps (e n))
      (hglA n) (hgrA n) huh (fun z hz => hup z hz) huC hEc hcl
      (fun y hy => continuousAt_turnData r jumps (hec n) (hE2 y hy) (hE3 y hy))
      (fun y hy => hul y (hE1 y hy)) (fun y hy => hur y (hE4 y hy)) hw
  have haff : ∀ n, ∀ x : ℝ, A0 n * (1 - x / L n) + A1 n * (x / L n) =
      A1 n + (A0 n - A1 n) / L n * (L n - x) := by
    intro n x
    have := (hL n).ne'
    field_simp
    ring
  have hVr : ∀ n (w : ℂ), w.re ∈ Ioo 0 (L n) →
      ((L n : ℂ) - w).re ∈ Ioo 0 (L n) := by
    intro n w hw
    rw [Complex.sub_re, Complex.ofReal_re]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  refine ⟨fun n w hw => ?_, fun ζ hζ hζ0 w hw hwζ => ?_⟩
  · have h1 := abs_V_le (hL n) hw (hglA n)
    have h2 := abs_V_le (hL n) (hVr n w hw) (g := fun s => gr n (-s) - A1 n)
      (C := 2 * BR) (fun s => hgrA n _)
    have hq0 : 0 ≤ w.re / L n := div_nonneg hw.1.le (hL n).le
    have h3 : 2 * BL * (1 - w.re / L n) ≤ 2 * BL :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have h4 : 2 * BR * (1 - ((L n : ℂ) - w).re / L n) ≤ 2 * BR := by
      refine mul_le_of_le_one_right (by positivity) ?_
      have : 0 ≤ ((L n:ℂ) - w).re / L n := div_nonneg (hVr n w hw).1.le (hL n).le
      linarith
    have h5 : |(A0 n - A1 n) / L n * (L n - w.re)| = |(A0 n - A1 n) / L n| * (L n - w.re) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hw.2] : (0:ℝ) ≤ L n - w.re)]
    rw [hrep n w hw, haff]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hA1b n) h5.le)) (h1.trans h3))) (h2.trans h4)).trans
      (le_of_eq ?_))
    simp only [hA0, hA1]
    ring
  · set X : ℝ := Real.log ‖ζ‖⁻¹ with hX
    have hζ1 : ‖ζ‖ < 1 := by rwa [mem_ball_zero_iff] at hζ
    have hζp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hX0 : 0 < X := by
      rw [hX, Real.log_inv]; exact neg_pos.2 (Real.log_neg hζp hζ1)
    set Xn : ℕ → ℝ := fun n => L n - (w n).re with hXn
    have hXt : Tendsto Xn atTop (𝓝 X) := by
      have h1 := (hwζ.norm.log hζp.ne').neg
      rw [hX, Real.log_inv]
      refine h1.congr fun n => ?_
      rw [norm_exp, Real.log_exp, sub_re, ofReal_re, hXn]
      ring
    have hXL : Tendsto (fun n => Xn n / L n) atTop (𝓝 0) := hXt.div_atTop hLt
    -- mean of the right data
    have hA1t : Tendsto A1 atTop (𝓝 a1) := by
      have h1 : Tendsto (fun n => ∫ y in (0:ℝ)..2 * π, gr n y) atTop
          (𝓝 (∫ y in (0:ℝ)..2 * π, G y)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => BR)
          (Eventually.of_forall fun n => (hgrm n).aestronglyMeasurable)
          (Eventually.of_forall fun n => Eventually.of_forall fun y _ => by
            rw [Real.norm_eq_abs]; exact abs_turnData_le r jumps (e n) y)
          intervalIntegrable_const ?_
        have hE : (turnPart ⁻¹' ({0} ∪ J)).Countable :=
          countable_turnPart ((countable_singleton _).union hJc)
        filter_upwards [hE.ae_notMem volume] with y hy _
        have hy0 : turnPart y ≠ 0 := fun h' => hy (Or.inl h')
        have hyJ : turnPart y ∉ J := fun h' => hy (Or.inr h')
        have hty : turnPart y ∈ Ioo 0 (2 * π) :=
          ⟨lt_of_le_of_ne (turnPart_mem y).1 hy0.symm, (turnPart_mem y).2⟩
        have h2 := eventually_jumpSum jumps (x := turnPart y) (hJm _ hyJ)
        have h3 : ∀ᶠ n in atTop, gr n y = G y := by
          filter_upwards [(het _ hty).eventually h2] with n hn
          simp only [hgr, hG, turnData_eq, diskData]
          change (if turnPart y ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e n (turnPart y))
            else 0) + _ = _
          rw [if_pos hty]
          exact congrArg (· + r / (2 * π) * turnPart y) hn
        exact tendsto_const_nhds.congr' (h3.mono fun n hn => hn.symm)
      exact h1.div_const _
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp))
    have hh0 : h 0 = a1 := by
      have h1 := disk_center hh hC (G := G) (by
        have hE : (turnPart ⁻¹' ({0} ∪ J)).Countable :=
          countable_turnPart ((countable_singleton _).union hJc)
        filter_upwards [hE.ae_notMem volume] with y hy _
        exact hlim y (fun h' => hy (Or.inl h')) (hJm _ fun h' => hy (Or.inr h')))
      rw [h1, ha1]; unfold turnMean; ring
    have ha1C : |a1| ≤ C := hh0 ▸ hC 0 (by simp)
    -- the disk solution on the strip
    set hl : ℕ → ℝ → ℝ := fun n y => h (cexp (-(L n : ℂ) + y * I)) with hhl
    have hmemb : ∀ n (z : ℂ), z.re < L n → cexp (z - L n) ∈ Metric.ball (0:ℂ) 1 := by
      intro n z hz
      rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff, sub_re, ofReal_re]; linarith
    have hmemb' : ∀ n (y : ℝ), cexp (-(L n : ℂ) + y * I) ∈ Metric.ball (0:ℂ) 1 := by
      intro n y
      have := hmemb n (y * I) (by simpa using hL n)
      rwa [show (y:ℂ) * I - L n = -(L n : ℂ) + y * I by ring] at this
    have hhc : ContinuousOn h (Metric.ball 0 1) := fun z hz => (hh z hz).1.continuousAt.continuousWithinAt
    have hlc : ∀ n, Continuous (hl n) := fun n =>
      hhc.comp_continuous (by fun_prop) (hmemb' n)
    have hexpP : ∀ z : ℂ, cexp (z + (2 * π : ℝ) * I) = cexp z := by
      intro z
      rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring]
      exact Complex.exp_periodic z
    have hHrep : ∀ n, ∀ z : ℂ, z.re ∈ Ioo 0 (L n) → h (cexp (z - L n)) =
        a1 * (1 - z.re / L n) + a1 * (z.re / L n) + V (L n) (fun s => hl n s - a1) z +
          V (L n) (fun s => G (-s) - a1) (L n - z) := by
      intro n z hz
      set E : Set ℝ := turnPart ⁻¹' ({0} ∪ J) with hE
      have hEc : E.Countable := countable_turnPart ((countable_singleton _).union hJc)
      have hE2 : ∀ y ∉ E, turnPart y ≠ 0 := fun y hy h' => hy (Or.inl h')
      have hE3 : ∀ y ∉ E, ∀ m ∈ jumps, m.1 ≠ turnPart y := fun y hy => hJm _ fun h' => hy (Or.inr h')
      have hopen : IsOpen {z : ℂ | z.re ∈ Ioo 0 (L n)} := isOpen_Ioo.preimage continuous_re
      have hHh : InnerProductSpace.HarmonicOnNhd (fun z => h (cexp (z - L n)))
          {z : ℂ | z.re ∈ Ioo 0 (L n)} := by
        intro z hz
        have h1 := hh _ (hmemb n z hz.2)
        obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball _ (hmemb n z hz.2)
        obtain ⟨Fh, hFa, hFe⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
          (f := h) (z := cexp (z - L n)) (R := R) (hh.mono hsub)
        have hexa : AnalyticAt ℂ (fun z : ℂ => cexp (z - L n)) z :=
          (analyticAt_id.sub analyticAt_const).cexp
        have hcomp : AnalyticAt ℂ (fun z => Fh (cexp (z - L n))) z :=
          AnalyticAt.comp (g := Fh) (f := fun z : ℂ => cexp (z - L n))
            (hFa _ (Metric.mem_ball_self hR)) hexa
        refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hcomp.harmonicAt_re
        filter_upwards [hexa.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hR)] with v hv
        exact hFe hv
      refine strip_repr (f := fun z => h (cexp (z - L n))) (hL n) (hlc n).measurable
        (measurable_diskData r jumps) ?_ (diskData_periodic r jumps) (a0 := a1) (a1 := a1)
        (Cl := 2 * C) (Cr := 2 * BR) ?_ hGA hHh ?_ (C := C) ?_ hEc
        (fun y _ => (hlc n).continuousAt)
        (fun y hy => continuousAt_diskData r jumps (hE2 y hy) (hE3 y hy)) ?_ ?_ hz
      · intro y
        simp only [hhl]
        rw [show -(L n : ℂ) + ((y + 2 * π : ℝ) : ℂ) * I = -(L n : ℂ) + y * I + (2 * π : ℝ) * I by
          push_cast; ring, hexpP]
      · intro y
        have h1 := abs_sub (hl n y) a1
        have h2 : |hl n y| ≤ C := hC _ (hmemb' n y)
        linarith
      · intro z _
        rw [show z + ((2 * π : ℝ) : ℂ) * I - L n = z - L n + (2 * π : ℝ) * I by ring, hexpP]
      · intro z hz
        exact hC _ (hmemb n z hz.2)
      · intro y _
        have h1 : Tendsto (fun x : ℝ => cexp ((x:ℂ) + y * I - L n)) (𝓝 0)
            (𝓝 (cexp (-(L n : ℂ) + y * I))) := by
          have hc : Continuous fun x : ℝ => cexp ((x:ℂ) + y * I - L n) := by fun_prop
          have := hc.tendsto 0
          rwa [show ((0:ℝ):ℂ) + y * I - L n = -(L n : ℂ) + y * I by push_cast; ring] at this
        have h2 := (hhc.continuousAt (Metric.isOpen_ball.mem_nhds (hmemb' n y))).tendsto
        exact (h2.comp h1).mono_left nhdsWithin_le_nhds
      · intro y hy
        refine (hlim y (hE2 y hy) (hE3 y hy)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have hc : Continuous fun x : ℝ => cexp ((x:ℂ) + y * I - L n) := by fun_prop
          have := hc.tendsto (L n)
          rw [show ((L n:ℝ):ℂ) + y * I - L n = y * I by ring] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact hmemb n _ (by simpa using mem_Iio.1 hx)
    -- the three remaining terms
    have hV1 : Tendsto (fun n => V (L n) (fun s => gl n s - A0 n) (w n)) atTop (𝓝 0) := by
      have h1 := hXL.const_mul (2 * BL)
      rw [mul_zero] at h1
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [hw] with n hn
      rw [Real.norm_eq_abs]
      refine (abs_V_le (hL n) hn (hglA n)).trans (le_of_eq ?_)
      have := (hL n).ne'
      simp only [hXn]
      field_simp
    set z' : ℕ → ℂ := fun n => (L n : ℂ) - w n + (⌊(w n).im / (2 * π)⌋ : ℤ) * ((2 * π : ℝ) * I)
      with hz'
    have hz're : ∀ n, (z' n).re = Xn n := by
      intro n; simp [hz', hXn]
    have hz'im : ∀ n, (z' n).im = -turnPart ((w n).im) := by
      intro n; simp [hz', turnPart]; ring
    have hVper : ∀ (n) (g : ℝ → ℝ), Function.Periodic g (2 * π) →
        V (L n) g ((L n : ℂ) - w n) = V (L n) g (z' n) := by
      intro n g hg
      have hp : Function.Periodic (V (L n) g) ((2 * π : ℝ) * I) := fun v => V_periodic hg v
      exact ((hp.int_mul _) _).symm
    have hexpz : ∀ n, cexp ((L n : ℂ) - z' n - L n) = cexp (w n - L n) := by
      intro n
      rw [show (L n : ℂ) - z' n - L n = w n - L n + ((-1 - 0 : ℤ) + 1 : ℤ) * 0 +
          ((-⌊(w n).im / (2 * π)⌋ : ℤ) : ℂ) * (2 * π * I) + (L n - L n) by
        simp only [hz']; push_cast; ring]
      rw [sub_self, add_zero, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp
    have hz'm : ∀ᶠ n in atTop, (z' n).re ∈ Ioo 0 (L n) := by
      filter_upwards [hw] with n hn
      rw [hz're]
      exact ⟨by simp only [hXn]; linarith [hn.2], by simp only [hXn]; linarith [hn.1]⟩
    have hVG : Tendsto (fun n => V (L n) (fun s => G (-s) - a1) (z' n)) atTop (𝓝 (h ζ - a1)) := by
      have h1 : Tendsto (fun n => h (cexp (w n - L n))) atTop (𝓝 (h ζ)) :=
        (hhc.continuousAt (Metric.isOpen_ball.mem_nhds hζ)).tendsto.comp hwζ
      have h2 : Tendsto (fun n => V (L n) (fun s => hl n s - a1) (L n - z' n)) atTop (𝓝 0) := by
        have h3 := hXL.const_mul (2 * C)
        rw [mul_zero] at h3
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [hz'm] with n hn
        rw [Real.norm_eq_abs]
        refine (abs_V_le (hL n) (hVr n _ hn) (C := 2 * C) fun y => ?_).trans (le_of_eq ?_)
        · have h4 := abs_sub (hl n y) a1
          have h5 : |hl n y| ≤ C := hC _ (hmemb' n y)
          linarith
        · have := (hL n).ne'
          rw [sub_re, ofReal_re, hz're]
          field_simp
          ring
      have h4 := (h1.sub h2).sub_const a1
      rw [sub_zero] at h4
      refine h4.congr' ?_
      filter_upwards [hz'm] with n hn
      have h5 := hHrep n _ (hVr n _ hn)
      rw [show (L n : ℂ) - ((L n : ℂ) - z' n) = z' n by ring, hexpz] at h5
      have h6 : a1 * (1 - ((L n : ℂ) - z' n).re / L n) + a1 * (((L n : ℂ) - z' n).re / L n) = a1 := by
        ring
      rw [h6] at h5
      rw [h5]; ring
    have hdiff : Tendsto (fun n => V (L n) (fun s => gr n (-s) - A1 n) (z' n) -
        V (L n) (fun s => G (-s) - a1) (z' n)) atTop (𝓝 0) := by
      set δ : ℕ → ℝ → ℝ := fun n s => (gr n (-s) - A1 n) - (G (-s) - a1) with hδ
      set K : ℝ := 2 + 4 * (1 + 8 * π ^ 2) / X ^ 2 with hK
      set bnd : ℝ → ℝ := fun s => π * (2 * X) * K / 4 * (1 + s ^ 2)⁻¹ * (4 * BR) with hbnd
      have hbi : Integrable bnd := (integrable_inv_one_add_sq.const_mul _).mul_const _
      have hXev : ∀ᶠ n in atTop, Xn n ∈ Ioo (X / 2) (2 * X) :=
        hXt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
      have hdct : Tendsto (fun n => ∫ s, P (L n) (z' n).re ((z' n).im - s) * δ n s) atTop
          (𝓝 (∫ _s : ℝ, (0:ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence bnd ?_ ?_ hbi ?_
        · filter_upwards [hz'm] with n hn
          refine ((continuous_P (hL n) hn).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (Measurable.aestronglyMeasurable ?_)
          exact (((hgrm n).comp measurable_neg).sub_const _).sub
            (((measurable_diskData r jumps).comp measurable_neg).sub_const _)
        · filter_upwards [hz'm, hXev] with n hn hXn'
          refine Eventually.of_forall fun s => ?_
          have hδb : |δ n s| ≤ 4 * BR := by
            refine (abs_sub _ _).trans ?_
            have := hgrA n (-s)
            have := hGA (-s)
            linarith
          have hPnn := P_nonneg (hL n) hn ((z' n).im - s)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hPnn]
          refine mul_le_mul ?_ hδb (abs_nonneg _) (by positivity)
          refine (P_le_half (hL n) hn _).trans ?_
          rw [hz're, hz'im]
          set Y := turnPart ((w n).im) with hY
          have hY' := turnPart_mem ((w n).im)
          rw [← hY] at hY'
          have h1 : 1 + s ^ 2 ≤ K * ((-Y - s) ^ 2 + (Xn n) ^ 2) := by
            have h2 : (X / 2) ^ 2 ≤ (Xn n) ^ 2 := pow_le_pow_left₀ (by linarith) hXn'.1.le 2
            have h3 : Y ^ 2 ≤ (2 * π) ^ 2 := pow_le_pow_left₀ hY'.1 hY'.2.le 2
            have h4 : 1 + s ^ 2 ≤ (1 + 8 * π ^ 2) + 2 * (-Y - s) ^ 2 := by
              nlinarith [sq_nonneg (s + 2 * Y)]
            have h5 : (1 + 8 * π ^ 2) ≤ 4 * (1 + 8 * π ^ 2) / X ^ 2 * (Xn n) ^ 2 := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hX0 2)]
              have : X ^ 2 ≤ 4 * (Xn n) ^ 2 := by nlinarith
              have h6 : 0 ≤ 1 + 8 * π ^ 2 := by positivity
              nlinarith
            have h7 : 0 ≤ 4 * (1 + 8 * π ^ 2) / X ^ 2 * (-Y - s) ^ 2 := by positivity
            have h8 : 0 ≤ 2 * (Xn n) ^ 2 := by positivity
            rw [hK]
            nlinarith
          have hden : 0 < (-Y - s) ^ 2 + (Xn n) ^ 2 := by
            have := pow_pos (show 0 < Xn n by linarith [hXn'.1]) 2
            positivity
          have hXnp : 0 ≤ Xn n := by linarith [hXn'.1]
          have h9 : π * Xn n / (4 * ((-Y - s) ^ 2 + (Xn n) ^ 2)) =
              π * Xn n / 4 * ((-Y - s) ^ 2 + (Xn n) ^ 2)⁻¹ := by
            field_simp
          have h10 : ((-Y - s) ^ 2 + (Xn n) ^ 2)⁻¹ ≤ K * (1 + s ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hden]
            linarith
          rw [h9]
          refine (mul_le_mul (show π * Xn n / 4 ≤ π * (2 * X) / 4 by
            have := mul_le_mul_of_nonneg_left hXn'.2.le Real.pi_pos.le
            linarith) h10 (by positivity) (by positivity)).trans (le_of_eq (by ring))
        · have hE : ((fun s : ℝ => -s) ⁻¹' (turnPart ⁻¹' ({0} ∪ J))).Countable :=
            (countable_turnPart ((countable_singleton _).union hJc)).preimage neg_injective
          filter_upwards [hE.ae_notMem volume] with s hs
          have hy0 : turnPart (-s) ≠ 0 := fun h' => hs (Or.inl h')
          have hyJ : turnPart (-s) ∉ J := fun h' => hs (Or.inr h')
          have hty : turnPart (-s) ∈ Ioo 0 (2 * π) :=
            ⟨lt_of_le_of_ne (turnPart_mem _).1 hy0.symm, (turnPart_mem _).2⟩
          have h2 := eventually_jumpSum jumps (x := turnPart (-s)) (hJm _ hyJ)
          have h3 : ∀ᶠ n in atTop, gr n (-s) = G (-s) := by
            filter_upwards [(het _ hty).eventually h2] with n hn
            simp only [hgr, hG, turnData_eq, diskData]
            change (if turnPart (-s) ∈ Ioo 0 (2 * π) then (jumpSteps jumps).value (e n (turnPart (-s)))
              else 0) + _ = _
            rw [if_pos hty]
            exact congrArg (· + r / (2 * π) * turnPart (-s)) hn
          have h4 : Tendsto (fun n => δ n s) atTop (𝓝 0) := by
            have h5 : Tendsto (fun n => a1 - A1 n) atTop (𝓝 0) := by
              have := (tendsto_const_nhds (x := a1)).sub hA1t
              rwa [sub_self] at this
            refine h5.congr' (h3.mono fun n hn => ?_)
            simp only [hδ, hn]; ring
          have h6 : ∀ᶠ n in atTop, ‖P (L n) (z' n).re ((z' n).im - s) * δ n s‖ ≤
              P (L n) (z' n).re ((z' n).im - s) * |δ n s| ∧
              P (L n) (z' n).re ((z' n).im - s) ≤ π * (2 * X) / (4 * (X / 2) ^ 2) := by
            filter_upwards [hz'm, hXev] with n hn hXn'
            have hPnn := P_nonneg (hL n) hn ((z' n).im - s)
            refine ⟨by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hPnn], ?_⟩
            refine (P_le_half (hL n) hn _).trans ?_
            rw [hz're]
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hXn'.2.le Real.pi_pos.le)
              (by have := pow_pos (half_pos hX0) 2; positivity) ?_
            have h7 : (X / 2) ^ 2 ≤ (Xn n) ^ 2 := pow_le_pow_left₀ (by linarith) hXn'.1.le 2
            have h9 := sq_nonneg ((z' n).im - s)
            linarith only [h7, h9]
          have h8 : Tendsto (fun n => π * (2 * X) / (4 * (X / 2) ^ 2) * |δ n s|) atTop (𝓝 0) := by
            have := h4.abs.const_mul (π * (2 * X) / (4 * (X / 2) ^ 2))
            rwa [abs_zero, mul_zero] at this
          refine squeeze_zero_norm' ?_ h8
          filter_upwards [h6] with n hn
          exact hn.1.trans (mul_le_mul_of_nonneg_right hn.2 (abs_nonneg _))
      rw [integral_zero] at hdct
      refine hdct.congr' ?_
      filter_upwards [hz'm] with n hn
      unfold V
      rw [← integral_sub (integrable_V (hL n) hn _ (g := fun s => gr n (-s) - A1 n)
          (((hgrm n).comp measurable_neg).sub_const _) (C := 2 * BR) fun s => hgrA n _)
        (integrable_V (hL n) hn _ (g := fun s => G (-s) - a1)
          (((measurable_diskData r jumps).comp measurable_neg).sub_const _) (C := 2 * BR)
          fun s => hGA _)]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [hδ]; ring
    have hmain := ((hA1t.add (hslope.mul hXt)).add hV1).add (hdiff.add hVG)
    have e1 : a1 + c * X + 0 + (0 + (h ζ - a1)) = h ζ + c * X := by ring
    rw [e1] at hmain
    refine hmain.congr' ?_
    filter_upwards [hw] with n hn
    have h1 := hrep n _ hn
    rw [haff] at h1
    have hper2 : Function.Periodic (fun s => gr n (-s) - A1 n) (2 * π) := by
      intro s
      have h2 := (turnData_periodic r jumps (e n)).sub_eq (-s)
      simp only [hgr]
      rw [neg_add, ← sub_eq_add_neg, h2]
    rw [hVper n _ hper2] at h1
    rw [h1]
    simp only [hA0, hA1, hXn]
    ring

end Limit

section Cut

open Complex IGBlueprint.Lib.N79_2

/-- The disk chart of a region that avoids `pole` is a conformal map of the unit disk. -/
theorem chart_conf {c : SphereMap} {W : Region} (hc : Extended c disc W) (hpole : pole ∉ W) :
    SupercriticalConformalCovariance.IsConformalBijection (localCoord c) D (pt ⁻¹' W) ∧
      ∀ ζ ∈ D, pt (localCoord c ζ) = c (pt ζ) := by
  have hmem : ∀ ζ ∈ D, pt ζ ∈ disc := fun ζ hζ => mem_image_of_mem _ hζ
  have hW : ∀ ζ ∈ D, c (pt ζ) ∈ W := fun ζ hζ => hc.1.2.2.1.mapsTo (hmem ζ hζ)
  have hne : ∀ ζ ∈ D, c (pt ζ) ≠ pole := fun ζ hζ h => hpole (h ▸ hW ζ hζ)
  have hval : ∀ ζ ∈ D, pt (localCoord c ζ) = c (pt ζ) := fun ζ hζ => pt_value (hne ζ hζ)
  refine ⟨⟨fun ζ hζ => (hc.1.2.2.2.2 ζ (hmem ζ hζ) (hne ζ hζ)).differentiableWithinAt,
    ⟨fun ζ hζ => ?_, fun a ha b hb hab => ?_, fun z hz => ?_⟩⟩, hval⟩
  · rw [mem_preimage, hval ζ hζ]; exact hW ζ hζ
  · have h := congrArg pt hab
    rw [hval a ha, hval b hb] at h
    exact OnePoint.coe_injective (hc.1.2.2.1.injOn (hmem a ha) (hmem b hb) h)
  · obtain ⟨x, ⟨ζ, hζ, rfl⟩, hx⟩ := hc.1.2.2.1.surjOn hz
    exact ⟨ζ, hζ, by change value (c (pt ζ)) = z; rw [hx]; rfl⟩

/-- The ring of the cut read in the disk of the outer lines. -/
noncomputable def ringMap (I : AnnularCut) (u : ℂ) : ℂ :=
  value (InverseOn I.outer.diskChart disc (pt (value (I.map (pt u)))))

/-- The part of the unit disk seen between the stub and the outer lines. -/
def cutImage (I : AnnularCut) : Set ℂ :=
  {ζ | ζ ∈ D ∧ I.outer.diskChart (pt ζ) ∈ I.region}

theorem stripDisk_eq (I : AnnularCut) (w : ℂ) :
    stripDisk I.modulus I.map I.outer.diskChart w = ringMap I (cexp (w - I.modulus)) := rfl

/-- The part of `marked` that is used. -/
structure CutOk (I : AnnularCut) : Prop where
  pos : 0 < I.modulus
  map : Extended I.map (pt '' ringSet I.modulus) I.region
  chart : Extended I.outer.diskChart disc I.outer.region
  sub : I.region ⊆ I.outer.region
  zero : I.outer.diskChart (pt 0) ∉ I.region
  pole_out : IGBlueprint.pole ∉ I.outer.region
  fillComp : IsCompact I.fill
  fillSub : I.fill ⊆ I.outer.region
  zeroFill : pt 0 ∈ I.fill

theorem cutOk (I : AnnularCut) (hI : I.marked) : CutOk I := by
  obtain ⟨hg, hfill, hcomp, hm, hmap, _, _, ⟨e, he, hstub, _⟩, _⟩ := hI
  have h0 : pt 0 ∈ I.fill := by
    unfold AnnularCut.fill
    rw [hstub]
    exact pt_zero_mem_fill he _
  have hpole : IGBlueprint.pole ∉ I.outer.region := pole_not_mem_region hg.1 _
  refine ⟨hm, hmap, hg.2.2.2.1, diff_subset, ?_, hpole, hcomp, hfill, h0⟩
  rw [hg.2.2.1]
  exact fun h => h.2 h0

theorem cut_fits (I : AnnularCut) (hI : I.marked) : I.fits := hI.2.2.2.2.2.2.2.2

theorem exp_sub_mem {m : ℝ} {w : ℂ} (hw : w ∈ strip m) : cexp (w - m) ∈ ringSet m :=
  exp_mem_ringSet hw

variable {I : AnnularCut}

theorem ringMap_spec (hI : CutOk I) {u : ℂ} (hu : u ∈ ringSet I.modulus) :
    ringMap I u ∈ D ∧ I.outer.diskChart (pt (ringMap I u)) = I.map (pt u) := by
  have h1 : I.map (pt u) ∈ I.region := hI.map.1.2.2.1.mapsTo (mem_image_of_mem _ hu)
  have h2 : I.map (pt u) ∈ I.outer.region := hI.sub h1
  have h3 : pt (value (I.map (pt u))) = I.map (pt u) := pt_value fun h => hI.pole_out (h ▸ h2)
  have h4 : ∃ x, x ∈ disc ∧ I.outer.diskChart x = I.map (pt u) := hI.chart.1.2.2.1.surjOn h2
  have h5 := Classical.epsilon_spec h4
  have h6 : InverseOn I.outer.diskChart disc (I.map (pt u)) =
      Classical.epsilon fun x => x ∈ disc ∧ I.outer.diskChart x = I.map (pt u) := rfl
  rw [← h6] at h5
  obtain ⟨⟨ζ, hζ, hx⟩, hcx⟩ := h5
  have h7 : ringMap I u = ζ := by
    unfold ringMap
    rw [h3, ← hx]
    rfl
  rw [h7]
  exact ⟨hζ, by rw [hx]; exact hcx⟩

theorem ringMap_mem (hI : CutOk I) {u : ℂ} (hu : u ∈ ringSet I.modulus) :
    ringMap I u ∈ cutImage I :=
  ⟨(ringMap_spec hI hu).1, by
    rw [(ringMap_spec hI hu).2]
    exact hI.map.1.2.2.1.mapsTo (mem_image_of_mem _ hu)⟩

end Cut

end IGBlueprint.Root80_5
