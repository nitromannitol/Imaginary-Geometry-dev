import IGBlueprint.Lib.RadCoverE

/-!
# A radial path with thin windows has a tip curve of zero area

If every Schramm–Wilson window of a radial path carries a chordal trace of zero area in the
half-plane, then the radial tip curve has zero area. A point `y` of the open disk on the tip curve
is taken at its first hitting time: it is then still in the open domain at any earlier time `s`, so
it is the image under `g_s⁻¹` of a point of the open disk on the tip curve of the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ENNReal
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N28_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.RadSew

/-- `WinTracedE` with a trace of zero area in the half-plane. -/
def WinThinE (W : Angle) (s : ℝ≥0) (T x : ℝ) : Prop :=
  ∀ θ : ℝ → ℝ, θ 0 = x →
    (∀ r ∈ Icc 0 T, HasDerivWithinAt θ (Real.cot ((θ r - shiftW W s r.toNNReal) / 2)) (Icc 0 T) r) →
    (∀ r ∈ Icc 0 T, Real.sin ((θ r - shiftW W s r.toNNReal) / 2) ≠ 0) →
    ∃ A C u : ℝ → ℝ, IsWindow (shiftW W s) T θ A C u ∧ chordDriver A C θ (shiftW W s) u T 0 = 0 ∧
      ∃ η : ℝ → ℂ, InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (shiftW W s) u T) (u T) η ∧
        ContinuousOn η (Icc 0 (u T)) ∧ volume (η '' Icc 0 (u T) ∩ QuantumZipper.H) = 0

theorem WinThinE.traced {W : Angle} {s : ℝ≥0} {T x : ℝ} (h : WinThinE W s T x) :
    WinTracedE W s T x := fun θ h0 hd hs => by
  obtain ⟨A, C, u, hw, hc, η, hη, hηc, -⟩ := h θ h0 hd hs
  exact ⟨A, C, u, hw, hc, η, hη, hηc⟩

theorem norm_mobInv_real {A C : ℝ} {p w : ℂ} (hp : ‖p‖ = 1) (hw : w.im = 0) :
    ‖mobInv A C p w‖ = 1 := by
  set q : ℂ := (w - C) / A with hq
  have hqim : q.im = 0 := by rw [hq, SW.im_q, hw, zero_div]
  have hne : q + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [Complex.add_im, hqim, Complex.I_im, Complex.zero_im] at this
    norm_num at this
  have he : ‖q - Complex.I‖ = ‖q + Complex.I‖ := by
    rw [← Complex.norm_conj (q + Complex.I)]
    congr 1
    rw [map_add, Complex.conj_I, Complex.conj_eq_iff_im.2 hqim, sub_eq_add_neg]
  rw [mobInv, norm_mul, hp, one_mul, ← hq, norm_div, he, div_self (norm_ne_zero_iff.2 hne)]

variable {W : Angle} (hW : Continuous W)
include hW

/-- One window: the tip curve of the shifted path has zero area in the open disk. -/
theorem window_thin (V : Angle)
    (htr : ∀ s T x : ℚ, 0 ≤ s → 0 < T → AvoidsMod x (V (s : ℝ).toNNReal) →
      WinThinE W (s : ℝ).toNNReal T x)
    {s τ : ℚ} (hs : 0 ≤ s) (hτ : 0 < τ) (hτ2 : (τ : ℝ) ≤ π / 16)
    (hcl : ∀ r ∈ Icc (0 : ℝ) τ,
      |W ((s : ℝ).toNNReal + r.toNNReal) - W (s : ℝ).toNNReal| < π / 8) :
    volume (radialTip (shiftW W (s : ℝ).toNNReal) '' {t : ℝ≥0 | (t : ℝ) ≤ τ} ∩ D) = 0 := by
  set s' : ℝ≥0 := (s : ℝ).toNNReal
  set W' := shiftW W s'
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hW'c : ContinuousOn (fun r : ℝ => W' r.toNNReal) (Icc 0 (τ : ℝ)) :=
    (continuous_toNNReal_comp (continuous_shiftW hW s')).continuousOn
  have hpi := Real.pi_pos
  obtain ⟨x, hx1, hx2, hxv⟩ := exists_rat_avoids
    (show W s' - π - π / 8 < W s' - π + π / 8 by linarith) (by linarith) (V s')
  have hx : |(x : ℝ) - (W s' - π)| < π / 8 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hτ0.le hW'c hk (x : ℝ)
  have hθb : ∀ r ∈ Icc (0 : ℝ) τ, |θ r - x| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) τ, 1 / 2 ≤ Real.sin ((W' r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := hcl r hr
    have h2 := hθb r hr
    have e : W' r.toNNReal - θ r - π =
        (W (s' + r.toNNReal) - W s') + ((W s' - π) - x) + (x - θ r) := by
      simp only [W', shiftW]; ring
    rw [e]
    calc |(W (s' + r.toNNReal) - W s') + ((W s' - π) - x) + (x - θ r)|
        ≤ |W (s' + r.toNNReal) - W s'| + |(W s' - π) - x| + |x - θ r| := abs_add_three _ _ _
      _ < π / 8 + π / 8 + π / 8 := by
          rw [abs_sub_comm ((W s' - π)) x, abs_sub_comm (x : ℝ) (θ r)]
          linarith
      _ = 3 * π / 8 := by ring
  have hpole := pole_of_clamp (W := W') hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) τ, Real.sin ((θ r - W' r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W' r.toNNReal) / 2 = -((W' r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  obtain ⟨A, C, u, hwin, hc0, η, hη, hηc, hthin⟩ := htr s τ x hs hτ hxv θ hθ0 hpole hsep
  set M : ℂ → ℂ := mobInv (A 0) (C 0) (cis (θ 0))
  have hA0 := hwin.A0_pos hc0
  have hMd : DifferentiableOn ℝ M (η '' Icc 0 (u τ) ∩ QuantumZipper.H) := fun w hw => by
    have hne : (w - (C 0 : ℂ)) / (A 0 : ℂ) + Complex.I ≠ 0 := SW.q_add_I_ne hA0 hw.2
    have hd : DifferentiableAt ℂ M w := by
      unfold M mobInv
      fun_prop (disch := exact hne)
    exact (hd.restrictScalars ℝ).differentiableWithinAt
  have h0 : volume (M '' (η '' Icc 0 (u τ) ∩ QuantumZipper.H)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hMd hthin
  refine measure_mono_null ?_ h0
  rintro y ⟨⟨t, ht, rfl⟩, hyD⟩
  have htm : (t : ℝ) ∈ Icc (0 : ℝ) τ := ⟨t.coe_nonneg, ht⟩
  have he : radialTip W' t = M (η (u t)) := hwin.radialTip_eq hc0 hη hηc ht
  have hum := hwin.u_mem htm
  have hHb : η (u t) ∈ Hbar := hwin.trace_mem_Hbar hc0 hη hηc hum
  refine ⟨η (u t), ⟨mem_image_of_mem η hum, ?_⟩, he.symm⟩
  rcases (show 0 ≤ (η (u t)).im from hHb).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [he, D, mem_ball, dist_zero_right] at hyD
    exact (norm_mobInv_real (norm_cis _) h.symm).not_lt hyD

/-- **A path with thin windows has a tip curve of zero area.** -/
theorem volume_range_radialTip_of_thin (V : Angle)
    (htr : ∀ s T x : ℚ, 0 ≤ s → 0 < T → AvoidsMod x (V (s : ℝ).toNNReal) →
      WinThinE W (s : ℝ).toNNReal T x) :
    volume (range (radialTip W)) = 0 := by
  have htr' : ∀ s T x : ℚ, 0 ≤ s → 0 < T → AvoidsMod x (V (s : ℝ).toNNReal) →
      WinTracedE W (s : ℝ).toNNReal T x := fun s T x hs hT hx => (htr s T x hs hT hx).traced
  have hgen := generated_of_tracedE hW V htr'
  set valid : ℚ → ℕ → Prop := fun τ n => 0 < τ ∧ (τ : ℝ) ≤ π / 16 ∧ ∀ r ∈ Icc (0 : ℝ) τ,
    |W (((n * τ : ℚ) : ℝ).toNNReal + r.toNNReal) - W ((n * τ : ℚ) : ℝ).toNNReal| < π / 8
  set S : ℚ → ℕ → Set ℂ := fun τ n => {y | valid τ n ∧
    y ∈ radialInv W ((n * τ : ℚ) : ℝ).toNNReal ''
      (radialTip (shiftW W ((n * τ : ℚ) : ℝ).toNNReal) '' {t : ℝ≥0 | (t : ℝ) ≤ τ} ∩ D)}
  have hS : ∀ τ n, volume (S τ n) = 0 := by
    intro τ n
    by_cases hv : valid τ n
    · have hs : (0 : ℚ) ≤ n * τ := by have := hv.1; positivity
      have h0 := window_thin hW V htr hs hv.1 hv.2.1 hv.2.2
      set s : ℝ≥0 := ((n * τ : ℚ) : ℝ).toNNReal
      have hd : DifferentiableOn ℝ (radialInv W s)
          (radialTip (shiftW W s) '' {t : ℝ≥0 | (t : ℝ) ≤ τ} ∩ D) :=
        ((hgen s).1.2.1.restrictScalars ℝ).mono inter_subset_right
      exact measure_mono_null (fun y hy => hy.2)
        (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd h0)
    · exact measure_mono_null (fun y hy => (hv hy.1).elim) measure_empty
  have hsphere : volume (sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere volume 0 1
  have hsub : range (radialTip W) ⊆ sphere (0 : ℂ) 1 ∪ ⋃ τ, ⋃ n, S τ n := by
    rintro y ⟨t, rfl⟩
    set y := radialTip W t with hy
    have hcl : y ∈ closure D := tip_mem_closure hW (hgen t).1
    by_cases hyD : y ∈ D
    swap
    · refine Or.inl ?_
      rw [show (D : Set ℂ) = ball 0 1 from rfl, closure_ball (0 : ℂ) one_ne_zero,
        mem_closedBall, dist_zero_right] at hcl
      rw [show (D : Set ℂ) = ball 0 1 from rfl, mem_ball, dist_zero_right, not_lt] at hyD
      rw [mem_sphere, dist_zero_right]
      exact le_antisymm hcl hyD
    refine Or.inr ?_
    -- the first hitting time of `y`
    have hK : IsCompact (Icc 0 t ∩ radialTip W ⁻¹' {y}) :=
      isCompact_Icc.of_isClosed_subset
        ((hgen t).2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        inter_subset_left
    obtain ⟨t0, ⟨ht0, ht0y⟩, hmin⟩ := hK.exists_isLeast ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
    replace ht0y : radialTip W t0 = y := ht0y
    have hFD : ∀ s : ℝ≥0, radialInv W s '' D = radialDomain W s := fun s =>
      (hgen s).1.2.2.1.image_eq
    have hout : ∀ (s : ℝ≥0) (v : ℂ), v ∈ closure D → v ∉ D → radialInv W s v ∉ radialDomain W s := by
      intro s v hv hvD
      rw [← hFD s]
      exact not_mem_image_of_frontier (hgen s).1.1 (hgen s).1.2.2.1.injOn
        (fun _ hsD ho => RadGen.isOpen_image_radialInv (contW hW s) ho hsD) hv hvD
    have ht00 : 0 < t0 := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have hDU : y ∈ radialDomain W 0 := by
        refine ⟨fun _ => y, rfl, fun _ _ => hyD, fun u hu => ?_⟩
        have hu0 : u = 0 := by simpa using hu
        subst hu0
        rw [NNReal.coe_zero, Icc_self, hasDerivWithinAt_iff_tendsto_slope]
        simp
      have hc : cis (W 0) ∉ D := by
        rw [show (D : Set ℂ) = ball 0 1 from rfl, mem_ball, dist_zero_right, SW.norm_cis']
        exact lt_irrefl 1
      have := hout 0 _ (mem_closure_D_cis _) hc
      apply this
      rw [h0] at ht0y
      change radialTip W 0 ∈ radialDomain W 0
      rwa [ht0y]
    -- the window before that time
    set g : ℝ → ℝ := fun r => W r.toNNReal
    have hg : Continuous g := continuous_toNNReal_comp hW
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t0 + 1)).uniformContinuousOn_of_continuous
      hg.continuousOn
    have hpi := Real.pi_pos
    obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc (π / 8) (by positivity)
    obtain ⟨τ, hτ1, hτ2⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (min 1 (π / 16)) by
      positivity)
    have hτ0 : (0 : ℚ) < τ := by exact_mod_cast hτ1
    have hτπ : (τ : ℝ) ≤ π / 16 := hτ2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hτδ : (τ : ℝ) < δ := hτ2.trans_le (min_le_left _ _)
    have hτ1' : (τ : ℝ) ≤ 1 := hτ2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    set a : ℝ := (t0 : ℝ) / τ with ha
    have ha0 : 0 < a := div_pos (by exact_mod_cast ht00) hτ1
    set n : ℕ := ⌈a⌉₊ - 1 with hn
    have hnc : (n : ℝ) + 1 = ⌈a⌉₊ := by
      have : 1 ≤ ⌈a⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ha0).ne'
      rw [hn, Nat.cast_sub this]; push_cast; ring
    have hlt : ((n * τ : ℚ) : ℝ) < t0 := by
      have h1 : (n : ℝ) < a := by linarith [Nat.ceil_lt_add_one ha0.le]
      have := mul_lt_mul_of_pos_right h1 hτ1
      rw [ha, div_mul_cancel₀ _ hτ1.ne'] at this
      push_cast; exact this
    have hle : (t0 : ℝ) ≤ ((n * τ : ℚ) : ℝ) + τ := by
      have h1 : a ≤ (n : ℝ) + 1 := hnc ▸ Nat.le_ceil a
      have := mul_le_mul_of_nonneg_right h1 hτ1.le
      rw [ha, div_mul_cancel₀ _ hτ1.ne'] at this
      push_cast; linarith
    have hs : (0 : ℚ) ≤ n * τ := by positivity
    have hs' : (0 : ℝ) ≤ ((n * τ : ℚ) : ℝ) := by exact_mod_cast hs
    have hcl' : ∀ r ∈ Icc (0 : ℝ) τ,
        |W (((n * τ : ℚ) : ℝ).toNNReal + r.toNNReal) - W ((n * τ : ℚ) : ℝ).toNNReal| < π / 8 := by
      intro r hr
      have h1 : ((n * τ : ℚ) : ℝ) ∈ Icc (0 : ℝ) (t0 + 1) := ⟨hs', by linarith⟩
      have h2 : ((n * τ : ℚ) : ℝ) + r ∈ Icc (0 : ℝ) (t0 + 1) :=
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have := hδc _ h2 _ h1 (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]; linarith [hr.2])
      rw [Real.dist_eq] at this
      have e : (((n * τ : ℚ) : ℝ) + r).toNNReal = ((n * τ : ℚ) : ℝ).toNNReal + r.toNNReal :=
        Real.toNNReal_add hs' hr.1
      simpa only [g, e] using this
    have hstep := window_stepE hW V htr' hs hτ0 hτπ hcl'
    set s : ℝ≥0 := ((n * τ : ℚ) : ℝ).toNNReal with hsdef
    have hsc : (s : ℝ) = ((n * τ : ℚ) : ℝ) := Real.coe_toNNReal _ hs'
    have hst : s < t0 := by rw [← NNReal.coe_lt_coe, hsc]; exact hlt
    set r : ℝ≥0 := t0 - s with hr
    have hrc : (r : ℝ) = t0 - s := NNReal.coe_sub hst.le
    have hrτ : (r : ℝ) ≤ τ := by rw [hrc, hsc]; linarith
    have hsr : s + r = t0 := add_tsub_cancel_of_le hst.le
    set w := radialTip (shiftW W s) r with hwdef
    have hgr : diskGenerated (shiftW W s) r := hstep.1 r hrτ
    have hyw : y = radialInv W s w := by
      rw [← ht0y, ← hsr, radialTip_add hW (hgen s).1.1 hgr.1]
    have hwcl : w ∈ closure D := tip_mem_closure (continuous_shiftW hW s) hgr
    have hyK : y ∉ radialTip W '' Icc 0 s := by
      rintro ⟨t', ht', htip⟩
      have : t0 ≤ t' := hmin ⟨⟨bot_le, ht'.2.trans (hst.le.trans ht0.2)⟩, htip⟩
      exact absurd (this.trans ht'.2) (not_le.2 hst)
    have hyU : y ∈ radialDomain W s := by
      have hU : radialDomain W s = connectedComponentIn (D \ radialTip W '' Icc 0 s) 0 :=
        (hgen s).1.2.2.2.2.2
      set O := D \ radialTip W '' Icc 0 s
      have hO : IsOpen O :=
        isOpen_ball.sdiff (isCompact_Icc.image_of_continuousOn (hgen s).2).isClosed
      have hyO : y ∈ O := ⟨hyD, hyK⟩
      have hycl : y ∈ closure (radialDomain W s) := by
        rw [← hFD s, hyw]
        exact ((hgen s).1.1 w hwcl).mono subset_closure |>.mem_closure_image hwcl
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hycl (connectedComponentIn O y)
        hO.connectedComponentIn (mem_connectedComponentIn hyO)
      rw [hU] at hz2 ⊢
      rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
      exact mem_connectedComponentIn hyO
    have hwD : w ∈ D := by
      by_contra h
      exact hout s w hwcl h (hyw ▸ hyU)
    refine mem_iUnion.2 ⟨τ, mem_iUnion.2 ⟨n, ⟨hτ0, hτπ, hcl'⟩, ?_⟩⟩
    exact ⟨w, ⟨⟨r, hrτ, rfl⟩, hwD⟩, hyw.symm⟩
  exact measure_mono_null hsub (measure_union_null hsphere
    (measure_iUnion_null fun τ => measure_iUnion_null fun n => hS τ n))

end IGBlueprint.Lib.N28_4
