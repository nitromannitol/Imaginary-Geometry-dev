import IGBlueprint.Lib.N20_2ScreenRad
import IGBlueprint.Lib.N20_2Screen
import IGBlueprint.Lib.N20_2Mirror
import IGBlueprint.Lib.N20_2ColE

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal ComplexConjugate

/-! # Node 20.2: the chordal screen at the first landing

* `isWindow_shift`, `chordDriver_shift`, `chordScreen_shift`: a window of the driver from `s`
  restarted at an inner time `t` is a window of the driver from `s + t`, whose chordal driver is
  the old one read from the chart time `u t`; a flow screen of the restarted driver
  (`noSol_of_affine` with `a = 1`) gives `ChordScreen W (s + t)`.
* `chordScreen_neg`: the screen of the mirrored driver `-W` is a screen of `W` (reflection
  `ζ ↦ -ζ̄` of the forward flow).
* `chordScreen_of_window`, `chordScreen_of_late`: through the canonical late window of
  `late_window`, the screen data `ScreenTraced` give `ChordScreen W τ` at the first zero `τ` of
  the gap.
* `radialTip_ne_of_colHyp`: before the gap leaves `(0, 2π)` the tip is not at the initial force
  point (the collar ball of `radialTip_not_mem`, with the minimum of the gap sine). -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.RadSew

section Shift

theorem hasDerivWithinAt_addShift {F : ℝ → ℝ} {F' t r : ℝ} {S S' : Set ℝ}
    (hm : MapsTo (fun x => x + t) S' S) (h : HasDerivWithinAt F F' S (r + t)) :
    HasDerivWithinAt (fun x => F (x + t)) F' S' r := by
  have h1 : HasDerivWithinAt (fun x : ℝ => x + t) 1 S' r :=
    ((hasDerivAt_id r).add_const t).hasDerivWithinAt
  simpa [Function.comp_def] using h.scomp r h1 hm

theorem shiftW_add (W : Angle) (s t : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    shiftW W (s + t) r.toNNReal = shiftW W s (r + t).toNNReal := by
  simp only [shiftW]
  rw [Real.toNNReal_add hr t.coe_nonneg, Real.toNNReal_coe]
  congr 1
  ring

variable {W : Angle} {s t : ℝ≥0} {T T' : ℝ} {θ A C u : ℝ → ℝ}

/-- **A window restarted at an inner time.** -/
theorem isWindow_shift (hw : IsWindow (shiftW W s) T θ A C u) (hT' : 0 ≤ T')
    (hTT : (t : ℝ) + T' ≤ T) :
    IsWindow (shiftW W (s + t)) T' (fun r => θ (r + t)) (fun r => A (r + t))
      (fun r => C (r + t)) (fun r => u (r + t) - u t) := by
  have hmem : MapsTo (fun x => x + (t : ℝ)) (Icc 0 T') (Icc 0 T) := fun r hr =>
    ⟨by linarith [hr.1, t.coe_nonneg], by linarith [hr.2]⟩
  have hsh : ∀ r ∈ Icc 0 T', shiftW W (s + t) r.toNNReal = shiftW W s (r + t).toNNReal :=
    fun r hr => shiftW_add W s t hr.1
  have hzc : ∀ r ∈ Icc 0 T',
      zc (fun r => θ (r + t)) (shiftW W (s + t)) r = zc θ (shiftW W s) (r + t) :=
    fun r hr => by simp only [zc]; rw [hsh r hr]
  refine ⟨hT', (hw.cont.comp (continuous_id.add continuous_const).continuousOn hmem).congr
      fun r hr => hsh r hr, fun r hr => ?_, fun r hr => ?_, fun r hr => hw.A_pos _ (hmem hr),
    fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, by simp⟩
  · have h := hasDerivWithinAt_addShift hmem (hw.pole _ (hmem hr))
    beta_reduce
    rw [hsh r hr]
    exact h
  · beta_reduce
    rw [hsh r hr]
    exact hw.sep _ (hmem hr)
  · rw [hzc r hr]; exact hasDerivWithinAt_addShift hmem (hw.A_deriv _ (hmem hr))
  · rw [hzc r hr]; exact hasDerivWithinAt_addShift hmem (hw.C_deriv _ (hmem hr))
  · have h := (hasDerivWithinAt_addShift hmem (hw.u_deriv _ (hmem hr))).sub_const (u t)
    simp only [udot] at h ⊢
    rw [hzc r hr]
    exact h

/-- The restarted chordal driver is the old one read from the chart time `u t`. -/
theorem chordDriver_shift (hw : IsWindow (shiftW W s) T θ A C u) (hT' : 0 ≤ T')
    (hTT : (t : ℝ) + T' ≤ T) {v : ℝ} (hv : v ∈ Icc 0 (u (T' + t) - u t)) :
    chordDriver (fun r => A (r + t)) (fun r => C (r + t)) (fun r => θ (r + t))
        (shiftW W (s + t)) (fun r => u (r + t) - u t) T' v =
      chordDriver A C θ (shiftW W s) u T (u t + v) := by
  have hw' := isWindow_shift hw hT' hTT
  obtain ⟨x, hx, hxv⟩ := surjOn_clock hT' hw'.continuousOn_u hw'.u_zero hv
  rw [← hxv, hw'.chordDriver_clock hx]
  have e : u t + (u (x + t) - u t) = u (x + t) := by ring
  have hxt : x + t ∈ Icc 0 T := ⟨by linarith [hx.1, t.coe_nonneg], by linarith [hx.2]⟩
  simp only
  rw [e, hw.chordDriver_clock hxt]
  simp only [wch, zc]
  rw [shiftW_add W s t hx.1]

/-- **The chordal screen from a flow screen of the restarted driver.** -/
theorem chordScreen_shift (hw : IsWindow (shiftW W s) T θ A C u) (ht : (t : ℝ) < T)
    {f : ℝ≥0 → ℝ} (hf : FlowScreen f (ENNReal.ofReal (u T - u t)))
    (hfe : ∀ v : ℝ, 0 ≤ v → v ≤ u T - u t → f v.toNNReal =
      chordDriver A C θ (shiftW W s) u T (u t + v) - chordDriver A C θ (shiftW W s) u T (u t)) :
    ChordScreen W (s + t) := by
  set T' := (T - t) / 2 with hT'def
  have hT'0 : 0 < T' := by rw [hT'def]; linarith
  have hTT : (t : ℝ) + T' ≤ T := by rw [hT'def]; linarith
  have hw' := isWindow_shift hw hT'0.le hTT
  have hm := hw.strictMonoOn_u
  have ht0 := t.coe_nonneg
  have hu1 : u t < u (T' + t) :=
    hm ⟨ht0, ht.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hu2 : u (T' + t) < u T := hm ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  set V := u (T' + t) - u t with hV
  have hV0 : 0 < V := by rw [hV]; linarith
  have hVl : (((V / 1 ^ 2).toNNReal : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal (u T - u t) := by
    rw [one_pow, div_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by rw [hV]; linarith)
  obtain ⟨ε', hε', hscr⟩ := noSol_of_affine hf (a := 1)
    (b := chordDriver A C θ (shiftW W s) u T (u t))
    (D := chordDriver (fun r => A (r + t)) (fun r => C (r + t)) (fun r => θ (r + t))
      (shiftW W (s + t)) (fun r => u (r + t) - u t) T') one_pos hV0 hVl (fun v hv => by
        rw [one_pow, div_one, one_mul, hfe v hv.1 (by linarith [hv.2]),
          chordDriver_shift hw hT'0.le hTT hv]
        ring)
  have h0 := chordDriver_shift hw hT'0.le hTT (v := 0) ⟨le_rfl, hV0.le⟩
  rw [add_zero] at h0
  exact ⟨T', _, _, _, _, ε', hw', hε', fun ζ hζ hζb hsol => hscr ζ hζ (by rw [← h0]; exact hζb)
    hsol⟩

end Shift

/-- **The mirrored screen.** -/
theorem chordScreen_neg {W : Angle} {τ : ℝ≥0} (h : ChordScreen (fun r => -W r) τ) :
    ChordScreen W τ := by
  obtain ⟨T, θ, A, C, u, ε', hw, hε', hs⟩ := h
  have hsh : ∀ r, shiftW (fun r => -W r) τ r = -shiftW W τ r := fun r => rfl
  have hzc : ∀ r, zc (fun r => -θ r) (shiftW W τ) r = -zc θ (shiftW (fun r => -W r) τ) r :=
    fun r => by
      simp only [zc, hsh]
      rw [← cot_neg]
      congr 1
      ring
  have hw' : IsWindow (shiftW W τ) T (fun r => -θ r) A (fun r => -C r) u := by
    refine ⟨hw.nonneg, hw.cont.neg.congr fun r _ => (neg_neg _).symm,
      fun r hr => ?_, fun r hr => ?_, hw.A_pos, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_,
      hw.u_zero⟩
    · exact (hw.pole r hr).neg.congr_deriv (by rw [hsh, ← cot_neg]; congr 1; ring)
    · have h := hw.sep r hr
      rw [hsh] at h
      rw [show (-θ r - shiftW W τ r.toNNReal) / 2 = -((θ r - -shiftW W τ r.toNNReal) / 2) by ring,
        Real.sin_neg, neg_ne_zero]
      exact h
    · rw [hzc]; exact (hw.A_deriv r hr).congr_deriv (by ring)
    · rw [hzc]; exact (hw.C_deriv r hr).neg.congr_deriv (by ring)
    · exact (hw.u_deriv r hr).congr_deriv (by simp only [udot]; rw [hzc]; ring)
  have hcd : ∀ v, chordDriver A (fun r => -C r) (fun r => -θ r) (shiftW W τ) u T v =
      -chordDriver A C θ (shiftW (fun r => -W r) τ) u T v := fun v => by
    simp only [chordDriver, wch]
    rw [hzc]
    ring
  have hD : -chordDriver A (fun r => -C r) (fun r => -θ r) (shiftW W τ) u T =
      chordDriver A C θ (shiftW (fun r => -W r) τ) u T :=
    funext fun v => by rw [Pi.neg_apply, hcd, neg_neg]
  refine ⟨T, fun r => -θ r, A, fun r => -C r, u, ε', hw', hε', fun ζ hζ hζb ⟨U, hU⟩ =>
    hs (-conj ζ) (by simpa using hζ) ?_
      ⟨_, hD ▸ QuantumZipper.LoewnerAlgebra.isForwardSol_reflect hU⟩⟩
  have e : -conj ζ - ((chordDriver A C θ (shiftW (fun r => -W r) τ) u T 0 : ℝ) : ℂ) =
      -conj (ζ - ((chordDriver A (fun r => -C r) (fun r => -θ r) (shiftW W τ) u T 0 : ℝ) : ℂ)) := by
    rw [hcd 0, map_sub, Complex.conj_ofReal]
    push_cast
    ring
  rw [e, norm_neg, Complex.norm_conj]
  exact hζb

section Late

open IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.ChartInst

/-- **The chordal screen through a canonical window with screen data.** -/
theorem chordScreen_of_window {W : Angle} (hW : Continuous W) {g : ℝ → ℝ} {s : ℝ≥0} {T z : ℝ}
    (hT : 0 ≤ T) (h : ScreenTraced W g s T z) {θ : ℝ → ℝ} (h0 : θ 0 = z)
    (hd : ∀ r ∈ Icc 0 T,
      HasDerivWithinAt θ (Real.cot ((θ r - shiftW W s r.toNNReal) / 2)) (Icc 0 T) r)
    (hs : ∀ r ∈ Icc 0 T, Real.sin ((θ r - shiftW W s r.toNNReal) / 2) ≠ 0)
    (hg0 : g 0 ∈ Ioo 0 (2 * π))
    (hside : ∀ k : ℤ, z - W s - 2 * π * k ∈ Ioo 0 (2 * π) → g 0 < z - W s - 2 * π * k)
    {t : ℝ≥0} (ht : (t : ℝ) < T) (hz : Real.sin (g t / 2) = 0)
    (hne : ∀ r' ∈ Ico 0 (t : ℝ), Real.sin (g r' / 2) ≠ 0) :
    ChordScreen W (s + t) := by
  have hw := continuous_wOf hW s
  obtain ⟨k, n, hkn⟩ := pole_canon (w := wOf W s) hw hT h0 hd hs
  set ε0 : ℝ := 1 / ((n : ℝ) + 1) with hε0def
  set ε : ℝ := ε0 / 4 with hεdef
  set y0 := z - wOf W s 0 - 2 * π * k with hy0
  have hε0 : 0 < ε0 := by positivity
  have hε01 : ε0 ≤ 1 := by
    rw [hε0def, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hε : 0 < ε := by positivity
  have hεπ : ε < π := by linarith [Real.pi_gt_three]
  have hin0 : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε0 (2 * π - ε0) := fun r hr =>
    (hkn r hr).2
  have hin : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε (2 * π - ε) := fun r hr =>
    ⟨by linarith [(hin0 r hr).1], by linarith [(hin0 r hr).2]⟩
  have hY0 : Yp ε y0 (wOf W s) 0 = y0 := WinDet.Yp_zero hw hε hεπ
  have hyI : y0 ∈ Icc ε (2 * π - ε) := by
    have := hin 0 ⟨le_rfl, hT⟩
    rwa [hY0] at this
  have hws : wOf W s 0 = W s := by
    show W (s + (0 : ℝ).toNNReal) = W s
    rw [Real.toNNReal_zero, add_zero]
  have hyO : y0 ∈ Ioo 0 (2 * π) := ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
  have hgy : g 0 < y0 := by
    have := hside k (by rw [← hws]; exact hyO)
    rw [← hws] at this
    exact this
  have hsin : 0 < Real.sin ((y0 - g 0) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hg0.1, hyO.2])
  set A0 := aOf y0 (g 0) with hA0def
  have hA0 : 0 < A0 := aOf_pos hyO
  have hk : z - wOf W s 0 - y0 = 2 * π * k := by rw [hy0]; ring
  have hwW : ∀ r, 0 ≤ r → wOf W s r = shiftW W s r.toNNReal := fun r _ => rfl
  have hzc : ∀ r ∈ Icc 0 T, zc θ (shiftW W s) r = Zp ε y0 (wOf W s) r := fun r hr => by
    have := zc_eq_of_inside (x := z) hwW hk hr.1 (hin r hr)
    rw [zc] at this ⊢
    rw [(hkn r hr).1]
    exact this
  have hwin : IsWindow (shiftW W s) T θ (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s))
      (up A0 ε y0 (wOf W s)) := by
    refine ⟨hT, hw.continuousOn, hd, hs, fun r _ => Ap_pos hA0 r, fun r hr => ?_, fun r hr => ?_,
      fun r hr => ?_, by simp [up]⟩
    · rw [hzc r hr]; exact hasDerivWithinAt_Ap hw hε hεπ hT hr
    · rw [hzc r hr]; exact hasDerivWithinAt_Cp hw hε hεπ hT hr
    · rw [udot, hzc r hr]; exact hasDerivWithinAt_up hw hε hεπ hT hr
  have hcd : chordDriver (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s)) θ (shiftW W s)
      (up A0 ε y0 (wOf W s)) T = chD A0 ε y0 (wOf W s) T := by
    funext v
    have hmem : max 0 (min T (invClock (up A0 ε y0 (wOf W s)) T v)) ∈ Icc 0 T :=
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    rw [chordDriver, wch, hzc _ hmem, chD]
  have hscr := h k n hin0 hg0 hsin t ⟨t.coe_nonneg, ht⟩ hz hne
  refine chordScreen_shift hwin ht hscr fun v hv0 _ => ?_
  rw [hcd]
  simp only [Real.coe_toNNReal _ hv0]
  rfl

/-- **The chordal screen at the first zero of the gap** (path by path), through the late window
of `late_window`. -/
theorem chordScreen_of_late {W : Angle} (hW : Continuous W) {G : ℝ≥0 → ℝ} (hGc : Continuous G)
    (hG : ∀ t, G t ∈ Icc 0 (2 * π))
    (hS : ∀ s T z : ℚ, 0 ≤ s → 0 ≤ T →
      ScreenTraced W (fun u => G ((s : ℝ).toNNReal + u.toNNReal)) (s : ℝ).toNNReal T z)
    {τ : ℝ≥0} (hτ0 : 0 < τ) (hτ : G τ = 0) (hfirst : ∀ t < τ, G t ≠ 0) :
    ChordScreen W τ := by
  obtain ⟨s, T, z, θ, hs0, hs2, hT0, hsT, hθ0, hpole, hsep, hg0, hside, hne⟩ :=
    late_window hW hGc hG hτ0 hτ hfirst
  have hs0r : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  set s' : ℝ≥0 := (s : ℝ).toNNReal with hs'
  have hs'r : (s' : ℝ) = s := Real.coe_toNNReal _ hs0r
  have hs'τ : s' ≤ τ := by rw [← NNReal.coe_le_coe, hs'r]; exact hs2.le
  set t : ℝ≥0 := τ - s' with htdef
  have htr : (t : ℝ) = τ - s := by rw [htdef, NNReal.coe_sub hs'τ, hs'r]
  have hst : s' + t = τ := add_tsub_cancel_of_le hs'τ
  have hzero : Real.sin ((fun u : ℝ => G (s' + u.toNNReal)) t / 2) = 0 := by
    simp only [Real.toNNReal_coe, hst, hτ, zero_div, Real.sin_zero]
  have h := chordScreen_of_window hW hT0.le (hS s T z hs0 (by exact_mod_cast hT0.le)) hθ0 hpole
    hsep hg0 hside (by rw [htr]; linarith) hzero hne
  rwa [hst] at h

end Late

section Collar

/-- **Before the gap closes the tip is not at the force point** (the collar ball). -/
theorem radialTip_ne_of_colHyp {W : Angle} {v : ℝ → ℝ} {t : ℝ≥0} (hC : ColHyp W v t)
    (hg : diskGenerated W t) (hsc : ContinuousOn (sg W v) (Icc 0 (t : ℝ))) :
    radialTip W t ≠ cis (v 0) := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 t.coe_nonneg) hsc
  have hpos : ∀ r ∈ Icc 0 (t : ℝ), 0 < sg W v r := fun r hr => hC.hs r hr
  have hcl : ContinuousOn (fun r => 1 / (2 * sg W v r ^ 2)) (Icc 0 (t : ℝ)) :=
    continuousOn_const.div (continuousOn_const.mul (hsc.pow 2)) fun r hr => by
      have := hpos r hr; positivity
  have hE0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hn := radialTip_not_mem hC hg hE0 (by norm_num) (c := sg W v x)
    (A := fun s => ∫ y in (0 : ℝ)..s, 1 / (2 * sg W v y ^ 2)) intervalIntegral.integral_same
    (fun r hr => hasDerivWithinAt_integral_Icc t.coe_nonneg hcl hr) fun r hr => by
      have hA : 0 ≤ ∫ y in (0 : ℝ)..r, 1 / (2 * sg W v y ^ 2) :=
        intervalIntegral.integral_nonneg hr.1 fun y _ => by positivity
      have h1 : 1 ≤ Real.exp (1 / 2 * ∫ y in (0 : ℝ)..r, 1 / (2 * sg W v y ^ 2)) :=
        Real.one_le_exp (by positivity)
      have h2 : sg W v x ≤ sg W v r := hmin hr
      nlinarith [hpos r hr]
  intro h
  apply hn
  rw [h]
  exact Metric.mem_ball_self (by have := hpos x hx; positivity)

/-- The force point equation gives the collar hypotheses on a window inside. -/
theorem colHyp_of {r : Radial} {w : ℝ} (hW : Continuous r.W) (hV : Continuous (r.V 0))
    (hVe : ∀ t, r.V 0 t = w + π + cotInt r.oneGap t) {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ u ∈ Icc 0 T, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π)) : ColHyp r.W (fp r) T := by
  have hGc : Continuous r.oneGap := hV.sub hW
  refine ⟨hT, (hW.comp continuous_real_toNNReal).continuousOn, fun u hu => ?_,
    fun u hu => sin_half_pos' (hin u hu)⟩
  have hd := hasDerivWithinAt_integral_Icc hT (GapData.continuousOn_cot hGc hin) hu
  have hd2 := hd.const_add (w + π)
  have hval : -Real.cot ((r.W u.toNNReal - fp r u) / 2) = Real.cot (r.oneGap u.toNNReal / 2) := by
    have e : (r.W u.toNNReal - fp r u) / 2 = -(r.oneGap u.toNNReal / 2) := by
      simp only [fp, Radial.oneGap]; ring
    rw [e, cot_neg, neg_neg]
  rw [hval]
  refine hd2.congr_of_mem (fun s hs => ?_) hu
  simp only [fp, hVe, cotInt, Real.coe_toNNReal s hs.1]

/-- **The tip is not at the initial force point while the gap is inside.** -/
theorem tip_ne_of_inside {r : Radial} {w : ℝ} (hW : Continuous r.W) (hV : Continuous (r.V 0))
    (hVe : ∀ t, r.V 0 t = w + π + cotInt r.oneGap t) {t : ℝ≥0} (hg : diskGenerated r.W t)
    (hin : ∀ u ≤ t, r.oneGap u ∈ Ioo 0 (2 * π)) : radialTip r.W t ≠ cis (w + π) := by
  have hin' : ∀ u ∈ Icc 0 (t : ℝ), r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := fun u hu =>
    hin _ (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2)
  have hC := colHyp_of hW hV hVe t.coe_nonneg hin'
  have hsc : ContinuousOn (sg r.W (fp r)) (Icc 0 (t : ℝ)) :=
    (Real.continuous_sin.comp (((hV.sub hW).comp continuous_real_toNNReal).div_const 2))
      |>.continuousOn
  have h := radialTip_ne_of_colHyp hC hg hsc
  have h0 : fp r 0 = w + π := by simp [fp, hVe, cotInt]
  rwa [h0] at h

end Collar

section Assembly

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.ChartRad

/-- The force point equation, almost surely. -/
theorem ae_fpData {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, Continuous (r.V 0) ∧
      ∀ t, r.V 0 t = w + π + cotInt r.oneGap t := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P := by
    rw [ae_iff]
    exact measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
      RadTransfer.continuous_canonBM0 hρ hx
  filter_upwards [hae] with f hf
  have hgg := goodGap_of_mem (P := P) (μ := μ) RadTransfer.continuous_canonBM0 hρ hf
  rw [radProc_of_mem hf]
  refine ⟨(continuous_build (w := w) (x := π) hgg.1 hgg.2.2.1).2 0, fun t => ?_⟩
  rw [funext (oneGap_build w π _)]
  simp [build]

/-- **The mirrored screen data**, almost surely: the screens of the reflected driver `-W` with
the reflected gap `2π - X` (as `ae_mirror_landing` for the landing). -/
theorem ae_screenMirror {q ρ μ w : ℝ} (hq4 : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ s T z : ℚ, 0 ≤ s → 0 ≤ T →
      ScreenTraced (fun x => -r.W x)
        (fun u => 2 * π - r.oneGap ((s : ℝ).toNNReal + u.toNNReal)) (s : ℝ).toNNReal T z := by
  have hq : 0 < q := by linarith
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  obtain ⟨B', hB'def⟩ : ∃ B' : ℝ≥0 → QuantumZipper.RS.CPath → ℝ,
      B' = fun t f => -RadTransfer.canonBM0 t f := ⟨_, rfl⟩
  have hB' : IsBrownianReal B' P := by rw [hB'def]; exact hB.neg
  have hBm' : ∀ r, Measurable (B' r) := fun r => by rw [hB'def]; exact (hBm r).neg
  have hBc' : ∀ f, Continuous (B' · f) := fun f => by rw [hB'def]; exact (hBc f).neg
  have hB0' : ∀ f, B' 0 f = 0 := fun f => by
    rw [hB'def]; simp only [RadTransfer.canonBM0_zero, neg_zero]
  -- validity of both processes
  have hv1 : ∀ᵐ f ∂P, (radProc q ρ μ w π RadTransfer.canonBM0 f).life = ⊤ ∧
      (radProc q ρ μ w π RadTransfer.canonBM0 f).valid := by
    have := ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx
    rw [OneUnique.radial_eq_map hρ hx hB hBm hBc RadTransfer.canonBM0_zero] at this
    exact ae_of_ae_map (measurable_radProc hBm hBc hρ).aemeasurable this
  have hv2 : ∀ᵐ f ∂P, (radProc q ρ (-μ) (-w) π B' f).life = ⊤ ∧
      (radProc q ρ (-μ) (-w) π B' f).valid := by
    have := ChartInst.ae_valid_radial (μ := -μ) (w := -w) hq hρ hx
    rw [OneUnique.radial_eq_map hρ hx hB' hBm' hBc' hB0'] at this
    exact ae_of_ae_map (measurable_radProc hBm' hBc' hρ).aemeasurable this
  have hG1 : ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact measure_compl_Gd hB hBm hBc hρ hx
  have hG2 : ∀ᵐ f ∂P, f ∈ Gd q ρ (-μ) π B' P := by
    rw [ae_iff]; exact measure_compl_Gd hB' hBm' hBc' hρ hx
  have hL : ∀ s T z : ℚ, ∀ᵐ f ∂P, 0 ≤ s → 0 ≤ T →
      ScreenTraced (radProc q ρ (-μ) (-w) π B' f).W
        (fun u => (radProc q ρ (-μ) (-w) π B' f).oneGap
          ((s : ℝ).toNNReal + u.toNNReal)) (s : ℝ).toNNReal T z := fun s T z => by
    by_cases hT : (0 : ℝ) ≤ T
    · filter_upwards [ae_screenTraced (μ := -μ) (w := -w) hq4 hρ hρa hx hB' hBm' hBc'
        (s : ℝ).toNNReal hT z] with f hf _ _ using hf
    · exact Eventually.of_forall fun f _ h => absurd (by exact_mod_cast h) hT
  filter_upwards [hG1, hG2, ae_all_iff.2 fun s => ae_all_iff.2 fun T =>
    ae_all_iff.2 fun z => hL s T z] with f hf1 hf2 hl
  -- identify the mirrored gap
  have g1 := goodGap_of_mem (P := P) (μ := μ) hBc hρ hf1
  have g2 := goodGap_of_mem (P := P) (μ := -μ) hBc' hρ hf2
  have g1' := goodGap_reflect g1
  rw [show 2 * π - π = π by ring] at g1'
  have e1 := gapEq_of_goodGap g1' (by simp only [RadTransfer.canonBM0_zero, neg_zero])
  have e2 := gapEq_of_goodGap g2 (hB0' f)
  subst hB'def
  have hcon := GapContraction.gapContraction q ρ (-μ) hρ.le _ _ _ e1 e2
  have z1 := goodGap_zero g1' (by simp only [RadTransfer.canonBM0_zero, neg_zero])
  have z2 := goodGap_zero g2 (hB0' f)
  have hGeq : gapPath q ρ (-μ) π (fun t f => -RadTransfer.canonBM0 t f) f =
      fun t => 2 * π - gapPath q ρ μ π RadTransfer.canonBM0 f t := by
    funext t
    have := hcon 0 t bot_le
    rw [z1, z2, sub_self, abs_zero, mul_zero] at this
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 this)).symm
  rw [radProc_of_mem hf2, hGeq] at hl
  rw [radProc_of_mem hf1]
  have hWe : (build (-w) π (fun s => 2 * π - gapPath q ρ μ π RadTransfer.canonBM0 f s)).W =
      fun s => -(build w π (gapPath q ρ μ π RadTransfer.canonBM0 f)).W s :=
    funext fun s => build_W_reflect w _ s
  rw [hWe] at hl
  intro s T z hs hT
  simpa only [oneGap_build] using hl s T z hs hT

/-- **The windowed chordal screen at the first landing** (`hC` of `lowSep_of_window`), for
`ρ ≤ q/2 − 4`. The first landing time is the first time the gap leaves `(0, 2π)`: before it the
collar keeps the tip off the force point (`tip_ne_of_inside`), and then the landing holds. There
the late window gives the screen, directly if the gap vanishes and through the mirror if it
reaches `2π`. -/
theorem ae_chordScreen {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hρc : ρ ≤ crit q)
    (hland : RightLanding q ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ τ : ℝ≥0, r.tip τ = cis (w + π) →
      (∀ t < τ, r.tip t ≠ cis (w + π)) → ChordScreen r.W τ := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hav : ρ < avoid q := hρc.trans_lt (crit_lt_avoid q)
  have hq4 : 4 < q := by unfold crit at hρc; linarith
  have hv := ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx
  unfold OneRadial at hv
  filter_upwards [hv, ae_W_zero (μ := μ) (w := w) hq hρ, ae_landData (μ := μ) (w := w) hq hρ hland,
    ae_gap_hits_zero (μ := μ) (w := w) hq hρ hav, ae_force_flow (μ := μ) (w := w) hq hρ,
    ae_mirror_landing (μ := μ) (w := w) hq hρ hland, ae_screenData (μ := μ) (w := w) hq4 hρ hav,
    ae_screenMirror (μ := μ) (w := w) hq4 hρ hav, ae_fpData (μ := μ) (w := w) hq hρ]
    with r hr hWW hdat hhit hd hleft hS hSm hfp
  obtain ⟨hGc, hGr, hG0, hL⟩ := hdat
  obtain ⟨t0, ht0⟩ := hhit
  have hW := hWW.1
  have hgen : ∀ t, diskGenerated r.W t := fun t =>
    hr.2.2 t (by rw [hr.1]; exact ENNReal.coe_lt_top)
  set Z : Set ℝ≥0 := {t | r.oneGap t = 0 ∨ r.oneGap t = 2 * π} with hZ
  have hZc : IsClosed Z :=
    (isClosed_singleton.preimage hGc).union (isClosed_singleton.preimage hGc)
  have hZne : Z.Nonempty := ⟨t0, Or.inl ht0⟩
  set τ₀ := sInf Z with hτdef
  have hτZ : τ₀ ∈ Z := hZc.csInf_mem hZne (OrderBot.bddBelow Z)
  have hbefore : ∀ t < τ₀, r.oneGap t ∈ Ioo 0 (2 * π) := fun t ht => by
    have hn : t ∉ Z := fun h => absurd (csInf_le (OrderBot.bddBelow Z) h) (not_le.2 ht)
    simp only [hZ, mem_setOf_eq, not_or] at hn
    exact ⟨lt_of_le_of_ne (hGr t).1 (Ne.symm hn.1), lt_of_le_of_ne (hGr t).2 hn.2⟩
  have hτ0 : 0 < τ₀ := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0] at hτZ
    rcases hτZ with h | h <;> rw [hG0] at h <;> linarith [Real.pi_pos]
  have htip0 : r.tip τ₀ = cis (w + π) := by
    rcases hτZ with hz | h2
    · obtain ⟨s, hs0, hsτ, htip⟩ := tip_eq_inv_force hW hgen hGc hGr hL hτ0 hz
        fun t ht => (hbefore t ht).1.ne'
      show radialTip r.W τ₀ = _
      rw [htip]
      exact hd _ fun t ht => hbefore t (lt_of_le_of_lt ht (by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hs0)]; exact hsτ))
    · exact hleft τ₀ h2 hbefore
  intro τ hτ hfirst
  have hle1 : τ₀ ≤ τ := by
    by_contra hlt
    push_neg at hlt
    exact tip_ne_of_inside hW hfp.1 hfp.2 (hgen τ)
      (fun u hu => hbefore u (lt_of_le_of_lt hu hlt)) hτ
  have hle2 : τ ≤ τ₀ := by
    by_contra hlt
    push_neg at hlt
    exact hfirst τ₀ hlt htip0
  rw [le_antisymm hle2 hle1]
  rcases hτZ with hz | h2
  · exact chordScreen_of_late hW hGc hGr hS hτ0 hz fun t ht => (hbefore t ht).1.ne'
  · refine chordScreen_neg (chordScreen_of_late (G := fun t => 2 * π - r.oneGap t) hW.neg
      (continuous_const.sub hGc) (fun t => ⟨by linarith [(hGr t).2], by linarith [(hGr t).1]⟩)
      hSm hτ0 (by simp only [h2, sub_self]) fun t ht h => ?_)
    have h1 := (hbefore t ht).2
    have h' : 2 * π - r.oneGap t = 0 := h
    linarith

end Assembly

/-- The force-point neighborhood follows from exact chordal landing in the low regime. -/
theorem n20_2_of_rightLanding (q ρ μ w : ℝ) (hq : 0 < q) (hρ : -2 < ρ)
    (hland : ρ ≤ crit q → RightLanding q ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ N ∈ 𝓝 (cis (w + π)),
      (∀ᶠ t in atTop, r.tip t ∉ N) ∧
      (avoid q ≤ ρ → Disjoint N (range r.tip)) ∧
      (ρ < avoid q → ∃ t, Disjoint N (closure (r.dom t))) :=
  n20_2_of_lowSep hq hρ fun hc => lowSep_of_window hq hρ
    (ae_tip_force hq hρ hc (hland hc)) (ae_chordScreen hq hρ hc (hland hc))

end IGBlueprint.Lib.N20_2
