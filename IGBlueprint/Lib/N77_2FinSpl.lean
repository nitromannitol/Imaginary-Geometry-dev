import IGBlueprint.Lib.N33_1FinIClk

/-!
# Node 77.2: a driver which swallows a given point after a given time

`exists_blow`: a chordal driver can be changed after time `T` so that a point `u` alive at time `T` is swallowed at a finite
time with an infinite radial clock. After time `T` the centred flow of `u` moves on a ray to the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull IsForwardSol)
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

section Ray

variable {b ρ : ℝ} (hb : 0 < b)

/-- The height on the ray of slope `1/ρ`. -/
def ry (b ρ r : ℝ) : ℝ := √(b ^ 2 - 4 * r / (1 + ρ ^ 2))

theorem mpos (ρ : ℝ) : 0 < 1 + ρ ^ 2 := by positivity

theorem ry_cont : Continuous (ry b ρ) := by unfold ry; fun_prop

include hb

theorem ry_zero : ry b ρ 0 = b := by simp [ry, Real.sqrt_sq hb.le]

omit hb in
theorem ry_arg {r : ℝ} (hr : r < (1 + ρ ^ 2) * b ^ 2 / 4) : 0 < b ^ 2 - 4 * r / (1 + ρ ^ 2) := by
  have := mpos ρ
  rw [sub_pos, div_lt_iff₀ this]; linarith

omit hb in
theorem ry_pos {r : ℝ} (hr : r < (1 + ρ ^ 2) * b ^ 2 / 4) : 0 < ry b ρ r := Real.sqrt_pos.2 (ry_arg hr)

omit hb in
theorem ry_end : ry b ρ ((1 + ρ ^ 2) * b ^ 2 / 4) = 0 := by
  have := (mpos ρ).ne'
  rw [ry, show b ^ 2 - 4 * ((1 + ρ ^ 2) * b ^ 2 / 4) / (1 + ρ ^ 2) = 0 by field_simp; ring, Real.sqrt_zero]

omit hb in
theorem ry_deriv {r : ℝ} (hr : r < (1 + ρ ^ 2) * b ^ 2 / 4) :
    HasDerivAt (ry b ρ) (-(2 / ((1 + ρ ^ 2) * ry b ρ r))) r := by
  have h1 : HasDerivAt (fun r : ℝ => b ^ 2 - 4 * r / (1 + ρ ^ 2)) (-(4 / (1 + ρ ^ 2))) r := by
    have := (((hasDerivAt_id r).const_mul 4).div_const (1 + ρ ^ 2)).const_sub (b ^ 2)
    simpa using this
  refine (h1.sqrt (ry_arg hr).ne').congr_deriv ?_
  have h2 := (ry_pos hr).ne'
  have h3 := (mpos ρ).ne'
  show _ / (2 * ry b ρ r) = _
  field_simp
  ring

/-- The point on the ray. -/
def rz (b ρ r : ℝ) : ℂ := (ρ + Complex.I) * (ry b ρ r : ℂ)

omit hb in
theorem slope_ne (ρ : ℝ) : (ρ : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h

omit hb in
theorem rz_im (r : ℝ) : (rz b ρ r).im = ry b ρ r := by simp [rz]

omit hb in
theorem rz_sq (r : ℝ) : ‖rz b ρ r‖ ^ 2 = (1 + ρ ^ 2) * ry b ρ r ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [rz]; ring

theorem ray_sol {V : ℝ → ℝ} {s : ℝ} (hs : s < (1 + ρ ^ 2) * b ^ 2 / 4)
    (hV : ∀ r ∈ Icc 0 s, V r = 2 * ρ * (b - ry b ρ r)) : IsForwardSol V (rz b ρ 0) s (rz b ρ) := by
  have hne : ∀ r ∈ Icc 0 s, rz b ρ r ≠ 0 := fun r hr =>
    mul_ne_zero (slope_ne ρ) (Complex.ofReal_ne_zero.2 (ry_pos (hr.2.trans_lt hs)).ne')
  have hc : Continuous (rz b ρ) := continuous_const.mul (Complex.continuous_ofReal.comp ry_cont)
  refine ⟨hc.continuousOn, fun r hr => ⟨hne r hr, ?_⟩⟩
  have hI : ∫ x in (0 : ℝ)..r, 2 / rz b ρ x = -(ρ - Complex.I) * (ry b ρ r : ℂ) - -(ρ - Complex.I) * (ry b ρ 0 : ℂ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -((ρ : ℂ) - Complex.I) * (ry b ρ x : ℂ)) (fun x hx => ?_) ?_
    · rw [uIcc_of_le hr.1] at hx
      have hx' : x < (1 + ρ ^ 2) * b ^ 2 / 4 := hx.2.trans_lt (hr.2.trans_lt hs)
      refine (((ry_deriv hx').ofReal_comp).const_mul (-((ρ : ℂ) - Complex.I))).congr_deriv ?_
      have h1 : (ry b ρ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ry_pos hx').ne'
      have h2 : (1 + (ρ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (mpos ρ).ne'
      have h3 := slope_ne ρ
      unfold rz
      push_cast
      rw [eq_div_iff (mul_ne_zero h3 h1)]
      field_simp
      linear_combination -Complex.I_sq
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr.1]
      exact continuousOn_const.div hc.continuousOn fun x hx => hne x ⟨hx.1, hx.2.trans hr.2⟩
  rw [hI, hV r hr, ry_zero hb]
  unfold rz
  rw [ry_zero hb]
  push_cast; ring

end Ray

variable {W : ℝ → ℝ} {T : ℝ} {u : ℂ}

/-- The changed driver. -/
def spl (W : ℝ → ℝ) (T b ρ t : ℝ) : ℝ := W (min t T) + 2 * ρ * (b - ry b ρ (max (t - T) 0))

theorem exists_blow (hc : Continuous W) (h0 : W 0 = 0) (hT : 0 ≤ T) (hu : u ∈ QuantumZipper.H \ fwdHull W T) :
    ∃ (V : ℝ → ℝ) (τ : ℝ), EqOn V W (Icc 0 T) ∧ T < τ ∧ Blow V u τ := by
  set z := fwdMap W T u with hz
  have hb : 0 < z.im := InteractingSLE.Ito.im_fwdMap_pos hc hT hu ⟨hT, le_rfl⟩
  set b := z.im with hbdef
  set ρ := z.re / b with hρ
  set r₀ := (1 + ρ ^ 2) * b ^ 2 / 4 with hr₀
  have hr0 : 0 < r₀ := by have := mpos ρ; positivity
  set V := spl W T b ρ with hV
  have hVe : EqOn V W (Icc 0 T) := fun t ht => by
    rw [hV, spl, min_eq_left ht.2, max_eq_right (by linarith [ht.2]), ry_zero hb]; ring
  have hVc : Continuous V := by
    unfold V spl
    exact (hc.comp (by fun_prop)).add (continuous_const.mul (continuous_const.sub (ry_cont.comp (by fun_prop))))
  have hVs : ∀ r, 0 ≤ r → V (T + r) - V T = 2 * ρ * (b - ry b ρ r) := fun r hr => by
    rw [hVe ⟨hT, le_rfl⟩, hV, spl, min_eq_right (by linarith), show T + r - T = r by ring, max_eq_left hr]; ring
  have hz0 : z = rz b ρ 0 := by
    rw [rz, ry_zero hb]
    apply Complex.ext
    · simp [hρ]; field_simp
    · simp [hbdef]
  obtain ⟨w, hw⟩ := InteractingSLE.Ito.exists_isForwardSol_of_mem hT hu
  have hwT : w T = rz b ρ 0 := by rw [← hz0, hz, QuantumZipper.fwdMap_eq hc hu.1 hw ⟨hT, le_rfl⟩]
  have hwV : IsForwardSol V u T w := (InteractingSLE.Ito.isForwardSol_iff_of_eqOn hVe w).2 hw
  have sol : ∀ r, 0 ≤ r → r < r₀ → IsForwardSol V u (T + r) (fun t => if t ≤ T then w t else rz b ρ (t - T)) := by
    intro r hr hr1
    refine QuantumZipper.isForwardSol_glue hT hr hwV ?_
    rw [hwT]
    exact ray_sol hb hr1 fun x hx => hVs x hx.1
  have live : ∀ t, 0 ≤ t → t < T + r₀ → u ∈ QuantumZipper.H \ fwdHull V t := by
    intro t ht ht1
    refine ⟨hu.1, ?_⟩
    obtain ⟨t', h1, h2⟩ := exists_between (max_lt ht1 (by linarith : T < T + r₀))
    have h3 := sol (t' - T) (by linarith [le_max_right t T]) (by linarith)
    rw [add_sub_cancel] at h3
    exact QuantumZipper.LoewnerAlgebra.not_mem_fwdHull_of_sol ht ((le_max_left _ _).trans_lt h1) ⟨_, h3⟩
  have map : ∀ r, 0 ≤ r → r < r₀ → fwdMap V (T + r) u = rz b ρ r := by
    intro r hr hr1
    rw [QuantumZipper.fwdMap_eq hVc hu.1 (sol r hr hr1) ⟨by linarith, le_rfl⟩]
    rcases hr.eq_or_lt with rfl | hr
    · simp [hwT]
    · simp [hr]
  refine ⟨V, T + r₀, hVe, by linarith, hVc, by rw [hVe ⟨le_rfl, hT⟩, h0], hu.1, live, ?_, ?_⟩
  · intro t ht
    by_contra hn
    have ht0 : 0 ≤ T + r₀ := by linarith
    obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull (ht0.trans ht) hu.1 hn
    have hv' := QuantumZipper.isForwardSol_restrict hv ht0 ht
    have e1 : EqOn v (fun t => rz b ρ (t - T)) (Ico T (T + r₀)) := fun t ht => by
      have a1 := QuantumZipper.fwdMap_eq hVc hu.1 hv' ⟨hT.trans ht.1, ht.2.le⟩
      have a2 := map (t - T) (by linarith [ht.1]) (by linarith [ht.2])
      rw [add_sub_cancel] at a2
      rw [← a1, a2]
    have hrzc : Continuous (rz b ρ) := continuous_const.mul (Complex.continuous_ofReal.comp ry_cont)
    have e2 := e1.of_subset_closure (t := Icc T (T + r₀)) (hv'.1.mono (Icc_subset_Icc_left hT))
      (hrzc.comp (by fun_prop)).continuousOn Ico_subset_Icc_self (by rw [closure_Ico (by linarith : T ≠ T + r₀)])
    have e3 := e2 ⟨by linarith, le_rfl⟩
    refine (hv'.2 (T + r₀) ⟨ht0, le_rfl⟩).1 (e3.trans ?_)
    simp only [add_sub_cancel_left]
    rw [rz, hr₀, ry_end]; simp
  · intro M
    set m := 1 + ρ ^ 2 with hm
    have hmp : 0 < m := mpos ρ
    -- the clock after time `T`
    have clock : ∀ r, 0 ≤ r → r < r₀ → ck V u (T + r) = ck V u T + 2 / m * (Real.log b - Real.log (ry b ρ r)) := by
      intro r hr hr1
      have hTr : 0 ≤ T + r := by linarith
      have hlive := live (T + r) hTr (by linarith)
      let G : ℝ → ℝ := fun x => ck V u (T + x) + 2 / m * Real.log (ry b ρ x)
      have hG : ∀ x ∈ Icc 0 r, HasDerivWithinAt G 0 (Icc 0 r) x := by
        intro x hx
        have hx1 := hx.2.trans_lt hr1
        have d1 := ck_deriv hVc hTr hlive (t := T + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have d2 : HasDerivWithinAt (fun x => ck V u (T + x)) (sp V u (T + x)) (Icc 0 r) x := by
          have := d1.scomp x (h := fun x => T + x) (h' := 1) (s := Icc 0 r) ((hasDerivAt_id x).const_add T).hasDerivWithinAt
            fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [one_smul] at this
          exact this
        have hy := ry_pos (b := b) (ρ := ρ) hx1
        have d3 := (((ry_deriv (b := b) (ρ := ρ) hx1).log hy.ne').const_mul (2 / m)).hasDerivWithinAt (s := Icc 0 r)
        refine (d2.add d3).congr_deriv ?_
        rw [sp, map x hx.1 hx1, rz_im, show ‖rz b ρ x‖ ^ 4 = (‖rz b ρ x‖ ^ 2) ^ 2 by ring, rz_sq, ← hm]
        have := hy.ne'
        have := hmp.ne'
        field_simp
        ring
      have h1 := constant_of_has_deriv_right_zero (f := G) (a := 0) (b := r)
        (fun x hx => (hG x hx).continuousWithinAt) (fun x hx => (hG x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
          (by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx.2)] with y hy hy2
            exact ⟨hx.1.trans hy, le_of_lt hy2⟩)) r ⟨hr, le_rfl⟩
      simp only [G, add_zero, ry_zero hb] at h1
      linarith
    have hck0 : 0 ≤ ck V u T := by
      have h1 := live T hT (by linarith)
      have h2 := (N33_1Fin.ck_strict hVc hT h1).monotoneOn ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
      rwa [N33_1Fin.ck_zero (by rw [hVe ⟨le_rfl, hT⟩, h0]) (live 0 le_rfl (by linarith)) hVc] at h2
    set c := m * |M| / 2 + 1 with hcdef
    have hcp : 0 < c := by positivity
    set y := b * Real.exp (-c) with hy
    have hyp : 0 < y := by positivity
    have hyb : y ≤ b := by
      have : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
    set r := m * (b ^ 2 - y ^ 2) / 4 with hrdef
    have hr : 0 ≤ r := by
      have : 0 ≤ b ^ 2 - y ^ 2 := by nlinarith
      positivity
    have hr1 : r < r₀ := by
      rw [hrdef, hr₀]
      have : 0 < m * y ^ 2 := by positivity
      linarith
    have hryr : ry b ρ r = y := by
      rw [ry, ← hm, hrdef, show b ^ 2 - 4 * (m * (b ^ 2 - y ^ 2) / 4) / m = y ^ 2 by
        have := hmp.ne'
        field_simp; ring, Real.sqrt_sq hyp.le]
    refine ⟨T + r, by linarith, by linarith, ?_⟩
    rw [clock r hr hr1, hryr, hy, Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h5 : 2 / m * (Real.log b - (Real.log b + -c)) = |M| + 2 / m := by
      rw [hcdef]; field_simp; ring
    rw [h5]
    have : 0 < 2 / m := by positivity
    linarith [le_abs_self M]

end IGBlueprint.Lib.N77_2Fin
