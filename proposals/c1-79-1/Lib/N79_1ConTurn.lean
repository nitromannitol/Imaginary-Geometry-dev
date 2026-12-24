import IGBlueprint.Lib.N79_1Dkr31
import IGBlueprint.Geometry
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-! The turning of a closed-up periodic curve (x2). A curve `c` with `c (2π) = c 0 + 2πi` that is injective has a
secant direction along `h ∈ [0,2π]` from the tangent direction at `0` to the direction `i`. A lift `Θ` of the tangent
direction is *upright* when the secant lift started at `Θ` ends at exactly `π/2`. Uprightness is kept under
deformations of the curve, and two upright lifts agree. -/

set_option autoImplicit false
noncomputable section

open Set Complex MeasureTheory
open scoped Real

namespace IGBlueprint.CutRefRot

end IGBlueprint.CutRefRot



/-! ## s3: no turn between a mark of the left edge and the far edge -/

namespace IGBlueprint.StartTurn

open IGBlueprint IGBlueprint.CutRefRot Set Filter Topology Complex
open scoped Real

/-- `β` is an argument of `Φ'` on the strip, small on one vertical line. If `Φ` maps into the right half plane and `y0·i`
is sent to the imaginary axis, then the value `2πk` that `β` takes there is `0`. -/
theorem turn_zero {m : ℝ} {Φ Φ' : ℂ → ℂ} {β : ℂ → ℝ} (S : Strip (Ioo 0 m) Φ Φ' β)
    (hper : ∀ (w : ℂ) (n : ℤ), w.re ∈ Ioo 0 m → β (w + (n * (2 * π) : ℝ) * I) = β w)
    (hpos : ∀ w : ℂ, w.re ∈ Ioo 0 m → 0 < (Φ w).re)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo 0 m) (hβ : ∀ y : ℝ, |β (x0 + y * I)| < 1)
    {y0 : ℝ} {k : ℤ} (hlim : Tendsto β (𝓝[re ⁻¹' Ioo 0 m] ((y0 : ℂ) * I)) (𝓝 ((k : ℝ) * (2 * π))))
    (hre : Tendsto (fun w => (Φ w).re) (𝓝[re ⁻¹' Ioo 0 m] ((y0 : ℂ) * I)) (𝓝 0)) : k = 0 := by
  have hπ := Real.pi_gt_three
  have hm : 0 < m := hx0.1.trans hx0.2
  obtain ⟨ρ, hρ, hρβ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim 1 one_pos
  set r : ℝ := min (ρ / 2) 1 with hr
  have hr0 : 0 < r := lt_min (by linarith) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set x2 : ℝ := min (m / 2) (ρ / 4) with hx2
  have hx20 : 0 < x2 := lt_min (by linarith) (by linarith)
  have hx2m : x2 < m := (min_le_left _ _).trans_lt (by linarith)
  -- the far part of the loop stays away from the imaginary axis
  have hline : ∀ x ∈ Ioo 0 m, ∀ y : ℝ, ((x : ℂ) + y * I).re ∈ Ioo 0 m := fun x hx y => by
    simpa using hx
  have hcont : ContinuousOn Φ (re ⁻¹' Ioo 0 m) := fun w hw => (S.deriv w hw).continuousAt.continuousWithinAt
  have hΦper : ∀ (w : ℂ) (n : ℤ), w.re ∈ Ioo 0 m → (Φ (w + (n * (2 * π) : ℝ) * I)).re = (Φ w).re := by
    intro w n hw
    have step : ∀ v : ℂ, v.re ∈ Ioo 0 m → (Φ (v + (2 * π : ℝ) * I)).re = (Φ v).re := fun v hv => by
      rw [S.per v hv]; simp
    have mem : ∀ j : ℤ, (w + (j * (2 * π) : ℝ) * I).re ∈ Ioo 0 m := fun j => by simpa using hw
    induction n using Int.induction_on with
    | zero => simp
    | succ j ih =>
      have e : w + ((((j : ℤ) + 1 : ℤ) : ℝ) * (2 * π) : ℝ) * I =
          w + ((((j : ℤ) : ℝ) * (2 * π) : ℝ)) * I + (2 * π : ℝ) * I := by push_cast; ring
      rw [e, step _ (mem _), ih]
    | pred j ih =>
      have e : w + ((((-(j : ℤ)) : ℤ) : ℝ) * (2 * π) : ℝ) * I =
          w + ((((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * π) : ℝ)) * I + (2 * π : ℝ) * I := by push_cast; ring
      rw [e, step _ (mem _)] at ih
      exact ih
  have hfc : ∀ X : ℝ → ℝ, Continuous X → (∀ t, X t ∈ Ioo 0 m) →
      Continuous fun t : ℝ => (Φ ((X t : ℂ) + t * I)).re := by
    intro X hX hXm
    refine Complex.continuous_re.comp (hcont.comp_continuous ?_ fun t => hline _ (hXm t) t)
    exact (Complex.continuous_ofReal.comp hX).add (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨y1, -, hy1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.2 (by positivity)) (hfc (fun _ => x2) continuous_const fun _ => ⟨hx20, hx2m⟩).continuousOn
  set δ : ℝ := (Φ ((x2 : ℂ) + y1 * I)).re with hδ
  have hδ0 : 0 < δ := hpos _ (hline _ ⟨hx20, hx2m⟩ _)
  have hfar : ∀ t : ℝ, δ ≤ (Φ ((x2 : ℂ) + t * I)).re := by
    intro t
    set j := toIcoDiv Real.two_pi_pos 0 t with hj
    have hs : t - j • (2 * π) ∈ Ico 0 (0 + 2 * π) := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at hs
    have h1 := isMinOn_iff.1 hy1 (t - j • (2 * π)) (Ico_subset_Icc_self hs)
    have e : (x2 : ℂ) + t * I = ((x2 : ℂ) + (t - j • (2 * π) : ℝ) * I) + (j * (2 * π) : ℝ) * I := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [e, hΦper _ j (hline _ ⟨hx20, hx2m⟩ _)]
    exact h1
  -- the near part comes close to it
  obtain ⟨x1, hx1, hx1δ⟩ : ∃ x1 ∈ Ioo 0 x2, (Φ ((x1 : ℂ) + y0 * I)).re < δ := by
    obtain ⟨η, hη, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hre δ hδ0
    set x1 := min (x2 / 2) (η / 2) with hx1
    have h1 : 0 < x1 := lt_min (by linarith) (by linarith)
    have h2 : x1 < x2 := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨x1, ⟨h1, h2⟩, ?_⟩
    have h3 := h (x := (x1 : ℂ) + y0 * I) (hline _ ⟨h1, h2.trans hx2m⟩ y0) (by
      rw [dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg h1.le]
      exact (min_le_right _ _).trans_lt (by linarith))
    rw [Real.dist_eq, sub_zero] at h3
    exact (le_abs_self _).trans_lt h3
  -- the loop
  have hcos : Real.cos r < Real.cos (r / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  set X : ℝ → ℝ := fun t =>
    x2 - (x2 - x1) * Real.smoothTransition ((Real.cos (t - y0) - Real.cos r) / (Real.cos (r / 2) - Real.cos r)) with hX
  have hXcd : ContDiff ℝ 1 X := by
    refine contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp ?_))
    exact ((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _
  have hXmem : ∀ t, X t ∈ Icc x1 x2 := fun t => by
    have a := Real.smoothTransition.nonneg ((Real.cos (t - y0) - Real.cos r) / (Real.cos (r / 2) - Real.cos r))
    have b := Real.smoothTransition.le_one ((Real.cos (t - y0) - Real.cos r) / (Real.cos (r / 2) - Real.cos r))
    have c : 0 ≤ x2 - x1 := by linarith [hx1.2]
    simp only [hX]
    constructor <;> nlinarith
  have hXm : ∀ t, X t ∈ Ioo 0 m := fun t =>
    ⟨hx1.1.trans_le (hXmem t).1, (hXmem t).2.trans_lt hx2m⟩
  have hXy0 : X y0 = x1 := by
    have h : 1 ≤ (Real.cos (y0 - y0) - Real.cos r) / (Real.cos (r / 2) - Real.cos r) := by
      rw [sub_self, Real.cos_zero, le_div_iff₀ (sub_pos.2 hcos), one_mul]
      linarith [Real.cos_le_one (r / 2)]
    simp only [hX, Real.smoothTransition.one_of_one_le h]; ring
  have hXper : Function.Periodic X (2 * π) := fun t => by
    have e : t + 2 * π - y0 = t - y0 + 2 * π := by ring
    simp only [hX, e, Real.cos_add_two_pi]
  set f : ℝ → ℝ := fun t => (Φ ((X t : ℂ) + t * I)).re with hf
  have hfper : Function.Periodic f (2 * π) := fun t => by
    have e : (X (t + 2 * π) : ℂ) + ((t + 2 * π : ℝ) : ℂ) * I =
        ((X t : ℂ) + t * I) + (((1 : ℤ) : ℝ) * (2 * π) : ℝ) * I := by
      rw [hXper t]; push_cast; ring
    simp only [hf]
    rw [e, hΦper _ 1 (hline _ (hXm t) t)]
  obtain ⟨t0, -, ht0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.2 (by positivity)) (hfc X hXcd.continuous hXm).continuousOn
  have hmin : ∀ t, f t0 ≤ f t := fun t => by
    obtain ⟨s, hs, e⟩ := hfper.exists_mem_Ico₀ Real.two_pi_pos t
    rw [e]
    exact isMinOn_iff.1 ht0 s (Ico_subset_Icc_self hs)
  have hwin : Real.cos r < Real.cos (t0 - y0) := by
    by_contra hc
    have h : (Real.cos (t0 - y0) - Real.cos r) / (Real.cos (r / 2) - Real.cos r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) (sub_pos.2 hcos).le
    have e : X t0 = x2 := by simp only [hX, Real.smoothTransition.zero_of_nonpos h]; ring
    have h1 : δ ≤ f t0 := by simp only [hf, e]; exact hfar t0
    have h2 : f t0 ≤ (Φ ((x1 : ℂ) + y0 * I)).re := by
      have h3 := hmin y0
      simpa only [hf, hXy0] using h3
    linarith
  -- the turn at the leftmost point
  have hβ0 : |β ((X t0 : ℂ) + t0 * I) - (k : ℝ) * (2 * π)| < 1 := by
    set j := toIocDiv Real.two_pi_pos (-π) (t0 - y0) with hj
    set s := t0 - y0 - j • (2 * π) with hs
    have hsm : s ∈ Ioc (-π) (-π + 2 * π) := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (-π) (t0 - y0)
    have hsc : Real.cos s = Real.cos (t0 - y0) := by
      rw [hs, zsmul_eq_mul]; exact Real.cos_sub_int_mul_two_pi _ _
    have hsr : |s| < r := by
      by_contra hc
      have h := Real.cos_le_cos_of_nonneg_of_le_pi hr0.le
        (show |s| ≤ π from abs_le.2 ⟨hsm.1.le, by linarith [hsm.2]⟩) (not_lt.1 hc)
      rw [Real.cos_abs, hsc] at h
      linarith
    have e : (X t0 : ℂ) + t0 * I = ((X t0 : ℂ) + (y0 + s : ℝ) * I) + (j * (2 * π) : ℝ) * I := by
      rw [hs, zsmul_eq_mul]; push_cast; ring
    rw [e, hper _ j (hline _ (hXm t0) _), ← Real.dist_eq]
    refine hρβ (hline _ (hXm t0) _) ?_
    rw [dist_eq_norm]
    have e2 : (X t0 : ℂ) + (y0 + s : ℝ) * I - (y0 : ℂ) * I = (X t0 : ℂ) + (s : ℂ) * I := by push_cast; ring
    rw [e2]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (hXm t0).1]
    have a : X t0 ≤ ρ / 4 := (hXmem t0).2.trans (min_le_right _ _)
    have b : r ≤ ρ / 2 := min_le_left _ _
    linarith
  -- the Umlaufsatz
  set γ : ℝ → ℂ := fun y => (X (t0 + y) : ℂ) + (t0 + y : ℝ) * I with hγ
  set γ' : ℝ → ℂ := fun y => ((deriv X (t0 + y) : ℝ) : ℂ) + I with hγ'
  have hγd : ∀ y, HasDerivAt γ (γ' y) y := fun y => by
    have h1 : HasDerivAt (fun y => X (t0 + y)) (deriv X (t0 + y)) y :=
      ((hXcd.differentiable one_ne_zero).differentiableAt.hasDerivAt).comp_const_add t0 y
    have h2 : HasDerivAt (fun y : ℝ => t0 + y) 1 y := (hasDerivAt_id y).const_add t0
    have h3 : HasDerivAt (fun y : ℝ => ((X (t0 + y) : ℝ) : ℂ) + ((t0 + y : ℝ) : ℂ) * I)
        (((deriv X (t0 + y) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I) y :=
      h1.ofReal_comp.add (h2.ofReal_comp.mul_const I)
    rw [Complex.ofReal_one, one_mul] at h3
    exact h3
  have hloop : Loop (Ioo 0 m) γ γ' := by
    refine ⟨fun y => hline _ (hXm _) _, hγd, ?_, ?_, ?_, fun y h => ?_⟩
    · exact (Complex.continuous_ofReal.comp ((hXcd.continuous_deriv le_rfl).comp
        (continuous_const.add continuous_id))).add continuous_const
    · show (X (t0 + 2 * π) : ℂ) + ((t0 + 2 * π : ℝ) : ℂ) * I =
        (X (t0 + 0) : ℂ) + ((t0 + 0 : ℝ) : ℂ) * I + ((2 * π : ℝ) : ℂ) * I
      rw [hXper t0, add_zero]; push_cast; ring
    · intro a b h
      have h' := congrArg Complex.im h
      simpa [hγ] using h'
    · have h' := congrArg Complex.im h
      simp [hγ'] at h'
  have him : ∀ y, 0 < (γ' y).im := fun y => by simp [hγ']
  obtain ⟨A, hAc, hA0, hAarg, hAend⟩ := upright_graph S hx0 hβ hloop him
  have hcosA : ∀ h ∈ Icc (0 : ℝ) (2 * π), 0 ≤ Real.cos (A h) := by
    have hpos' : ∀ h ∈ Ioc (0 : ℝ) (2 * π), 0 ≤ Real.cos (A h) := by
      intro h hh
      have hA := hAarg h (Ioc_subset_Icc_self hh)
      have hc : ∀ y, HasDerivAt (fun u => Φ (γ u)) (Φ' (γ y) * γ' y) y := fun y =>
        (S.deriv _ (hloop.mem y)).comp y (hγd y)
      have hcc : Continuous fun y => Φ' (γ y) * γ' y :=
        (S.cont.comp_continuous (continuous_iff_continuousAt.2 fun y => (hγd y).continuousAt) hloop.mem).mul
          hloop.cont
      have e := mul_sec hc hcc h
      have hge : 0 ≤ ((h : ℂ) * sec (fun y => Φ' (γ y) * γ' y) h).re := by
        rw [e, Complex.sub_re]
        have e0 : (Φ (γ 0)).re = f t0 := by simp only [hγ, hf, add_zero]
        have eh : (Φ (γ h)).re = f (t0 + h) := by simp only [hγ, hf]
        rw [e0, eh]
        linarith [hmin (t0 + h)]
      rw [Complex.re_ofReal_mul] at hge
      have hre' : 0 ≤ (sec (fun y => Φ' (γ y) * γ' y) h).re := nonneg_of_mul_nonneg_right hge hh.1
      rw [hA.2] at hre'
      have e1 : ∀ a : ℝ, (cis a).re = Real.cos a := fun a => by
        simp [IGBlueprint.cis, Complex.exp_ofReal_mul_I_re]
      rw [Complex.re_ofReal_mul, e1] at hre'
      exact nonneg_of_mul_nonneg_right hre' (norm_pos_iff.2 hA.1)
    intro h hh
    have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
    have hcl : closure (Ioc (0 : ℝ) (2 * π)) = Icc 0 (2 * π) := closure_Ioc h2π.ne
    exact le_on_closure (f := fun _ => (0 : ℝ)) (g := fun h => Real.cos (A h)) hpos' continuousOn_const
      (by rw [hcl]; exact Real.continuous_cos.comp_continuousOn hAc) (by rw [hcl]; exact hh)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * π) := ⟨le_rfl, by positivity⟩
  have h2I : (2 * π : ℝ) ∈ Icc (0 : ℝ) (2 * π) := ⟨by positivity, le_rfl⟩
  have hA0r : A 0 ∈ Icc (-(π / 2)) (π / 2) := by
    constructor
    · by_contra hc
      rw [not_le] at hc
      rcases lt_or_ge (-π - π / 2) (A 0) with h | h
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := -A 0) (by linarith) (by linarith)
        rw [Real.cos_neg] at this
        linarith [hcosA 0 h0I]
      · have hv : -π ∈ Icc (A 0) (A (2 * π)) := ⟨by linarith, by rw [hAend]; linarith⟩
        obtain ⟨u, hu, e⟩ := intermediate_value_Icc h2I.1 hAc hv
        have h1 := hcosA u hu
        rw [e, Real.cos_neg, Real.cos_pi] at h1
        linarith
    · by_contra hc
      rw [not_le] at hc
      rcases lt_or_ge (A 0) (π + π / 2) with h | h
      · have := Real.cos_neg_of_pi_div_two_lt_of_lt hc h
        linarith [hcosA 0 h0I]
      · have hv : π ∈ Icc (A (2 * π)) (A 0) := ⟨by rw [hAend]; linarith, by linarith⟩
        obtain ⟨u, hu, e⟩ := intermediate_value_Icc' h2I.1 hAc hv
        have h1 := hcosA u hu
        rw [e, Real.cos_pi] at h1
        linarith
  have harg : (γ' 0).arg ∈ Ioo 0 π := by
    have h1 := him 0
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun e => ?_, Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')⟩
    have := (Complex.arg_eq_zero_iff.1 e.symm).2
    linarith
  have eγ0 : γ 0 = (X t0 : ℂ) + t0 * I := by simp only [hγ, add_zero]
  rw [hA0, eγ0] at hA0r
  have h := abs_lt.1 hβ0
  have hk1 : (k : ℝ) < 1 := by
    by_contra hc
    have hc' : 2 * π ≤ (k : ℝ) * (2 * π) := le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 hc)
    linarith [hA0r.2, harg.1, h.1]
  have hk2 : (-1 : ℝ) < k := by
    by_contra hc
    have hc' : (k : ℝ) * (2 * π) ≤ (-1) * (2 * π) :=
      mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
    linarith [hA0r.1, harg.2, h.2]
  have a : k < 1 := by exact_mod_cast hk1
  have b : -1 < k := by exact_mod_cast hk2
  omega

end IGBlueprint.StartTurn

