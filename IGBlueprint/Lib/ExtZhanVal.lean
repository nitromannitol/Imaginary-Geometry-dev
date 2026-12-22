import IGBlueprint.Lib.ExtZhanMom
import IGBlueprint.Lib.ExtZhanGood

/-! # The expectation of `exp (-Λ)`: smoothness and bounds -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal
open QuantumZipper

namespace IGBlueprint.Lib.ExtZhan

section Path

variable {W : ℝ → ℝ} {ι : Type} [Fintype ι]

/-- Pathwise bound of the value. -/
theorem one_sub_dom (h : Alive W) (hT : Tame W) {a b : ι} {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    {x : ι → ℝ} (hx : x ∈ Cfg a b) {η M : ℝ} (hη : 0 < η) (hM : M ≤ m a b) :
    ENNReal.ofReal (1 - Real.exp (-Lam W m x)) ≤
      ENNReal.ofReal (2 * wt m * c2 0 / (4 * η) + 1) * ZZ W (x a) (x b) M η 2 := by
  have hd : 0 < x b - x a := by linarith [hx.2.1]
  have hw := wt_nonneg m
  have hc := c2_nonneg 0
  have hc0 : 0 < 2 * wt m * c2 0 / (4 * η) + 1 := by positivity
  by_cases h2 : ZZ W (x a) (x b) M η 2 = ⊤
  · rw [h2, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne']; exact le_top
  rw [← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_mul hc0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  set z := (ZZ W (x a) (x b) M η 2).toReal with hz
  have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
  obtain ⟨S, η', hb⟩ := Bnd.of_tame hT hx.1 hx.2.1
  set R : ℝ → ℝ := fun s => lamR m (Xv W x s) with hR
  have hRc : ContinuousOn R (Ici 0) := h.contOn_comp (Cfg.pos hx) (contOn_lamR m)
  have hac : ContinuousOn (acc W x (lamR m)) (Ici 0) := h.contOn_acc (Cfg.pos hx) (contOn_lamR m)
  have hpt : ∀ s : ℝ, 0 ≤ s → Real.exp (-acc W x (lamR m) s) * R s ≤
      2 * wt m * c2 0 * z * (Real.exp (-(2 * η * In W (x a) s)) * (1 / X W (x a) s ^ 2)) := by
    intro s hs
    have h1 := h.lamT_bound m hx.1 hx.2.1 (fun i => (Cfg.le hx i).1) (fun i => (Cfg.le hx i).2) hs
      (A := S * (1 + 1 / (2 * η'))) (by have := hb.hS; have := hb.hη; positivity)
      (fun i => h.ctl_of_bound hx.1 hb.hS.le hb.hη hb.bd (Cfg.le hx i).1 (Cfg.le hx i).2 s)
      le_rfl 0
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h1
    have h2' : R s ≤ _ := (le_of_eq (by simp only [hR, lamT, max_eq_left hs])).trans
      ((le_abs_self _).trans h1)
    have h3 : ENNReal.ofReal (Zm W (x a) (x b) M (2 : ℕ) ((2 : ℕ) * η) s) ≤ ZZ W (x a) (x b) M η 2 :=
      le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (Zm W (x a) (x b) M (2 : ℕ) ((2 : ℕ) * η) t)) ⟨s, hs⟩
    have h4 := (ENNReal.ofReal_le_iff_le_toReal h2).1 h3
    rw [h.Zm_eq hx.1 hx.2.1 M η 2 hs, ← hz] at h4
    have hXp := h.X_pos hx.1 hs
    have h5 : Real.exp (-acc W x (lamR m) s) ≤ Real.exp (-(M * L2 W (x a) (x b) s)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      refine (mul_le_mul_of_nonneg_right hM ?_).trans (L2_le_acc h hm hx hs)
      unfold L2; exact intervalIntegral.integral_nonneg hs fun _ _ => by positivity
    have e : Real.exp (-(2 * η * In W (x a) s)) * Real.exp (η * In W (x a) s) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
    calc Real.exp (-acc W x (lamR m) s) * R s
        ≤ Real.exp (-(M * L2 W (x a) (x b) s)) * (2 * wt m * c2 0 *
          ((x b - x a) * (D W (x b) s / X W (x a) s) * (1 / X W (x a) s)) ^ 2) :=
          mul_le_mul h5 h2' (lamR_nonneg hm _) (Real.exp_pos _).le
      _ = 2 * wt m * c2 0 * (Real.exp (-(M * L2 W (x a) (x b) s)) *
          ((x b - x a) * (D W (x b) s / X W (x a) s * Real.exp (η * In W (x a) s))) ^ 2) *
          (Real.exp (-(2 * η * In W (x a) s)) * (1 / X W (x a) s ^ 2)) := by
          linear_combination (-(Real.exp (-(M * L2 W (x a) (x b) s)) * (2 * wt m * c2 0 *
          ((x b - x a) * (D W (x b) s / X W (x a) s) * (1 / X W (x a) s)) ^ 2))) * e
      _ ≤ _ := by gcongr
  have hbound : ∀ T : ℝ, 0 ≤ T → 1 - Real.exp (-acc W x (lamR m) T) ≤ 2 * wt m * c2 0 / (4 * η) * z := by
    intro T hT0
    have hcE : ContinuousOn (fun s => Real.exp (-acc W x (lamR m) s) * R s) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn hac.neg).mul hRc
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT0
      (f := fun s => -Real.exp (-acc W x (lamR m) s))
      (f' := fun s => Real.exp (-acc W x (lamR m) s) * R s)
      ((Real.continuous_exp.comp_continuousOn hac.neg).neg.mono Icc_subset_Ici_self)
      (fun s hs => by
        have h2 : HasDerivAt (acc W x (lamR m)) (R s) s :=
          intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_Ici hRc le_rfl hs.1.le)
            ((hRc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi _ hs.1)
            (hRc.continuousAt (Ici_mem_nhds hs.1))
        exact h2.neg.exp.neg.congr_deriv (by simp only [Pi.neg_apply]; ring))
      (intervalIntegrable_of_Ici hcE le_rfl hT0)
    have h0 : acc W x (lamR m) 0 = 0 := by simp [acc]
    have hcI : ContinuousOn (fun s => Real.exp (-(2 * η * In W (x a) s)) * (1 / X W (x a) s ^ 2)) (Ici 0) :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (h.contOn_In hx.1)).neg).mul
        (h.contOn_div hx.1 1 2)
    have h2 := intervalIntegral.integral_mono_on hT0 (intervalIntegrable_of_Ici hcE le_rfl hT0)
      (intervalIntegrable_of_Ici (continuousOn_const.mul hcI) le_rfl hT0) fun s hs => hpt s hs.1
    simp only [Pi.mul_apply] at h2
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 := h.integral_exp_In hx.1 (η := 2 * η) (by positivity) hT0
    rw [h1, h0] at h2
    calc 1 - Real.exp (-acc W x (lamR m) T) = _ := by simp; ring
      _ ≤ _ := h2
      _ ≤ 2 * wt m * c2 0 * z * (1 / (2 * (2 * η))) := by gcongr
      _ = _ := by ring
  have hlim : Tendsto (fun T => 1 - Real.exp (-acc W x (lamR m) T)) atTop (𝓝 (1 - Real.exp (-Lam W m x))) :=
    tendsto_const_nhds.sub ((Real.continuous_exp.tendsto _).comp (tendsto_acc h hT m hx).neg)
  have h6 := le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 0] with T hT0 using hbound T hT0)
  linarith

end Path

variable {κ : ℝ} {ι : Type} [Fintype ι]

/-- The bound in terms of the ratio and the relative gap. -/
def rb (β : ℝ) (J : ℕ) (u v : ℝ) : ℝ := (v / u) ^ J * ((v - u) / v) ^ β

theorem rb_nonneg {β : ℝ} {J : ℕ} {u v : ℝ} (hu : 0 < u) (huv : u < v) : 0 ≤ rb β J u v := by
  have : 0 < v - u := by linarith
  have := hu.trans huv
  unfold rb; positivity

/-- **Moments of the maximal functionals.** -/
theorem moments (hκ : 0 < κ) (hκ4 : κ < 4) (J : ℕ) (hJ : 2 ≤ J) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ η : ℝ, 0 < η ∧ ∃ β : ℝ, 1 < β ∧ β < 2 ∧ β < 8 / κ - 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*}
      {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ},
      Frame κ P 𝓕 B → ∀ {u v : ℝ}, 0 < u → u < v →
      ∫⁻ ω, (ZZ (drive κ B ω) u v M η 2 + ZZ (drive κ B ω) u v M η J) ∂P ≤
        ENNReal.ofReal (C * rb β J u v) := by
  have h8 : 1 < 8 / κ - 1 := by rw [lt_sub_iff_add_lt, lt_div_iff₀ hκ]; linarith
  obtain ⟨β, hβ1, hβ2⟩ := exists_between (lt_min h8 one_lt_two)
  have hβb := hβ2.trans_le (min_le_left _ _)
  have hβt := hβ2.trans_le (min_le_right _ _)
  have hJr : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hβ0 : 0 < β := by linarith
  obtain ⟨M1, hM1, η1, hη1, C1, hC1, H1⟩ := master hκ (j := ((2 : ℕ) : ℝ)) hβ0 hβb (by push_cast; exact hβt.le)
  obtain ⟨M2, hM2, η2, hη2, C2, hC2, H2⟩ := master hκ (j := (J : ℝ)) hβ0 hβb (by linarith)
  refine ⟨max M1 M2, le_max_of_le_left hM1, min (η1 / 2) (η2 / J), by positivity, β, hβ1, hβt, hβb, C1 + C2,
    by positivity, fun {Ω mΩ P 𝓕 B} fr {u v} hu huv => ?_⟩
  set M := max M1 M2
  set η := min (η1 / 2) (η2 / J) with hη
  have hv := hu.trans huv
  have hd : 0 < v - u := by linarith
  have mono : ∀ (j : ℕ) (η' : ℝ), j * η ≤ η' → ∀ ω, ZZ (drive κ B ω) u v M η j ≤
      supr (fun t ω => Zm (drive κ B ω) u v M j η' t) ω := by
    intro j η' hj ω
    refine iSup_mono fun t => ENNReal.ofReal_le_ofReal ?_
    have := (fr.alive ω).In_nonneg hu t.coe_nonneg
    exact Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hj this))
  have m1 := fun ω => mono 2 η1 (by
    have : η ≤ η1 / 2 := min_le_left _ _
    push_cast; linarith) ω
  have m2 := fun ω => mono J η2 (by
    have : η ≤ η2 / J := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith) ω
  have me : ∀ (j η' : ℝ), Measurable (supr (fun t ω => Zm (drive κ B ω) u v M j η' t)) := fun j η' =>
    measurable_supr (fun t => ((fr.Zm_props hu hv M j η').1 t).mono (𝓕.le t) le_rfl)
      (fr.Zm_props hu hv M j η').2
  refine (lintegral_mono fun ω => add_le_add (m1 ω) (m2 ω)).trans ?_
  rw [lintegral_add_left (me _ _)]
  have b1 := H1 M (le_max_left _ _) fr hu huv
  have b2 := H2 M (le_max_right _ _) fr hu huv
  refine (add_le_add b1 b2).trans ?_
  have r1 : 1 ≤ v / u := (one_le_div hu).2 huv.le
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_natCast, Real.rpow_natCast, add_mul, rb]
  have : (v / u) ^ 2 ≤ (v / u) ^ J := pow_le_pow_right₀ r1 hJ
  gcongr

end IGBlueprint.Lib.ExtZhan
