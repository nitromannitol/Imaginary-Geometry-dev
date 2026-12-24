import InteractingSLE.Spec.Sec2.MartingaleFinalFlow

/-!
# Node 72.7, `GridP`: the limit of the left gaps

If all points `y > 0` are alive up to `τ`, then the gaps do not all go to `0` as `y → 0`: at some rational time close to `τ`
they are bounded below, uniformly in `y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open InteractingSLE.MartChar.RealFlow
open scoped ENNReal

namespace IGBlueprint.Lib.N72_7Fin.Ksi.Kgr

variable {v : ℝ → ℝ} {τ : ℝ}

theorem cflow_le (hv : Continuous v) {y y' t s : ℝ} (h : Alive v y t) (hyy : y ≤ y') (ht : 0 ≤ t) (hs : s ∈ Icc 0 t) : cflow v y s ≤ cflow v y' s := by
  rcases hyy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (cflow_lt_and_sub_le hv h hlt ht hs).1.le

/-- At some time the gaps are bounded below. -/
theorem exists_low (hv : Continuous v) (hτ : 0 < τ) (h : ∀ y > 0, Alive v y τ) : ∃ r ∈ Ioo 0 τ, ∃ η > 0, ∀ y > 0, η ≤ cflow v y r := by
  by_contra hcon
  push Not at hcon
  set F : ℕ → ℝ → ℝ≥0∞ := fun n r => ENNReal.ofReal (2 / cflow v (1 / ((n : ℝ) + 1)) r)
  have hy : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hti : τ ∈ Icc 0 τ := ⟨hτ.le, le_rfl⟩
  have hc : ∀ n : ℕ, ContinuousOn (fun r => 2 / cflow v (1 / ((n : ℝ) + 1)) r) (Icc 0 τ) := fun n => (h _ (hy n)).continuousOn_inv hv
  have h1 : ∀ n, ∫⁻ r in Ioo 0 τ, F n r ≤ ENNReal.ofReal (gImg v 1 τ) := by
    intro n
    have hi : IntegrableOn (fun r => 2 / cflow v (1 / ((n : ℝ) + 1)) r) (Ioc 0 τ) := (hc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (lintegral_mono_set Ioo_subset_Ioc_self).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr =>
      (div_pos two_pos ((h _ (hy n)).cflow_pos hv ⟨hr.1.le, hr.2⟩)).le)), ← intervalIntegral.integral_of_le hτ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 := (h _ (hy n)).gImg_eq hv hti
    have e2 := cflow_le hv (h _ (hy n)) (y' := 1) (by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]) hτ.le hti
    unfold gImg at e1 ⊢
    linarith [hy n]
  have h2 : ∀ r ∈ Ioo 0 τ, liminf (fun n => F n r) atTop = ∞ := by
    intro r hr
    refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal_nhds_top.2 (tendsto_atTop.2 fun A => ?_))
    obtain ⟨y, hy0, hyA⟩ := hcon r hr (2 / (|A| + 1)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hy0
    filter_upwards [eventually_ge_atTop N] with n hn
    have e1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hrI : r ∈ Icc 0 τ := ⟨hr.1.le, hr.2.le⟩
    have e2 := (cflow_le hv (h _ (hy n)) (e1.trans hN.le) hτ.le hrI).trans hyA.le
    have e3 := (h _ (hy n)).cflow_pos hv hrI
    rw [le_div_iff₀ (by positivity)] at e2
    rw [le_div_iff₀ e3]
    nlinarith [le_abs_self A]
  have h3 := lintegral_liminf_le' (μ := volume.restrict (Ioo 0 τ)) (f := F) (u := atTop) fun n =>
    (((hc n).mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo).ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Ioo h2] at h3
  have h4 : liminf (fun n => ∫⁻ r in Ioo 0 τ, F n r) atTop ≤ ENNReal.ofReal (gImg v 1 τ) :=
    liminf_le_of_frequently_le' (Frequently.of_forall h1)
  have h5 := (h3.trans h4).trans_lt ENNReal.ofReal_lt_top
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.top_mul (ENNReal.ofReal_pos.2 hτ).ne'] at h5
  exact lt_irrefl _ h5

/-- **A uniform bound at a rational time.** -/
theorem exists_low_rat (hv : Continuous v) (hτ : 0 < τ) (h : ∀ y > 0, Alive v y τ) (s : ℝ) :
    ∃ q : ℚ, (q : ℝ) - s ∈ Ioo 0 τ ∧ ∃ η > 0, ∀ y > 0, η ≤ cflow v y (q - s) := by
  obtain ⟨r, hr, η, hη, h1⟩ := exists_low hv hτ h
  obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 (hv.continuousAt (x := r)) (η / 2) (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s + r < s + min (r + d) τ by linarith [lt_min (show r < r + d by linarith) hr.2])
  have k1 : (q : ℝ) - s < r + d := by linarith [min_le_left (r + d) τ]
  have k2 : (q : ℝ) - s < τ := by linarith [min_le_right (r + d) τ]
  have k3 : r < (q : ℝ) - s := by linarith
  refine ⟨q, ⟨hr.1.trans k3, k2⟩, η / 2, by linarith, fun y hy => ?_⟩
  have e1 := (h y hy).gImg_mono hv hr.1.le k3.le k2.le
  have e2 := hd' (x := (q : ℝ) - s) (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq] at e2
  have e3 := (abs_lt.1 e2).2
  have e4 := h1 y hy
  unfold gImg at e1
  linarith

end IGBlueprint.Lib.N72_7Fin.Ksi.Kgr
