import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N76_1FinTransport
import LQGMetric.Papers.CONF.S3D112M2
import MoT.S03A2Def

/-!
# 13.W, part B: the place at which a length is one; the length of a bank with a radial path

* `tendsto_root`: if the lengths converge, the tails at the root being small, the place where the length is one converges.
* `bank_weyl`: on one event for all paths, the bank length of `radField γ f Y` has the density `e^{(γ/2) f(log r)}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13W

open MoT.Anc

/-! ## The place at which the length is one -/

theorem tendsto_root {m : ℕ → Measure ℝ} {m₀ : Measure ℝ} {a : ℕ → ℝ} {a₀ : ℝ} (ha : ∀ n, 0 < a n ∧ m n (Ioc 0 (a n)) = 1)
    (h0 : 0 < a₀ ∧ m₀ (Ioc 0 a₀) = 1) (h1 : ∀ r, 0 < r → m₀ (Ioc 0 r) = 1 → r = a₀) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {t : ℕ → ℝ≥0∞} (ht : Tendsto t atTop (𝓝 0)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (tail : ∀ n, m n (Ioc 0 (Real.exp (-(N n : ℝ)))) ≤ t n)
    (up : ∀ n r, r ≤ Real.exp (N n) → m n (Ioc (Real.exp (-(N n : ℝ))) r) ≤ ENNReal.ofReal (Real.exp (e n)) * m₀ (Ioc 0 r))
    (lo : ∀ n r, r ≤ Real.exp (N n) → ENNReal.ofReal (Real.exp (-e n)) * m₀ (Ioc (Real.exp (-(N n : ℝ))) r) ≤ m n (Ioc 0 r)) :
    Tendsto a atTop (𝓝 a₀) := by
  have hr : ∀ r : ℝ, ∀ᶠ n in atTop, r ≤ Real.exp (N n) := fun r =>
    ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).eventually_ge_atTop r)
  have hexp : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 0) → Tendsto (fun n => ENNReal.ofReal (Real.exp (f n))) atTop (𝓝 1) := fun {f} hf => by
    have := (ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto 0 |>.comp hf
    simpa [Function.comp_def] using this
  refine tendsto_order.2 ⟨fun r hra => ?_, fun r hra => ?_⟩
  · rcases le_or_gt r 0 with h | h
    · exact Eventually.of_forall fun n => h.trans_lt (ha n).1
    have h2 : m₀ (Ioc 0 r) < 1 := lt_of_le_of_ne (h0.2 ▸ measure_mono (Ioc_subset_Ioc_right hra.le)) fun h' => hra.ne (h1 r h h')
    have h3 : Tendsto (fun n => t n + ENNReal.ofReal (Real.exp (e n)) * m₀ (Ioc 0 r)) atTop (𝓝 (0 + 1 * m₀ (Ioc 0 r))) :=
      ht.add (ENNReal.Tendsto.mul_const (hexp he) (Or.inl one_ne_zero))
    rw [zero_add, one_mul] at h3
    filter_upwards [h3.eventually_lt_const h2, hr r] with n h4 h5
    by_contra h6
    have h7 : (1 : ℝ≥0∞) ≤ m n (Ioc 0 r) := (ha n).2 ▸ measure_mono (Ioc_subset_Ioc_right (not_lt.1 h6))
    refine absurd (h7.trans ?_) (not_le.2 h4)
    refine (measure_mono (fun x hx => ?_)).trans ((measure_union_le _ _).trans (add_le_add (tail n) (up n r h5)))
    rcases le_or_gt x (Real.exp (-(N n : ℝ))) with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2⟩
  · have hr0 : 0 < r := h0.1.trans hra
    have h2 : 1 < m₀ (Ioc 0 r) := lt_of_le_of_ne (h0.2 ▸ measure_mono (Ioc_subset_Ioc_right hra.le)) fun h' => hra.ne' (h1 r hr0 h'.symm)
    have hU : (⋃ M : ℕ, Ioc (Real.exp (-(M : ℝ))) r) = Ioc 0 r := by
      ext x
      simp only [mem_iUnion, mem_Ioc]
      refine ⟨fun ⟨M, h, h'⟩ => ⟨(Real.exp_pos _).trans h, h'⟩, fun ⟨h, h'⟩ => ?_⟩
      obtain ⟨M, hM⟩ := exists_nat_gt (-Real.log x)
      exact ⟨M, (Real.lt_log_iff_exp_lt h).1 (by linarith), h'⟩
    have hm : Monotone fun M : ℕ => Ioc (Real.exp (-(M : ℝ))) r := fun i j hij =>
      Ioc_subset_Ioc_left (Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hij)))
    have h3 := tendsto_measure_iUnion_atTop (μ := m₀) hm
    rw [hU] at h3
    obtain ⟨M, hM⟩ := (h3.eventually_const_lt h2).exists
    have h4 : Tendsto (fun n => ENNReal.ofReal (Real.exp (-e n)) * m₀ (Ioc (Real.exp (-(M : ℝ))) r)) atTop
        (𝓝 (1 * m₀ (Ioc (Real.exp (-(M : ℝ))) r))) :=
      ENNReal.Tendsto.mul_const (hexp (by simpa using he.neg)) (Or.inl one_ne_zero)
    rw [one_mul] at h4
    filter_upwards [h4.eventually_const_lt hM, hr r, hN.eventually_ge_atTop M] with n h5 h6 h7
    by_contra h8
    have h9 : m n (Ioc 0 r) ≤ 1 := (ha n).2 ▸ measure_mono (Ioc_subset_Ioc_right (not_lt.1 h8))
    exact absurd h5 (not_lt.2 (((mul_le_mul_right (measure_mono (hm h7)) _).trans (lo n r h6)).trans h9))

/-! ## The length of a bank with a radial path -/

variable {γ : ℝ}

theorem flat0 : FlatEdge hWin {0}ᶜ := ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem ne0 {z : ℂ} (hz : z ∈ points hWin ∪ onLine {0}ᶜ) : z ≠ 0 := by
  rintro rfl
  rcases hz with h | ⟨t, ht, h⟩
  · have h' : 0 < (0 : ℂ).im := h
    simp at h'
  · exact ht (Complex.ofReal_eq_zero.1 h)

theorem cont_rad (f : C(ℝ, ℝ)) : ContinuousOn (fun z : ℂ => f (Real.log ‖z‖)) (points hWin ∪ onLine {0}ᶜ) :=
  f.continuous.comp_continuousOn (ContinuousOn.log continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 (ne0 hz))

/-- **On one event for all paths at once** (`S03A2.edge_class` for the lateral field): the bank length with the radial path `f`. -/
theorem bank_weyl {Y : HField} (H : S03A2.EdgeWeyl γ {0}ᶜ Y) (s : Side) (f : C(ℝ, ℝ)) :
    bankLen γ (radField γ f Y) s =
      (bankLen γ (latField γ Y) s).withDensity fun r => ENNReal.ofReal (Real.exp (γ / 2 * f (Real.log r))) := by
  have hlog : ContinuousOn (fun z : ℂ => Q γ * Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) :=
    continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 (ne0 hz))
  have h0 : qLen γ (latField γ Y) = (edgeLen γ {0}ᶜ Y).withDensity fun x : ℝ =>
      ENNReal.ofReal (Real.exp (γ / 2 * (0 - Q γ * Real.log ‖(x : ℂ)‖))) := by
    unfold qLen; rw [← edgeLen_half]; exact H.weyl _ (continuousOn_const.sub hlog)
  have h1 : qLen γ (radField γ f Y) = (edgeLen γ {0}ᶜ Y).withDensity fun x : ℝ =>
      ENNReal.ofReal (Real.exp (γ / 2 * (f (Real.log ‖(x : ℂ)‖) - Q γ * Real.log ‖(x : ℂ)‖))) := by
    unfold qLen; rw [← edgeLen_half]; exact H.weyl _ ((cont_rad f).sub hlog)
  have ml : Measurable fun x : ℝ => Real.log ‖(x : ℂ)‖ := Real.measurable_log.comp (measurable_norm.comp Complex.measurable_ofReal)
  have m0 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * (0 - Q γ * Real.log ‖(x : ℂ)‖))) :=
    ((measurable_const.sub (ml.const_mul _)).const_mul _).exp.ennreal_ofReal
  have m1 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * f (Real.log ‖(x : ℂ)‖))) :=
    ((f.continuous.measurable.comp ml).const_mul _).exp.ennreal_ofReal
  have h2 : qLen γ (radField γ f Y) =
      (qLen γ (latField γ Y)).withDensity fun x : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * f (Real.log ‖(x : ℂ)‖))) := by
    rw [h1, h0, ← withDensity_mul _ m0 m1]
    congr 1; funext x
    show _ = ENNReal.ofReal _ * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  have hg : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (γ / 2 * f (Real.log r))) :=
    ((f.continuous.measurable.comp Real.measurable_log).const_mul _).exp.ennreal_ofReal
  unfold bankLen
  rw [h2, ← restrict_withDensity measurableSet_Ioi]
  congr 1
  ext B hB
  rw [Measure.map_apply hm hB, withDensity_apply _ (hm hB), withDensity_apply _ hB, setLIntegral_map hB hg hm]
  refine lintegral_congr fun x => ?_
  have : Real.log ‖(x : ℂ)‖ = Real.log (s.sign * x) := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    cases s
    · show _ = Real.log (-1 * x); rw [neg_one_mul, Real.log_neg_eq_log]
    · show _ = Real.log (1 * x); rw [one_mul]
  rw [this]

end MoT.S13W
