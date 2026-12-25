import MoT.S03A1BE
import MoT.S03F1C
import MoT.S03A1BDef

/-!
# A1b, part F: the kernels `-log|z-w| - σ log|z-w̄| + g`

`lk σ g` is `bulkKer g` for `σ = 0` and `edgeKer g` for `σ = 1`. `g` need not be symmetric: the law of the field sees only the
symmetric part of `g` on `U` (`sy U g`, `isGauss_sy`). `pair_prof`: the covariance of two profiles at the scale `e^{-s}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

def lk (σ : ℝ) (g : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ := -Real.log ‖z - w‖ - σ * Real.log ‖z - star w‖ + g z w

theorem lk_zero (g : ℂ → ℂ → ℝ) : lk 0 g = bulkKer g := by funext z w; simp [lk, bulkKer]
theorem lk_one (g : ℂ → ℂ → ℝ) : lk 1 g = edgeKer g := by funext z w; simp [lk, edgeKer, kerH]

open Classical in
/-- The symmetric part of `g` on `U`. -/
def sy (U : Window) (g : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ :=
  if z ∈ points U ∧ w ∈ points U then (g z w + g w z) / 2 else 0

variable {U : Window} {g : ℂ → ℂ → ℝ} {σ : ℝ}

theorem sy_symm (z w : ℂ) : sy U g z w = sy U g w z := by
  classical
  unfold sy; rw [add_comm (g z w)]; simp only [and_comm (a := z ∈ points U)]

theorem isOpen_points (U : Window) : IsOpen (points U) := U.2

theorem LipOn2.bdd {A K : Set ℂ} (hg : LipOn2 g A) (hK : IsCompact K) (hKA : K ⊆ A) :
    ∃ M, 0 ≤ M ∧ ∀ z ∈ K, ∀ w ∈ K, |g z w| ≤ M := by
  obtain ⟨L, hL⟩ := hg K hKA hK
  rcases K.eq_empty_or_nonempty with h | ⟨z₀, h₀⟩
  · exact ⟨0, le_rfl, by simp [h]⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z₀
  refine ⟨|g z₀ z₀| + |L| * (2 * |R|), by positivity, fun z hz w hw => ?_⟩
  have h1 := hL z hz z₀ h₀ w hw z₀ h₀
  have h2 : ‖z - z₀‖ ≤ |R| := (mem_closedBall_iff_norm.1 (hR hz)).trans (le_abs_self _)
  have h3 : ‖w - z₀‖ ≤ |R| := (mem_closedBall_iff_norm.1 (hR hw)).trans (le_abs_self _)
  have h4 : L * (‖z - z₀‖ + ‖w - z₀‖) ≤ |L| * (2 * |R|) :=
    mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
  have h5 := abs_sub_abs_le_abs_sub (g z w) (g z₀ z₀)
  linarith

theorem LipOn2.cont (hg : LipOn2 g (points U)) :
    ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (points U ×ˢ points U) := by
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (isOpen_points U) z hz
  obtain ⟨r', hr', h2⟩ := Metric.isOpen_iff.1 (isOpen_points U) w hw
  have hc : IsCompact (Metric.closedBall z (r / 2) ∪ Metric.closedBall w (r' / 2)) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  obtain ⟨L, hL⟩ := hg _ (union_subset ((Metric.closedBall_subset_ball (by linarith)).trans h1)
    ((Metric.closedBall_subset_ball (by linarith)).trans h2)) hc
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have h3 : Tendsto (fun p : ℂ × ℂ => L * (‖p.1 - z‖ + ‖p.2 - w‖)) (𝓝 (z, w)) (𝓝 0) := by
    have : Continuous fun p : ℂ × ℂ => L * (‖p.1 - z‖ + ‖p.2 - w‖) := by fun_prop
    simpa using this.tendsto (z, w)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
  have h4 : ∀ᶠ p : ℂ × ℂ in 𝓝 (z, w), p.1 ∈ Metric.closedBall z (r / 2) ∧ p.2 ∈ Metric.closedBall w (r' / 2) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds z (by linarith)) (Metric.closedBall_mem_nhds w (by linarith))
  filter_upwards [h4] with p hp
  rw [Real.dist_eq]
  exact hL _ (Or.inl hp.1) _ (Or.inl (Metric.mem_closedBall_self (by linarith))) _ (Or.inr hp.2) _
    (Or.inr (Metric.mem_closedBall_self (by linarith)))

open Classical in
/-- `f` on `U × U`, zero elsewhere. -/
def tr (U : Window) (f : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ := if z ∈ points U ∧ w ∈ points U then f z w else 0

def Cts (U : Window) (f : ℂ → ℂ → ℝ) : Prop := ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) (points U ×ˢ points U)

theorem measurable_tr {f : ℂ → ℂ → ℝ} (hf : Cts U f) : Measurable fun p : ℂ × ℂ => tr U f p.1 p.2 := by
  classical
  have hS : MeasurableSet (points U ×ˢ points U : Set (ℂ × ℂ)) :=
    ((isOpen_points U).prod (isOpen_points U)).measurableSet
  have h := hf.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const hS
  have e : (fun p : ℂ × ℂ => tr U f p.1 p.2) = (points U ×ˢ points U).piecewise (fun p => f p.1 p.2) fun _ => 0 := by
    funext p; simp only [tr, piecewise, mem_prod]
  rw [e]; exact h

theorem int_tr {f : ℂ → ℂ → ℝ} (hf : Cts U f) (φ ψ : Test U) :
    Integrable (fun p : ℂ × ℂ => tr U f p.1 p.2 * φ p.1 * ψ p.2) (volume.prod volume) := by
  have hc : IsCompact (tsupport φ ×ˢ tsupport ψ) := φ.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hf.mono (prod_mono φ.tsupport_subset ψ.tsupport_subset))
  obtain ⟨A, hA0, hA⟩ := exists_bdd φ
  obtain ⟨B, hB0, hB⟩ := exists_bdd ψ
  have hi : IntegrableOn (fun _ : ℂ × ℂ => M * A * B) (tsupport φ ×ˢ tsupport ψ) (volume.prod volume) :=
    integrableOn_const hc.measure_lt_top.ne
  refine (hi.integrable_indicator hc.isClosed.measurableSet).mono'
    (((measurable_tr hf).mul (φ.continuous.measurable.comp measurable_fst)).mul
      (ψ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ tsupport φ ×ˢ tsupport ψ
  · rw [indicator_of_mem hp, norm_mul, norm_mul]
    have e : tr U f p.1 p.2 = f p.1 p.2 := by
      unfold tr; exact ite_eq_left ⟨φ.tsupport_subset hp.1, ψ.tsupport_subset hp.2⟩
    rw [e]
    have h0 := hM p hp
    exact mul_le_mul (mul_le_mul h0 (hA _) (norm_nonneg _) ((norm_nonneg _).trans h0)) (hB _) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans h0) hA0)
  · rw [indicator_of_notMem hp]
    rw [mem_prod, not_and_or] at hp
    rcases hp with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]

theorem ker_lk0 (σ : ℝ) (U : Window) : Ker U (lk σ fun _ _ => 0) := by
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · have h : ‖z - star w‖ = ‖w - star z‖ := by rw [← norm_star_sub z, star_star, norm_sub_rev]
    unfold lk; rw [norm_sub_rev z w, h]
  · refine (((ker_kerC U).int φ ψ).add ((integrable_refl φ ψ).const_mul σ)).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, lk, kerC]; ring

theorem cts_symm {f : ℂ → ℂ → ℝ} (hf : Cts U f) : Cts U fun z w => (f z w + f w z) / 2 := by
  have h2 : ContinuousOn (fun p : ℂ × ℂ => f p.2 p.1) (points U ×ˢ points U) :=
    ContinuousOn.comp (g := fun p : ℂ × ℂ => f p.1 p.2) hf continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  exact (hf.add h2).div_const 2

theorem measurable_sy (hg : Cts U g) : Measurable fun p : ℂ × ℂ => sy U g p.1 p.2 := measurable_tr (cts_symm hg)

theorem ker_lk (hg : Cts U g) (σ : ℝ) : Ker U (lk σ (sy U g)) := by
  refine ⟨fun z w => ?_, fun φ ψ => ?_⟩
  · have h := (ker_lk0 σ U).symm z w
    unfold lk at h ⊢; rw [sy_symm z w]; linarith
  · refine (((ker_lk0 σ U).int φ ψ).add (int_tr (cts_symm hg) φ ψ)).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, lk, sy, tr]; ring

theorem pair_sy (hg : Cts U g) (σ : ℝ) (φ : Test U) : pair (lk σ g) φ φ = pair (lk σ (sy U g)) φ φ := by
  have h0 := (ker_lk0 σ U).int φ φ
  have h1 := int_tr hg φ φ
  have h2 := int_tr (cts_symm hg) φ φ
  have e1 : pair (lk σ g) φ φ = ∫ z, ∫ w, ((lk σ fun _ _ => 0) z w * φ z * φ w + tr U g z w * φ z * φ w) := by
    refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
    by_cases hz : z ∈ points U
    · by_cases hw : w ∈ points U
      · simp only [lk, tr, hz, hw, and_self, ite_true]; ring
      · simp [test_off φ hw]
    · simp [test_off φ hz]
  have e2 : pair (lk σ (sy U g)) φ φ = ∫ z, ∫ w, ((lk σ fun _ _ => 0) z w * φ z * φ w +
      tr U (fun z w => (g z w + g w z) / 2) z w * φ z * φ w) := by
    refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun w => ?_))
    simp only [lk, sy, tr]; ring
  have p1 := integral_prod _ (h0.add h1)
  have p2 := integral_prod _ (h0.add h2)
  simp only [Pi.add_apply] at p1 p2
  rw [e1, e2, ← p1, ← p2]
  have a1 := integral_add h0 h1
  have a2 := integral_add h0 h2
  rw [a1, a2]
  congr 1
  have h1' := h1.swap
  have s1 := integral_prod_swap (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ)) fun p : ℂ × ℂ => tr U g p.1 p.2 * φ p.1 * φ p.2
  have a3 := integral_add h1 h1'
  have e3 : ∀ p : ℂ × ℂ, tr U (fun z w => (g z w + g w z) / 2) p.1 p.2 * φ p.1 * φ p.2 =
      (1 / 2) * (tr U g p.1 p.2 * φ p.1 * φ p.2 + ((fun p : ℂ × ℂ => tr U g p.1 p.2 * φ p.1 * φ p.2) ∘ Prod.swap) p) := fun p => by
    by_cases hz : p.1 ∈ points U
    · by_cases hw : p.2 ∈ points U
      · simp only [tr, hz, hw, and_self, ite_true, Function.comp, Prod.fst_swap, Prod.snd_swap]; ring
      · simp [test_off φ hw]
    · simp [test_off φ hz]
  simp only [e3]
  rw [integral_const_mul, a3]
  have s2 : ∫ p : ℂ × ℂ, ((fun p : ℂ × ℂ => tr U g p.1 p.2 * φ p.1 * φ p.2) ∘ Prod.swap) p ∂(volume.prod volume) =
      ∫ p : ℂ × ℂ, tr U g p.1 p.2 * φ p.1 * φ p.2 ∂(volume.prod volume) := s1
  rw [s2]; ring

theorem isGauss_sy {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} (hg : Cts U g) (H : IsGauss U (lk σ g) P h) :
    IsGauss U (lk σ (sy U g)) P h :=
  ⟨H.prob, H.meas, fun φ => by rw [← pair_sy hg]; exact H.char φ⟩

/-! ## The energy of two scaled profiles -/

variable {φ ψ : ℂ → ℝ}

theorem int_scale (hψ : Dns ψ) (t u z : ℂ) (s : ℝ) :
    Integrable fun w => ψ w * Real.log ‖t + Real.exp (-s) • z - (u + Real.exp (-s) • w)‖ := by
  have he := Real.exp_pos (-s)
  have h0 : ∀ᵐ w : ℂ, w ≠ Real.exp s • (t - u) + z := measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
  refine ((hψ.int.const_mul (-s)).add (hψ.int_log (Real.exp s • (t - u) + z))).congr ?_
  filter_upwards [h0] with w hw
  have e1 : t + Real.exp (-s) • z - (u + Real.exp (-s) • w) = Real.exp (-s) • (Real.exp s • (t - u) + z - w) := by
    rw [smul_sub, smul_add, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]; ring
  rw [e1, norm_smul, Real.norm_of_nonneg he.le, Real.log_mul he.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hw.symm)), Real.log_exp]
  simp only [Pi.add_apply]; ring

/-- `∬ φ_{ε,t} K ψ_{ε,u} = (1+σ) s - Lam φ ψ v - σ Lam φ ψ* v + c`, up to the oscillation of `g` around `c`. -/
theorem pair_prof (hφ : Dns φ) (hψ : Dns ψ) {f : ℂ → ℂ → ℝ} (hf : Measurable fun p : ℂ × ℂ => f p.1 p.2) {t u : ℂ}
    (hu : σ = 0 ∨ star u = u) {s c e : ℝ}
    (hc : ∀ z w, φ z ≠ 0 → ψ w ≠ 0 → |f (t + Real.exp (-s) • z) (u + Real.exp (-s) • w) - c| ≤ e) :
    |pair (lk σ f) (atScale φ t s) (atScale ψ u s) - ((1 + σ) * s - Lam φ ψ (Real.exp s • (t - u)) -
      σ * Lam φ (fun z => ψ (star z)) (Real.exp s • (t - u)) + c)| ≤ e := by
  set ε := Real.exp (-s) with hε
  set v := Real.exp s • (t - u) with hv
  have hψ' := hψ.star
  have m1 : Measurable fun p : ℂ × ℂ => ψ p.2 * (f (t + ε • p.1) (u + ε • p.2) - c) :=
    (hψ.cont.measurable.comp measurable_snd).mul ((hf.comp (((measurable_fst.const_smul ε).const_add t).prodMk
      ((measurable_snd.const_smul ε).const_add u))).sub_const c)
  set G : ℂ → ℝ := fun z => ∫ w, ψ w * (f (t + ε • z) (u + ε • w) - c) with hG
  have mG : Measurable G := (m1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have i1 : ∀ z, φ z ≠ 0 → Integrable fun w => ψ w * (f (t + ε • z) (u + ε • w) - c) := fun z hz =>
    (hψ.int.mul_const e).mono' (m1.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [norm_mul, Real.norm_of_nonneg (hψ.nonneg w), Real.norm_eq_abs]
      by_cases hw : ψ w = 0
      · simp [hw]
      · exact mul_le_mul_of_nonneg_left (hc z w hz hw) (hψ.nonneg w))
  have bG : ∀ z, φ z ≠ 0 → |G z| ≤ e := fun z hz => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hψ.int.mul_const e) (ae_of_all _ fun w => ?_)).trans_eq
      (by rw [integral_mul_const, hψ.mass, one_mul])
    rw [norm_mul, Real.norm_of_nonneg (hψ.nonneg w), Real.norm_eq_abs]
    by_cases hw : ψ w = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hc z w hz hw) (hψ.nonneg w)
  have iG : Integrable fun z => φ z * G z := (hφ.int.mul_const e).mono' (hφ.cont.measurable.mul mG).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_of_nonneg (hφ.nonneg z), Real.norm_eq_abs]
      by_cases hz : φ z = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (bG z hz) (hφ.nonneg z))
  have bGG : |∫ z, φ z * G z| ≤ e := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hφ.int.mul_const e) (ae_of_all _ fun z => ?_)).trans_eq
      (by rw [integral_mul_const, hφ.mass, one_mul])
    rw [norm_mul, Real.norm_of_nonneg (hφ.nonneg z), Real.norm_eq_abs]
    by_cases hz : φ z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (bG z hz) (hφ.nonneg z)
  -- the reflected potential
  have refl : ∀ z, σ * ∫ w, ψ w * Real.log ‖t + ε • z - star (u + ε • w)‖ = σ * (-s + lp (fun z => ψ (star z)) (v + z)) := fun z => by
    rcases hu with h | h
    · simp [h]
    congr 1
    rw [← lp_scale hψ' t u z s]
    rw [← integral_star fun w => ψ (star w) * _]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [star_star]
    have : star (u + ε • w) = u + Real.exp (-s) • star w := by rw [star_add, h, star_smul, star_trivial]
    rw [this]
  have hin : ∀ z, φ z ≠ 0 → ∫ w, ψ w * lk σ f (t + ε • z) (u + ε • w) =
      (1 + σ) * s + c - lp ψ (v + z) - σ * lp (fun z => ψ (star z)) (v + z) + G z := fun z hz => by
    have j1 : Integrable fun w => ψ w * Real.log ‖t + ε • z - (u + ε • w)‖ := int_scale hψ t u z s
    have j2 : Integrable fun w => σ * (ψ w * Real.log ‖t + ε • z - star (u + ε • w)‖) := by
      rcases hu with h | h
      · simp [h]
      refine Integrable.const_mul ?_ σ
      have := (Complex.conjLIE.measurePreserving).integrable_comp_emb Complex.conjLIE.toHomeomorph.measurableEmbedding
        (g := fun w => ψ (star w) * Real.log ‖t + ε • z - (u + ε • w)‖)
      refine (this.2 (int_scale hψ' t u z s)).congr (ae_of_all _ fun w => ?_)
      show ψ (star (star w)) * Real.log ‖t + ε • z - (u + ε • star w)‖ = _
      beta_reduce
      rw [star_star, star_add, h, star_smul, star_trivial ε]
    have e0 : ∀ w, ψ w * lk σ f (t + ε • z) (u + ε • w) = -(ψ w * Real.log ‖t + ε • z - (u + ε • w)‖) -
        σ * (ψ w * Real.log ‖t + ε • z - star (u + ε • w)‖) + (ψ w * (f (t + ε • z) (u + ε • w) - c) + ψ w * c) := fun w => by
      unfold lk; ring
    simp only [e0]
    have k1 := integral_add (j1.neg.sub j2) ((i1 z hz).add (hψ.int.mul_const c))
    have k2 := integral_sub j1.neg j2
    have k3 := integral_add (i1 z hz) (hψ.int.mul_const c)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at k1 k2 k3
    rw [k1, k2, k3, integral_neg, integral_const_mul, integral_mul_const, hψ.mass, refl, lp_scale hψ]
    ring
  have hout : pair (lk σ f) (atScale φ t s) (atScale ψ u s) = ∫ z, φ z * ∫ w, ψ w * lk σ f (t + ε • z) (u + ε • w) := by
    rw [← integral_atScale φ t s fun z => ∫ w, ψ w * lk σ f z (u + ε • w)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show ∫ w, lk σ f z w * atScale φ t s z * atScale ψ u s w = (∫ w, ψ w * lk σ f z (u + ε • w)) * atScale φ t s z
    rw [integral_atScale ψ u s fun w => lk σ f z w * atScale φ t s z, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  have hsum : pair (lk σ f) (atScale φ t s) (atScale ψ u s) = ((1 + σ) * s - Lam φ ψ v - σ * Lam φ (fun z => ψ (star z)) v + c) +
      ∫ z, φ z * G z := by
    rw [hout]
    have e0 : ∀ z, φ z * ∫ w, ψ w * lk σ f (t + ε • z) (u + ε • w) = φ z * ((1 + σ) * s + c) - φ z * lp ψ (v + z) -
        σ * (φ z * lp (fun z => ψ (star z)) (v + z)) + φ z * G z := fun z => by
      by_cases hz : φ z = 0
      · simp [hz]
      · rw [hin z hz]; ring
    simp only [e0]
    have l1 := hφ.int_lam hψ v
    have l2 := (hφ.int_lam hψ' v).const_mul σ
    have l0 := hφ.int.mul_const ((1 + σ) * s + c)
    have k1 := integral_add ((l0.sub l1).sub l2) iG
    have k2 := integral_sub (l0.sub l1) l2
    have k3 := integral_sub l0 l1
    simp only [Pi.sub_apply] at k1 k2 k3
    rw [k1, k2, k3, integral_mul_const, integral_const_mul, hφ.mass]
    unfold Lam; ring
  rw [hsum, add_sub_cancel_left]; exact bGG

end MoT.S03A1B
