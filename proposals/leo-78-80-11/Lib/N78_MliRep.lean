import IGBlueprint.Lib.N78_MliRec
import IGBlueprint.Lib.N51_1FinKrnFld
import IGBlueprint.Lib.N51_1FinKrnDen

/-!
# Node 78.1, limit step: distributions which are functions

`regular hWin g` is the distribution of `g` when there is one, and a fixed unknown distribution `T0` otherwise. If a harmonic
part of the field equals `T0` with positive probability, then `T0` is itself given by a locally integrable function (`def_fn`), as the
variance of the field is bounded by an `L²` norm. A distribution which is a function, and is harmonic on an open set, is
`regular hWin f` for some `f` harmonic there (`harm_rep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N42_1Fin

/-- The distribution is given by a locally integrable function. -/
def Fn (T : HField) : Prop := ∃ f : ℂ → ℝ, LocallyIntegrableOn f (points hWin) ∧ ∀ φ : HTest, T φ = ∫ z, f z * φ z

/-- The default distribution. -/
def T0 : HField := Classical.choice ⟨(0 : HField)⟩

theorem reg_cases (g : ℂ → ℝ) : Fn (regular hWin g) ∨ regular hWin g = T0 := by
  by_cases h : ∃ T : HField, ∀ φ : HTest, T φ = ∫ z, g z * φ z
  · left
    have h1 : ∀ φ : HTest, regular hWin g φ = ∫ z, g z * φ z := Classical.epsilon_spec h
    by_cases hL : LocallyIntegrableOn g (points hWin)
    · exact ⟨g, hL, h1⟩
    refine ⟨0, locallyIntegrable_zero.locallyIntegrableOn _, fun φ => ?_⟩
    obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : HTest, ¬ Integrable fun z => g z * φ₀ z := by
      by_contra hall
      push Not at hall
      refine hL fun p hp => ?_
      obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hWin.isOpen.mem_nhds hp)
      let b : ContDiffBump p := ⟨ε / 2, ε, by linarith, by linarith⟩
      let φ : HTest := ⟨b, b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact hsub⟩
      refine ⟨Metric.ball p (ε / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p (by linarith)), ?_⟩
      refine (hall φ).integrableOn.congr_fun (fun z hz => ?_) Metric.isOpen_ball.measurableSet
      show g z * b z = g z
      rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), mul_one]
    have h0 : regular hWin g φ₀ = 0 := by rw [h1, integral_undef hφ₀]
    have h2 : regular hWin g φ = 0 := by
      by_cases h3 : Integrable fun z => g z * φ z
      · have h4 : ¬ Integrable fun z => g z * (φ + φ₀) z := fun h5 => hφ₀ ((h5.sub h3).congr (Eventually.of_forall fun z => by
          show g z * (φ z + φ₀ z) - g z * φ z = _; ring))
        have h6 := h1 (φ + φ₀)
        rw [integral_undef h4, map_add, h0, add_zero] at h6
        exact h6
      · rw [h1, integral_undef h3]
    rw [h2]; simp
  · right
    show Classical.epsilon _ = _
    unfold Classical.epsilon Classical.strongIndefiniteDescription
    rw [dite_eq_right h]; rfl

theorem tst_int {u : ℂ → ℝ} (hu : LocallyIntegrableOn u (points hWin)) (φ : HTest) : Integrable fun x => u x * φ x := by
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
    ((hu.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport.isCompact).mul_continuousOn φ.continuous.continuousOn
      φ.hasCompactSupport.isCompact)
  exact subset_tsupport φ fun h0 => hx (by simp only [h0, mul_zero])

variable {m : ℂ → ℝ}

theorem gff_var (hm : Harmonic H m) (φ : HTest) :
    eLpNorm (fun h : HField => h φ - ∫ z, m z * φ z) 2 (gffLaw hWin m) ^ 2 = ENNReal.ofReal (gc H φ φ) := by
  have h0 : 0 ≤ gc H φ φ := cov_nonneg QuantumZipper.isOpen_H subset_rfl φ
  have hφ : Measurable fun h : HField => h φ := LQGMetric.measurable_distOn_apply φ
  have h1 : Var[fun x : ℝ => x; gaussianReal (∫ z, m z * φ z) (gc H φ φ).toNNReal] = (gc H φ φ).toNNReal := variance_fun_id_gaussianReal
  have hL : MemLp (fun x : ℝ => x) 2 (gaussianReal (∫ z, m z * φ z) (gc H φ φ).toNNReal) := memLp_id_gaussianReal 2
  have h2 : eLpNorm (fun x : ℝ => x - ∫ z, m z * φ z) 2 (gaussianReal (∫ z, m z * φ z) (gc H φ φ).toNNReal) ^ 2 = ENNReal.ofReal (gc H φ φ) := by
    have h3 := evariance_eq_lintegral_ofReal (fun x : ℝ => x) (gaussianReal (∫ z, m z * φ z) (gc H φ φ).toNNReal)
    rw [← ofReal_variance hL, h1, integral_id_gaussianReal, Real.coe_toNNReal _ h0] at h3
    rw [h3]
    have h4 := eLpNorm_nnreal_pow_eq_lintegral (f := fun x : ℝ => x - ∫ z, m z * φ z) (μ := gaussianReal (∫ z, m z * φ z) (gc H φ φ).toNNReal)
      (p := 2) two_ne_zero
    have h5 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h5, ENNReal.rpow_natCast] at h4
    refine h4.trans (lintegral_congr fun x => ?_)
    rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← gff_gauss hm φ, eLpNorm_map_measure (by fun_prop) hφ.aemeasurable] at h2
  exact h2

/-- A form bounded by the weighted `L²` norm is given by a locally integrable function. -/
theorem riesz_fn (ℓ : HTest →ₗ[ℝ] ℝ) {C : ℝ} (hC : ∀ φ, |ℓ φ| ≤ C * √(∫ w : ℂ, (φ w * ‖w‖) ^ 2)) :
    ∃ G : ℂ → ℝ, LocallyIntegrable G volume ∧ ∀ φ : HTest, ℓ φ = ∫ w, G w * φ w := by
  let e : HTest →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
    { toFun := fun φ => (N51_1Fin.Krn.memLp_wt φ).toLp _
      map_add' := fun φ ψ => by
        refine Eq.trans ?_ (MemLp.toLp_add (N51_1Fin.Krn.memLp_wt φ) (N51_1Fin.Krn.memLp_wt ψ))
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun w => add_mul (φ w) (ψ w) ‖w‖)
      map_smul' := fun c φ => by
        refine Eq.trans ?_ (MemLp.toLp_const_smul c (N51_1Fin.Krn.memLp_wt φ))
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun w => mul_assoc c (φ w) ‖w‖) }
  have hn : ∀ φ, √(∫ w : ℂ, (φ w * ‖w‖) ^ 2) = ‖e φ‖ := fun φ => by
    rw [← Real.sqrt_sq (norm_nonneg (e φ)), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ((N51_1Fin.Krn.memLp_wt φ).coeFn_toLp.mono fun x hx => ?_)
    show _ = ⟪(e φ) x, (e φ) x⟫
    rw [show (e φ) x = _ from hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  obtain ⟨u, hu⟩ := N51_1Fin.Krn.exists_riesz e ℓ fun φ => hn φ ▸ hC φ
  refine ⟨fun w => ‖w‖ * u w, ?_, fun φ => ?_⟩
  · have h1 : LocallyIntegrable (u : ℂ → ℝ) volume := (Lp.memLp u).locallyIntegrable one_le_two
    exact h1.continuous_mul continuous_norm
  · rw [hu φ, L2.inner_def]
    refine integral_congr_ae ((N51_1Fin.Krn.memLp_wt φ).coeFn_toLp.mono fun x hx => ?_)
    show ⟪u x, (e φ) x⟫ = _
    rw [show (e φ) x = _ from hx, real_inner_comm]
    show ⟪φ x * ‖x‖, u x⟫ = _
    rw [RCLike.inner_apply, conj_trivial]; ring

/-- The square of the default distribution, when it occurs as conditional mean. -/
theorem def_sq (hm : Harmonic H m) {K : Type} [MeasurableSpace K] {L : HField → K} (hL : Measurable L) {M : HField → HField}
    (hM : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed L] =ᵐ[gffLaw hWin m] fun h => M h φ) (φ : HTest) :
    ENNReal.ofReal ((T0 φ - ∫ z, m z * φ z) ^ 2) * gffLaw hWin m {h | M h = T0} ≤ ENNReal.ofReal (gc H φ φ) := by
  have := gff_prob hm
  set a := ∫ z, m z * φ z with ha
  have h1 : (gffLaw hWin m)[fun h : HField => h φ - a | observed L] =ᵐ[gffLaw hWin m] fun h => M h φ - a := by
    have h2 := condExp_sub (μ := gffLaw hWin m) (gff_int hm φ) (integrable_const a) (observed L)
    refine EventuallyEq.trans h2 ?_
    have h4 : (gffLaw hWin m)[fun _ : HField => a | observed L] = fun _ => a := condExp_const hL.comap_le a
    filter_upwards [hM φ] with h h3
    rw [Pi.sub_apply, h3, h4]
  have h2 : eLpNorm (fun h : HField => M h φ - a) 2 (gffLaw hWin m) ^ 2 ≤ ENNReal.ofReal (gc H φ φ) := by
    rw [← gff_var hm φ, ← eLpNorm_congr_ae h1]
    exact pow_le_pow_left' (eLpNorm_condExp_le_eLpNorm _ one_le_two) 2
  refine le_trans ?_ h2
  have h3 := mul_meas_ge_le_pow_eLpNorm (gffLaw hWin m) (p := 2) two_ne_zero ENNReal.ofNat_ne_top (f := fun h : HField => M h φ - a)
    ((stronglyMeasurable_condExp.mono hL.comap_le).aestronglyMeasurable.congr h1) (ENNReal.ofReal ((T0 φ - a) ^ 2))
  have h5 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [h5] at h3
  simp only [ENNReal.rpow_natCast] at h3
  refine le_trans (mul_le_mul_right (measure_mono fun h h4 => ?_) _) h3
  show ENNReal.ofReal ((T0 φ - a) ^ 2) ≤ ‖M h φ - a‖ₑ ^ 2
  rw [show M h = T0 from h4, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **The default distribution is a function when it occurs.** -/
theorem def_fn (hm : Harmonic H m) {K : Type} [MeasurableSpace K] {L : HField → K} (hL : Measurable L) {M : HField → HField}
    (hM : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed L] =ᵐ[gffLaw hWin m] fun h => M h φ) :
    Fn T0 ∨ ∀ᵐ h ∂gffLaw hWin m, M h ≠ T0 := by
  have := gff_prob hm
  by_cases hp : gffLaw hWin m {h | M h = T0} = 0
  · right
    refine ae_iff.2 ?_
    simpa using hp
  left
  set p := (gffLaw hWin m).real {h | M h = T0} with hpp
  have hp0 : 0 < p := ENNReal.toReal_pos hp (measure_ne_top _ _)
  let ℓ : HTest →ₗ[ℝ] ℝ :=
    { toFun := fun φ => T0 φ - regular hWin m φ
      map_add' := fun φ ψ => by rw [map_add, map_add]; ring
      map_smul' := fun c φ => by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
  obtain ⟨G, hG, hGi⟩ := riesz_fn ℓ (C := √((2 * π) ^ 3 / p)) fun φ => by
    have h1 := def_sq hm hL hM φ
    have h0 : 0 ≤ gc H φ φ := cov_nonneg QuantumZipper.isOpen_H subset_rfl φ
    rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff h0] at h1
    have h2 : gc H φ φ ≤ (2 * π) ^ 3 * ∫ z : ℂ, (φ z * ‖z‖) ^ 2 := N51_1Fin.Krn.green_half φ
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.abs_le_sqrt ?_
    show (T0 φ - regular hWin m φ) ^ 2 ≤ _
    rw [N25_2.regular_apply (loc_int hm), div_mul_eq_mul_div, le_div_iff₀ hp0]
    exact h1.trans h2
  refine ⟨fun z => G z + m z, (hG.locallyIntegrableOn _).add (loc_int hm), fun φ => ?_⟩
  have h3 : T0 φ - regular hWin m φ = ∫ w, G w * φ w := hGi φ
  rw [N25_2.regular_apply (loc_int hm)] at h3
  have i1 : ∀ {u : ℂ → ℝ}, LocallyIntegrableOn u (points hWin) → Integrable fun x => u x * φ x := fun {u} hu => tst_int hu φ
  simp only [add_mul]
  rw [integral_add (i1 (hG.locallyIntegrableOn _)) (i1 (loc_int hm))]
  linarith

theorem harm_congr {A : Set ℂ} (hA : IsOpen A) {u v : ℂ → ℝ} (hu : Harmonic A u) (h : EqOn v u A) : Harmonic A v := fun x hx => by
  have h1 : v =ᶠ[𝓝 x] u := h.eventuallyEq_of_mem (hA.mem_nhds hx)
  exact (InnerProductSpace.harmonicAt_congr_nhds h1).2 (hu x hx)

/-- **A distribution which is a function and is harmonic on `A`** is `regular hWin f` with `f` harmonic on `A`. -/
theorem harm_rep {T : HField} (hT : Fn T) {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) (hh : InteractingSLE.IsHarmonicDistOn T A) :
    ∃ f, Harmonic A f ∧ regular hWin f = T := by
  classical
  obtain ⟨f, hf, hfT⟩ := hT
  obtain ⟨v, hv, hvT⟩ := hh
  have hvc : ContinuousOn v A := fun x hx => (hv x hx).1.continuousAt.continuousWithinAt
  have h1 : ∀ᵐ x, x ∈ A → (f - v) x = 0 := by
    have h2 : LocallyIntegrableOn f A := hf.mono_set hAH
    have h3 : LocallyIntegrableOn v A := hvc.locallyIntegrableOn hA.measurableSet
    refine hA.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h2.sub h3) fun g hg hgc hgA => ?_
    let φ : HTest := ⟨g, hg, hgc, hgA.trans hAH⟩
    have e1 : T φ = ∫ x, f x * g x := hfT φ
    have e2 : T φ = ∫ x, v x * g x := hvT φ hgA
    have i1 : ∀ {u : ℂ → ℝ}, LocallyIntegrableOn u A → Integrable fun x => u x * g x := fun {u} hu => by
      refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1
        ((hu.integrableOn_compact_subset hgA hgc.isCompact).mul_continuousOn hg.continuous.continuousOn hgc.isCompact)
      exact subset_tsupport g fun h0 => hx (by simp only [h0, mul_zero])
    calc ∫ x, g x • (f - v) x = ∫ x, (f x * g x - v x * g x) := by
          congr 1; ext x; simp only [Pi.sub_apply, smul_eq_mul]; ring
      _ = 0 := by rw [integral_sub (i1 h2) (i1 h3), ← e1, ← e2, sub_self]
  have h2 : A.piecewise v f =ᵐ[volume] f := by
    filter_upwards [h1] with x hx
    by_cases hxA : x ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hxA]; have := hx hxA; simp only [Pi.sub_apply] at this; linarith
    · rw [piecewise_eq_of_notMem _ _ _ hxA]
  have h3 : LocallyIntegrableOn (A.piecewise v f) (points hWin) := fun x hx => by
    obtain ⟨s, hs, hi⟩ := hf x hx
    exact ⟨s, hs, hi.congr (ae_restrict_of_ae h2.symm)⟩
  refine ⟨A.piecewise v f, harm_congr hA hv (piecewise_eqOn A v f), DFunLike.ext _ _ fun φ => ?_⟩
  rw [N25_2.regular_apply h3, hfT]
  refine integral_congr_ae ?_
  filter_upwards [h2] with x hx; rw [hx]

end IGBlueprint.Lib.N78_Mli
