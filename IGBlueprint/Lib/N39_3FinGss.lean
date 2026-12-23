import IGBlueprint.Lib.N39_3FinJen
import IGBlueprint.Lib.N39_3FinIso
import IGBlueprint.Lib.N39_3FinCore
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N1_1Cond

/-!
# Node 39.3: a finite vector near a prescribed point

`gaussStep : GaussStep`. The conditional mean is bounded in probability by an average of exponential moments; the conditional law is
then compared with the standard Gaussian law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB LQGMetric.MarkovExt QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N30_2AmbientCov (ambientRiesz)

variable {D W : Window} {m : ℕ}

/-- The Riesz vector on `W` of a combination of tests. -/
def rw' (hD : ZBAdmissible D) (hW : W ≤ D) (ψ : Fin m → Test D) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] GradSpace (W : Set ℂ) where
  toFun u := ambientRiesz W (cmb ψ u)
  map_add' u v := by
    rw [← N26_1Fin.ambientRiesz_add hD hW]
    congr 1
    simp only [cmb, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    rw [RingHom.id_apply, ← N26_1Fin.ambientRiesz_smul hD hW]
    congr 1
    simp only [cmb, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem rw_sq (hD : ZBAdmissible D) (hW : W ≤ D) (ψ : Fin m → Test D) (u : EuclideanSpace ℝ (Fin m)) :
    ‖rw' hD hW ψ u‖ ^ 2 = greenCov (points W) (cmb ψ u) (cmb ψ u) := by
  rw [N26_1Fin.greenCov_eq hD hW, real_inner_self_eq_norm_sq]
  rfl

theorem cmb_single (ψ : Fin m → Test D) (i : Fin m) : cmb ψ (EuclideanSpace.single i (1 : ℝ)) = ψ i := by
  simp [cmb]

theorem ev_inner (ψ : Fin m → Test D) (u : EuclideanSpace ℝ (Fin m)) (T : Fld D) : ⟪u, ev ψ T⟫ = T (cmb ψ u) := by
  rw [cmb_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [ev, mul_comm]

theorem char_comp (ψ : Fin m → Test D) (u : EuclideanSpace ℝ (Fin m)) (ν : Measure (Fld D)) :
    ∫ y, cis ⟪u, y⟫ ∂ν.map (ev ψ) = ∫ T, cis (T (cmb ψ u)) ∂ν := by
  have h : Continuous fun y : EuclideanSpace ℝ (Fin m) => cis ⟪u, y⟫ := cont_cis.comp (continuous_const.inner continuous_id)
  rw [integral_map (measurable_ev ψ).aemeasurable h.aestronglyMeasurable]
  simp only [ev_inner]

theorem char_zero (hD : ZBAdmissible D) (φ : Test D) : ∫ h : Fld D, cis (h φ) ∂gffLaw D 0 = charGaussian 0 (greenCov (points D) φ φ) := by
  have h := N26_1Fin.gff_char hD (N25_2.gff_gffLaw hD (m := 0) locallyIntegrableOn_zero) φ
  simp only [Pi.zero_apply, zero_mul, integral_zero] at h
  exact h

/-- The average of the normalised exponentials. -/
def nrm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) (y : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (⟪u, y⟫ - ‖L u‖ ^ 2 / 2)) ∂stdGaussian (EuclideanSpace ℝ (Fin m))

variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

theorem meas_pair (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) :
    Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (Real.exp (⟪p.2, p.1⟫ - ‖L p.2‖ ^ 2 / 2)) := by
  have h : Continuous L := L.continuous_of_finiteDimensional
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => Real.exp (⟪p.2, p.1⟫ - ‖L p.2‖ ^ 2 / 2) := by
    have h3 : Continuous fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => L p.2 := h.comp continuous_snd
    exact Real.continuous_exp.comp ((continuous_snd.inner continuous_fst).sub ((h3.norm.pow 2).div_const 2))
  exact h2.measurable.ennreal_ofReal

theorem meas_nrm (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) : Measurable (nrm L) := (meas_pair L).lintegral_prod_right'

theorem nrm_law (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) (L' : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H')
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν] (v : EuclideanSpace ℝ (Fin m))
    (h : ∀ u : EuclideanSpace ℝ (Fin m), ∫ y, cis ⟪u, y⟫ ∂ν = charGaussian ⟪u, v⟫ (‖L' u‖ ^ 2)) :
    ∫⁻ y, nrm L y ∂ν = ∫⁻ u, ENNReal.ofReal (Real.exp (⟪v, u⟫ - (‖L u‖ ^ 2 - ‖L' u‖ ^ 2) / 2)) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  obtain ⟨A, hA, hA2, hA3⟩ := fac L'
  unfold nrm
  rw [lintegral_lintegral_swap (meas_pair L).aemeasurable]
  refine lintegral_congr fun u => ?_
  have e : ∀ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (Real.exp (⟪u, y⟫ - ‖L u‖ ^ 2 / 2)) =
      ENNReal.ofReal (Real.exp (-(‖L u‖ ^ 2 / 2))) * ENNReal.ofReal (Real.exp ⟪u, y⟫) := fun y => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), hA3 ν v inferInstance h, mul_exp hA, hA2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    real_inner_comm u v]
  congr 2
  ring

/-- **One fibre.** -/
theorem fibre (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H) (L' : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] H') (h1 : ∀ u, ‖L u‖ ^ 2 ≤ ‖u‖ ^ 2)
    (h2 : ∀ u, 7 / 8 * ‖u‖ ^ 2 ≤ ‖L u‖ ^ 2) (h3 : ∀ u, ‖L' u‖ ^ 2 ≤ ‖L u‖ ^ 2)
    (h4 : ∑ i, (‖L (EuclideanSpace.single i 1)‖ ^ 2 - ‖L' (EuclideanSpace.single i 1)‖ ^ 2) ≤ 1 / 8)
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν] (v : EuclideanSpace ℝ (Fin m))
    (h : ∀ u : EuclideanSpace ℝ (Fin m), ∫ y, cis ⟪u, y⟫ ∂ν = charGaussian ⟪u, v⟫ (‖L' u‖ ^ 2)) {b : ℝ} (hb : 0 < b)
    (hn : ∫⁻ y, nrm L y ∂ν ≤ ENNReal.ofReal b) (x₀ : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    ENNReal.ofReal (Real.exp (-(4 / 3 * (‖x₀‖ ^ 2 + 16 / 7 * (Real.log b + 1 / 16))))) * gb m r ≤ ν (closedBall x₀ r) := by
  obtain ⟨C, hC⟩ := dif L L' h3
  have hC4 : ∑ i, ‖C (EuclideanSpace.single i 1)‖ ^ 2 ≤ 1 / 8 := by simpa only [hC] using h4
  have hv : ‖v‖ ^ 2 ≤ 16 / 7 * (Real.log b + 1 / 16) := by
    rw [nrm_law L L' ν v h] at hn
    simp only [← hC] at hn
    have h5 := (ENNReal.ofReal_le_ofReal_iff hb.le).1 ((jen C hC4 v).trans hn)
    have h6 := (Real.le_log_iff_exp_le hb).2 h5
    linarith
  obtain ⟨A, hA, hA2, hA3⟩ := fac L'
  rw [hA3 ν v inferInstance h]
  refine le_trans ?_ (mul_ball (fun u => ?_) (fun u => ?_) v x₀ r)
  · gcongr
  · rw [hA2]; exact (h3 u).trans (h1 u)
  · have h5 := sq_tr C u
    rw [hC] at h5
    rw [hA2]
    nlinarith [h2 u, mul_le_mul_of_nonneg_left hC4 (sq_nonneg ‖u‖)]

/-- **A finite vector near a prescribed point.** -/
theorem gaussStep : GaussStep := by
  intro a L ha hL
  refine ⟨Real.exp (-(4 / 3 * (L ^ 2 + 16 / 7 * (Real.log (2 / a) + 1 / 16)))) * (a / 2), by positivity, ?_⟩
  intro D hDb m ψ g1 g2 Ω X _ _ P h F K C hP hlaw hG hC haC hfib x₀ hx₀ r hr0 hr1
  have hD := adm_bdd hDb
  have hle : D ≤ D := le_rfl
  have b1 : ∀ u, ‖rw' hD hle ψ u‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u => by
    rw [rw_sq, EuclideanSpace.real_norm_sq_eq]; exact g1 u
  have b2 : ∀ u, 7 / 8 * ‖u‖ ^ 2 ≤ ‖rw' hD hle ψ u‖ ^ 2 := fun u => by
    rw [rw_sq, EuclideanSpace.real_norm_sq_eq]; exact g2 u
  have hG' := hG
  obtain ⟨hF, hh, hK, hKp, hrect⟩ := hG'
  have : Nonempty (Fld D) := ⟨0⟩
  obtain ⟨κ, hκ, hκK, hjoint⟩ := N1_1.map_pair_eq_compProd hG
  have hκK' : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF hκK
  have mg : Measurable fun T : Fld D => nrm (rw' hD hle ψ) (ev ψ T) := (meas_nrm _).comp (measurable_ev ψ)
  let ρ : X → ℝ≥0∞ := fun x => ∫⁻ T, nrm (rw' hD hle ψ) (ev ψ T) ∂κ x
  have mρ : Measurable ρ := mg.lintegral_kernel
  -- the mean of `ρ`
  have t1 : ∫⁻ ω, ρ (F ω) ∂P = 1 := by
    have e1 : ∫⁻ ω, ρ (F ω) ∂P = ∫⁻ x, ρ x ∂P.map F := (lintegral_map' mρ.aemeasurable hF).symm
    have e2 : ∫⁻ p : X × Fld D, nrm (rw' hD hle ψ) (ev ψ p.2) ∂((P.map F) ⊗ₘ κ) = ∫⁻ x, ρ x ∂P.map F :=
      Measure.lintegral_compProd (mg.comp measurable_snd)
    have e3 : ∫⁻ p : X × Fld D, nrm (rw' hD hle ψ) (ev ψ p.2) ∂(P.map fun ω => (F ω, h ω)) = ∫⁻ ω, nrm (rw' hD hle ψ) (ev ψ (h ω)) ∂P :=
      lintegral_map' (mg.comp measurable_snd).aemeasurable (hF.prodMk hh)
    have e4 : ∫⁻ T, nrm (rw' hD hle ψ) (ev ψ T) ∂P.map h = ∫⁻ ω, nrm (rw' hD hle ψ) (ev ψ (h ω)) ∂P := lintegral_map' mg.aemeasurable hh
    have p0 := prob_zero hD
    have p1 : IsProbabilityMeasure ((gffLaw D 0).map (ev ψ)) := (Measure.isProbabilityMeasure_map_iff (measurable_ev ψ).aemeasurable).2 p0
    have e5 : ∫⁻ y, nrm (rw' hD hle ψ) y ∂(gffLaw D 0).map (ev ψ) = ∫⁻ T, nrm (rw' hD hle ψ) (ev ψ T) ∂gffLaw D 0 :=
      lintegral_map (meas_nrm _) (measurable_ev ψ)
    rw [e1, ← e2, ← hjoint, e3, ← e4, hlaw.2, ← e5, nrm_law (rw' hD hle ψ) (rw' hD hle ψ) _ 0 fun u => ?_]
    · simp
    · rw [char_comp, char_zero hD, rw_sq, inner_zero_right]
  -- the good event
  have hCn : NullMeasurableSet (F ⁻¹' C) P := hF.nullMeasurable hC
  have t2 : P {ω | ENNReal.ofReal (2 / a) ≤ ρ (F ω)} ≤ ENNReal.ofReal (a / 2) := by
    refine (meas_ge_le_lintegral_div (mρ.comp_aemeasurable hF) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_
    rw [show (∫⁻ ω, (ρ ∘ F) ω ∂P) = 1 from t1, one_div, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  have t3 : ENNReal.ofReal (a / 2) ≤ P (F ⁻¹' C ∩ {ω | ρ (F ω) ≤ ENNReal.ofReal (2 / a)}) := by
    have h1 : P {ω | F ω ∈ C} ≤ P (F ⁻¹' C ∩ {ω | ρ (F ω) ≤ ENNReal.ofReal (2 / a)}) + ENNReal.ofReal (a / 2) := by
      refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add_right t2 _))
      rcases le_total (ρ (F ω)) (ENNReal.ofReal (2 / a)) with h2 | h2
      · exact Or.inl ⟨hω, h2⟩
      · exact Or.inr h2
    have h2 : ENNReal.ofReal a = ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h2 ▸ haC.trans h1)
  have hB : MeasurableSet {T : Fld D | ev ψ T ∈ closedBall x₀ r} := (measurable_ev ψ) measurableSet_closedBall
  have t4 := hrect C _ hC hB
  have hCn2 : NullMeasurableSet (F ⁻¹' C ∩ {ω | ρ (F ω) ≤ ENNReal.ofReal (2 / a)}) P :=
    hCn.inter ((mρ.comp_aemeasurable hF).nullMeasurable measurableSet_Iic)
  refine le_trans ?_ (le_of_eq t4.symm)
  refine le_trans ?_ (lintegral_mono_set (s := F ⁻¹' C ∩ {ω | ρ (F ω) ≤ ENNReal.ofReal (2 / a)}) inter_subset_left)
  calc _ = ENNReal.ofReal (Real.exp (-(4 / 3 * (L ^ 2 + 16 / 7 * (Real.log (2 / a) + 1 / 16))))) * gb m r * ENNReal.ofReal (a / 2) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
    _ ≤ ENNReal.ofReal (Real.exp (-(4 / 3 * (L ^ 2 + 16 / 7 * (Real.log (2 / a) + 1 / 16))))) * gb m r *
        P (F ⁻¹' C ∩ {ω | ρ (F ω) ≤ ENNReal.ofReal (2 / a)}) := by gcongr
    _ = ∫⁻ _ in F ⁻¹' C ∩ {ω | ρ (F ω) ≤ ENNReal.ofReal (2 / a)},
        ENNReal.ofReal (Real.exp (-(4 / 3 * (L ^ 2 + 16 / 7 * (Real.log (2 / a) + 1 / 16))))) * gb m r ∂P := (setLIntegral_const _ _).symm
    _ ≤ _ := by
        refine lintegral_mono_ae ((ae_restrict_iff'₀ hCn2).2 ?_)
        filter_upwards [hκK', hfib] with ω h1 h2 hω
        obtain ⟨W, M, hW, hch, htr⟩ := h2 hω.1
        have p1 : IsProbabilityMeasure ((κ (F ω)).map (ev ψ)) :=
          (Measure.isProbabilityMeasure_map_iff (measurable_ev ψ).aemeasurable).2 inferInstance
        have e5 : ∫⁻ y, nrm (rw' hD hle ψ) y ∂(κ (F ω)).map (ev ψ) = ρ (F ω) := lintegral_map (meas_nrm _) (measurable_ev ψ)
        have f1 := fibre (rw' hD hle ψ) (rw' hD hW ψ) b1 b2 (fun u => by rw [rw_sq, rw_sq]; exact N26_1Fin.greenCov_le hD hW _)
          (by simpa only [rw_sq, cmb_single] using htr) ((κ (F ω)).map (ev ψ)) (ev ψ M) (fun u => by
            rw [char_comp, h1, hch, rw_sq, ev_inner]) (show 0 < 2 / a by positivity) (e5.le.trans hω.2) x₀ r
        rw [Measure.map_apply (measurable_ev ψ) measurableSet_closedBall, h1] at f1
        refine le_trans ?_ f1
        gcongr

end IGBlueprint.Lib.N39_3Fin
