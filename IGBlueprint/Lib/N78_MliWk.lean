import IGBlueprint.Lib.N78_MliMol

/-!
# Node 78.1, limit step: a random distribution which is a function

`weak_fun`: let `D` be a random distribution on `H` and `w ≥ 1` a weight on (outcome, point) with `∫ w⁴` finite on compact sets,
almost surely. If the smoothed values of `D` have second moments bounded by `C w⁴`, integrated over the outcome, at almost every point,
then `D` is almost surely a locally integrable function, jointly measurable. The function is a weak limit in `L²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint

/-- Bounded sequences in a Hilbert space have weak limits along an ultrafilter. -/
theorem weak_lim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (𝒰 : Ultrafilter ℕ) {G : ℕ → E} {B : ℝ}
    (hG : ∀ n, ‖G n‖ ≤ B) : ∃ g : E, ∀ y, Tendsto (fun n => ⟪G n, y⟫) 𝒰 (𝓝 ⟪g, y⟫) := by
  have h1 : ∀ y : E, ∃ a : ℝ, Tendsto (fun n => ⟪G n, y⟫) 𝒰 (𝓝 a) := fun y => by
    have hc : IsCompact (Metric.closedBall (0 : ℝ) (B * ‖y‖)) := isCompact_closedBall _ _
    obtain ⟨a, -, ha⟩ := hc.ultrafilter_le_nhds (𝒰.map fun n => ⟪G n, y⟫) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      refine Filter.mem_map.2 (univ_mem' fun n => ?_)
      show ⟪G n, y⟫ ∈ Metric.closedBall (0 : ℝ) (B * ‖y‖)
      rw [mem_closedBall_zero_iff]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hG n) (norm_nonneg _)))
    exact ⟨a, ha⟩
  choose a ha using h1
  let ℓ : E →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun x y => tendsto_nhds_unique (ha (x + y)) (((ha x).add (ha y)).congr fun n => (inner_add_right _ _ _).symm)
      map_smul' := fun c x => tendsto_nhds_unique (ha (c • x)) (((ha x).const_mul c).congr fun n => (inner_smul_right _ _ _).symm) }
  have hb : ∀ y, ‖ℓ y‖ ≤ B * ‖y‖ := fun y => le_of_tendsto (ha y).norm (Eventually.of_forall fun n =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hG n) (norm_nonneg _)))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (ℓ.mkContinuous B hb), fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ha y

/-- The decay at infinity. -/
def dc (z : ℂ) : ℝ := ((1 + ‖z‖) ^ 2)⁻¹

theorem dc_pos (z : ℂ) : 0 < dc z := by unfold dc; positivity

theorem dc_cont : Continuous dc := by
  unfold dc; exact ((continuous_const.add continuous_norm).pow 2).inv₀ fun z => (pow_pos (by positivity : 0 < 1 + ‖z‖) 2).ne'

theorem dc_int : ∫⁻ z, ENNReal.ofReal (dc z ^ 2) < ⊤ := by
  have h := integrable_one_add_norm (E := ℂ) (μ := volume) (r := 4) (by rw [Complex.finrank_real_complex]; norm_num)
  have h2 : Integrable fun z : ℂ => dc z ^ 2 := h.congr (Eventually.of_forall fun z => by
    show (1 + ‖z‖) ^ (-(4 : ℝ)) = _
    show _ = (((1 + ‖z‖) ^ 2)⁻¹) ^ 2
    rw [Real.rpow_neg (by positivity), inv_pow, ← pow_mul, show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  exact h2.lintegral_lt_top

theorem ext_gen {S T : HField} (h : ∀ j, S (LQGMetric.distGen hWin j) = T (LQGMetric.distGen hWin j)) : S = T :=
  LQGMetric.injective_distOn_pairings hWin (funext h)

variable {X : Type} [MeasurableSpace X]

theorem weak_fun (μ : Measure X) [IsFiniteMeasure μ] {D : X → HField} (hD : Measurable D) {w : X × ℂ → ℝ} (hw : Measurable w)
    (hw1 : ∀ p, 1 ≤ w p) (hthin : ∀ n, ∀ᵐ x ∂μ, ∫⁻ z in KK n, ENNReal.ofReal (w (x, z) ^ 4) < ⊤) {C : ℝ≥0∞} (hC : C < ⊤)
    (hb : ∀ n, ∀ᵐ z ∂volume.restrict H, ∫⁻ x, ENNReal.ofReal (D x (ft n z) ^ 2 / w (x, z) ^ 4) ∂μ ≤ C) :
    ∃ d : X → ℂ → ℝ, Measurable (uncurry d) ∧ ∀ᵐ x ∂μ, LocallyIntegrableOn (d x) (points hWin) ∧ ∀ φ : HTest, D x φ = ∫ z, d x z * φ z := by
  have hHm : MeasurableSet H := QuantumZipper.isOpen_H.measurableSet
  set ν : Measure ℂ := volume.restrict H with hν
  set π := μ.prod ν with hπ
  have hw0 : ∀ p, 0 < w p := fun p => one_pos.trans_le (hw1 p)
  have dcm : Measurable dc := dc_cont.measurable
  -- the normalised smooth approximations
  let G : ℕ → X × ℂ → ℝ := fun n p => D p.1 (ft n p.2) * dc p.2 / w p ^ 2
  have hGm : ∀ n, Measurable (G n) := fun n => ((ft_meas n hD).mul (dcm.comp measurable_snd)).div (hw.pow_const 2)
  set B2 := C * ∫⁻ z, ENNReal.ofReal (dc z ^ 2) with hB2
  have hB2f : B2 < ⊤ := ENNReal.mul_lt_top hC dc_int
  have hG2 : ∀ n, ∫⁻ p, ENNReal.ofReal (G n p ^ 2) ∂π ≤ B2 := fun n => by
    rw [hπ, lintegral_prod_symm _ ((hGm n).pow_const 2).ennreal_ofReal.aemeasurable]
    have h1 : ∀ᵐ z ∂ν, ∫⁻ x, ENNReal.ofReal (G n (x, z) ^ 2) ∂μ ≤ C * ENNReal.ofReal (dc z ^ 2) := by
      filter_upwards [hb n] with z hz
      have e : ∀ x, ENNReal.ofReal (G n (x, z) ^ 2) = ENNReal.ofReal (D x (ft n z) ^ 2 / w (x, z) ^ 4) * ENNReal.ofReal (dc z ^ 2) := fun x => by
        rw [← ENNReal.ofReal_mul (by have := hw0 (x, z); positivity)]
        congr 1
        show (D x (ft n z) * dc z / w (x, z) ^ 2) ^ 2 = _
        have := (hw0 (x, z)).ne'
        field_simp
      simp only [e]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_left hz _
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ hC.ne]
    exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  have mem2 : ∀ {F : X × ℂ → ℝ}, Measurable F → ∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂π < ⊤ → MemLp F 2 π := fun {F} hF h =>
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
      ⟨(hF.pow_const 2).aestronglyMeasurable, by rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => sq_nonneg _)]; exact h⟩
  have hGL : ∀ n, MemLp (G n) 2 π := fun n => mem2 (hGm n) ((hG2 n).trans_lt hB2f)
  have hGb : ∀ n, ‖(hGL n).toLp (G n)‖ ≤ √B2.toReal := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : ∫ p, ⟪(hGL n).toLp (G n) p, (hGL n).toLp (G n) p⟫ ∂π = ∫ p, G n p ^ 2 ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [(hGL n).coeFn_toLp] with p hp
      rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [h1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => sq_nonneg _) ((hGm n).pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_mono hB2f.ne (hG2 n)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨g₀, hg₀⟩ := weak_lim 𝒰 hGb
  obtain ⟨g, hgm, hge⟩ := (Lp.aestronglyMeasurable g₀).aemeasurable
  have hgL : MemLp g 2 π := (Lp.memLp g₀).ae_eq hge
  let d : X → ℂ → ℝ := fun x z => g (x, z) * w (x, z) ^ 2 / dc z
  have hdm : Measurable (uncurry d) := (hgm.mul (hw.pow_const 2)).div (dcm.comp measurable_snd)
  have hg2 : ∀ᵐ x ∂μ, Integrable (fun z => g (x, z) ^ 2) ν := ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).1 hgL).prod_right_ae
  -- integrability on the compact sets
  have hKi : ∀ᵐ x ∂μ, ∀ n, IntegrableOn (d x) (KK n) := by
    filter_upwards [ae_all_iff.2 hthin, hg2] with x h1 h2 n
    have i1 : IntegrableOn (fun z => g (x, z) ^ 2) (KK n) := IntegrableOn.mono_set h2 (KK_sub n)
    have hwx : Measurable fun z => w (x, z) := hw.comp measurable_prodMk_left
    have i2 : IntegrableOn (fun z => w (x, z) ^ 4) (KK n) := ⟨(hwx.pow_const 4).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity)]; exact h1 n⟩
    have i3 : IntegrableOn (fun z => dc z * d x z) (KK n) := by
      refine Integrable.mono' (i1.add i2) (((dcm.mul (hdm.comp measurable_prodMk_left))).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
      have h3 : dc z * d x z = g (x, z) * w (x, z) ^ 2 := by
        have := (dc_pos z).ne'
        show dc z * (g (x, z) * w (x, z) ^ 2 / dc z) = _
        field_simp
      show ‖dc z * d x z‖ ≤ g (x, z) ^ 2 + w (x, z) ^ 4
      rw [h3, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (w (x, z)))]
      nlinarith [sq_nonneg (|g (x, z)| - w (x, z) ^ 2), sq_abs (g (x, z)), sq_nonneg (w (x, z) ^ 2), sq_nonneg (g (x, z))]
    have h4 : ContinuousOn (fun z => (dc z)⁻¹) (KK n) := (dc_cont.inv₀ fun z => (dc_pos z).ne').continuousOn
    refine (i3.continuousOn_mul h4 (KK n).isCompact).congr (Eventually.of_forall fun z => ?_)
    show (dc z)⁻¹ * (dc z * d x z) = d x z
    rw [← mul_assoc, inv_mul_cancel₀ (dc_pos z).ne', one_mul]
  have hKn : ∀ O : Set ℂ, IsCompact O → O ⊆ H → ∃ n, O ⊆ KK n := fun O hO hOH => by
    obtain ⟨R, hR⟩ := hO.isBounded.subset_closedBall 0
    rcases O.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, empty_subset _⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hO.exists_isMinOn hne Complex.continuous_im.continuousOn
    have hy : 0 < y₀.im := hOH hy₀
    obtain ⟨n, hn⟩ := exists_nat_ge (max R (1 / y₀.im))
    refine ⟨n, fun z hz => ⟨Metric.closedBall_subset_closedBall (by linarith [le_max_left R (1 / y₀.im)]) (hR hz), ?_⟩⟩
    have h1 := (le_max_right R (1 / y₀.im)).trans hn
    rw [div_le_iff₀ hy] at h1
    have h2 : y₀.im ≤ z.im := hmin hz
    show 1 / (2 * ((n : ℝ) + 1)) ≤ z.im
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨d, hdm, ?_⟩
  -- the two pairings agree
  have key : ∀ φ : HTest, ∀ᵐ x ∂μ, D x φ = ∫ z, d x z * φ z := fun φ => by
    obtain ⟨m, hm⟩ := hKn _ φ.hasCompactSupport.isCompact φ.tsupport_subset
    obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    have hφ0 : ∀ z ∉ (KK m : Set ℂ), φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hm h)
    have hφH : ∀ F : ℂ → ℝ, ∫ z, F z * φ z ∂ν = ∫ z, F z * φ z := fun F =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]
    let I : ℕ → X → ℝ := fun n x => ∫ z, D x (ft n z) * φ z ∂ν
    have hφm : Measurable (φ : ℂ → ℝ) := φ.continuous.measurable
    have hIm : ∀ n, Measurable (I n) := fun n =>
      (((ft_meas n hD).mul (hφm.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
    have hIl : ∀ x, Tendsto (fun n => I n x) atTop (𝓝 (D x φ)) := fun x => by
      refine (ft_lim (D x) φ).congr fun n => ?_
      show _ = ∫ z, D x (ft n z) * φ z ∂ν
      rw [hφH]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    let W : X → ℝ≥0∞ := fun x => ∫⁻ z in KK m, ENNReal.ofReal (w (x, z) ^ 4)
    have hWm : Measurable W := (hw.pow_const 4).ennreal_ofReal.lintegral_prod_right'
    let BR : ℕ → Set X := fun R => {x | W x ≤ R} ∩ ⋂ n, {x | |I n x| ≤ R}
    have hBm : ∀ R, MeasurableSet (BR R) := fun R =>
      (measurableSet_le hWm measurable_const).inter (MeasurableSet.iInter fun n => measurableSet_le (hIm n).abs measurable_const)
    have hall : ∀ᵐ x ∂μ, ∃ R, x ∈ BR R := by
      filter_upwards [hthin m] with x hx
      obtain ⟨b, hb⟩ := (hIl x).bddAbove_range
      obtain ⟨b', hb'⟩ := (hIl x).bddBelow_range
      obtain ⟨R, hR⟩ := ENNReal.exists_nat_gt hx.ne
      obtain ⟨R', hR'⟩ := exists_nat_ge (max b (-b'))
      refine ⟨max R R', hR.le.trans (by exact_mod_cast le_max_left R R'), mem_iInter.2 fun n => ?_⟩
      have h1 : I n x ≤ b := hb ⟨n, rfl⟩
      have h2 : b' ≤ I n x := hb' ⟨n, rfl⟩
      have h3 : (R' : ℝ) ≤ (max R R' : ℕ) := by exact_mod_cast le_max_right R R'
      have h4 : |I n x| ≤ (max R R' : ℕ) :=
        abs_le.2 ⟨neg_le.1 (((neg_le_neg h2).trans (le_max_right b (-b'))).trans (hR'.trans h3)), (h1.trans (le_max_left b (-b'))).trans (hR'.trans h3)⟩
      exact h4
    have hon : ∀ R, ∀ᵐ x ∂μ.restrict (BR R), D x φ = ∫ z, d x z * φ z ∂ν := fun R => by
      -- the test vectors
      have hΞ : ∀ S : Set X, MeasurableSet S → S ⊆ BR R →
          MemLp (fun p : X × ℂ => S.indicator (fun _ => (1 : ℝ)) p.1 * (φ p.2 * w p ^ 2 / dc p.2)) 2 π := fun S hS hSB => by
        obtain ⟨c, hc⟩ := (KK m).isCompact.exists_bound_of_continuousOn (f := fun z => φ z / dc z)
          (φ.continuous.div dc_cont fun z => (dc_pos z).ne').continuousOn
        have hc0 : ∀ z ∉ (KK m : Set ℂ), φ z / dc z = 0 := fun z hz => by rw [hφ0 z hz, zero_div]
        refine mem2 ((measurable_const.indicator hS |>.comp measurable_fst).mul
          (((hφm.comp measurable_snd).mul (hw.pow_const 2)).div (dcm.comp measurable_snd))) ?_
        have h1 : ∀ p : X × ℂ, ENNReal.ofReal ((S.indicator (fun _ => (1 : ℝ)) p.1 * (φ p.2 * w p ^ 2 / dc p.2)) ^ 2) ≤
            S.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * (ENNReal.ofReal (c ^ 2) * (KK m : Set ℂ).indicator (fun z => ENNReal.ofReal (w (p.1, z) ^ 4)) p.2) := by
          rintro ⟨x, z⟩
          by_cases hx : x ∈ S
          · by_cases hz : z ∈ (KK m : Set ℂ)
            · simp only [indicator_of_mem hx, indicator_of_mem hz, one_mul]
              rw [← ENNReal.ofReal_mul (sq_nonneg c)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h2 : (φ z * w (x, z) ^ 2 / dc z) ^ 2 = (φ z / dc z) ^ 2 * w (x, z) ^ 4 := by ring
              rw [h2]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h3 := hc z hz
              rw [Real.norm_eq_abs] at h3
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
            · have h2 : φ z * w (x, z) ^ 2 / dc z = 0 := by rw [hφ0 z hz]; simp
              simp [h2]
          · simp [indicator_of_notMem hx]
        refine (lintegral_mono h1).trans_lt ?_
        have hm1 : Measurable fun p : X × ℂ => S.indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
            (ENNReal.ofReal (c ^ 2) * (KK m : Set ℂ).indicator (fun z => ENNReal.ofReal (w (p.1, z) ^ 4)) p.2) := by
          refine (measurable_const.indicator hS |>.comp measurable_fst).mul (measurable_const.mul ?_)
          have h5 := ((hw.pow_const 4).ennreal_ofReal).indicator (measurable_snd (α := X) (KK m).isCompact.measurableSet)
          convert h5 using 1
          exact (by
            funext p; by_cases hp : p.2 ∈ (KK m : Set ℂ)
            · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Prod.snd ⁻¹' (KK m : Set ℂ) from hp)]
            · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Prod.snd ⁻¹' (KK m : Set ℂ) from hp)])
        rw [hπ, lintegral_prod _ hm1.aemeasurable]
        have h4 : ∀ x, ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) x *
            (ENNReal.ofReal (c ^ 2) * (KK m : Set ℂ).indicator (fun z => ENNReal.ofReal (w (x, z) ^ 4)) z) ∂ν ≤ ENNReal.ofReal (c ^ 2) * R := fun x => by
          by_cases hx : x ∈ S
          · simp only [indicator_of_mem hx, one_mul]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans ?_) _
            rw [lintegral_indicator (KK m).isCompact.measurableSet]
            exact (hSB hx).1
          · simp [indicator_of_notMem hx]
        refine (lintegral_mono h4).trans_lt ?_
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top R)) (measure_lt_top μ _)
      have hin : ∀ {F : X × ℂ → ℝ} (_ : MemLp F 2 π) (S : Set X), MeasurableSet S → S ⊆ BR R →
          Integrable (fun p : X × ℂ => S.indicator (fun _ => (1 : ℝ)) p.1 * (F p * w p ^ 2 / dc p.2 * φ p.2)) π ∧
          ∫ p, F p * (S.indicator (fun _ => (1 : ℝ)) p.1 * (φ p.2 * w p ^ 2 / dc p.2)) ∂π =
            ∫ x in S, ∫ z, F (x, z) * w (x, z) ^ 2 / dc z * φ z ∂ν ∂μ := fun {F} hF S hS hSB => by
        have i1 : Integrable (fun p : X × ℂ => S.indicator (fun _ => (1 : ℝ)) p.1 * (F p * w p ^ 2 / dc p.2 * φ p.2)) π :=
          (hF.integrable_mul (hΞ S hS hSB)).congr (Eventually.of_forall fun p => by simp only [Pi.mul_apply]; ring)
        refine ⟨i1, ?_⟩
        have e : ∀ p : X × ℂ, F p * (S.indicator (fun _ => (1 : ℝ)) p.1 * (φ p.2 * w p ^ 2 / dc p.2)) =
            S.indicator (fun _ => (1 : ℝ)) p.1 * (F p * w p ^ 2 / dc p.2 * φ p.2) := fun p => by ring
        simp only [e]
        rw [hπ, integral_prod _ i1, ← integral_indicator hS]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce
        by_cases hx : x ∈ S
        · simp only [indicator_of_mem hx, one_mul]
        · simp [indicator_of_notMem hx]
      have hbd : ∀ n, ∀ x ∈ BR R, |I n x| ≤ R := fun n x hx => mem_iInter.1 hx.2 n
      have hφR : ∀ x ∈ BR R, |D x φ| ≤ R := fun x hx => le_of_tendsto (hIl x).abs (Eventually.of_forall fun n => hbd n x hx)
      have hDφ : Measurable fun x => D x φ := (LQGMetric.measurable_distOn_apply φ).comp hD
      have j1 : Integrable (fun x => D x φ) (μ.restrict (BR R)) :=
        Integrable.of_bound hDφ.aestronglyMeasurable (R : ℝ) ((ae_restrict_iff' (hBm R)).2 (Eventually.of_forall fun x hx => hφR x hx))
      have j2 : Integrable (fun x => ∫ z, d x z * φ z ∂ν) (μ.restrict (BR R)) := by
        have h1 := (hin hgL (BR R) (hBm R) subset_rfl).1.integral_prod_left
        refine (integrable_indicator_iff (hBm R)).1 (h1.congr (Eventually.of_forall fun x => ?_))
        beta_reduce
        by_cases hx : x ∈ BR R
        · simp only [indicator_of_mem hx, one_mul]; rfl
        · simp [indicator_of_notMem hx]
      refine j1.ae_eq_of_forall_setIntegral_eq _ _ j2 fun S hS _ => ?_
      rw [Measure.restrict_restrict hS]
      set S' := S ∩ BR R
      have hS' : MeasurableSet S' := hS.inter (hBm R)
      have hSB : S' ⊆ BR R := inter_subset_right
      set Ξ := (hΞ S' hS' hSB).toLp _ with hΞd
      have l1 := hg₀ Ξ
      have e1 : ∀ n, ⟪(hGL n).toLp (G n), Ξ⟫ = ∫ x in S', I n x ∂μ := fun n => by
        rw [L2.inner_def, ← show ∫ x in S', ∫ z, G n (x, z) * w (x, z) ^ 2 / dc z * φ z ∂ν ∂μ = ∫ x in S', I n x ∂μ from ?_,
          ← (hin (hGL n) S' hS' hSB).2]
        · refine integral_congr_ae ?_
          filter_upwards [(hGL n).coeFn_toLp, (hΞ S' hS' hSB).coeFn_toLp] with p h1 h2
          rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
        · refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun z => ?_))
          show D x (ft n z) * dc z / w (x, z) ^ 2 * w (x, z) ^ 2 / dc z * φ z = D x (ft n z) * φ z
          have h1 := (dc_pos z).ne'
          have h2 := (hw0 (x, z)).ne'
          field_simp
      have e2 : ⟪g₀, Ξ⟫ = ∫ x in S', ∫ z, d x z * φ z ∂ν ∂μ := by
        rw [L2.inner_def]
        refine Eq.trans ?_ (hin hgL S' hS' hSB).2
        refine integral_congr_ae ?_
        filter_upwards [hge, (hΞ S' hS' hSB).coeFn_toLp] with p h1 h2
        rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
      simp only [e1] at l1
      rw [e2] at l1
      refine tendsto_nhds_unique (Tendsto.mono_left ?_ h𝒰) l1
      refine tendsto_integral_of_dominated_convergence (fun _ => (R : ℝ)) (fun n => (hIm n).aestronglyMeasurable) (integrable_const _)
        (fun n => (ae_restrict_iff' hS').2 (Eventually.of_forall fun x hx => hbd n x (hSB hx))) (Eventually.of_forall hIl)
    have h1 : ∀ᵐ x ∂μ, ∀ R, x ∈ BR R → D x φ = ∫ z, d x z * φ z ∂ν := ae_all_iff.2 fun R => (ae_restrict_iff' (hBm R)).1 (hon R)
    filter_upwards [hall, h1] with x ⟨R, hR⟩ h2
    rw [h2 R hR, hφH]
  filter_upwards [hKi, ae_all_iff.2 fun j => key (LQGMetric.distGen hWin j)] with x h1 h2
  have hloc : LocallyIntegrableOn (d x) (points hWin) :=
    (locallyIntegrableOn_iff (Or.inr hWin.isOpen.isLocallyClosed |>.elim (fun h => h) fun h => h)).2 fun O hOH hO => by
      obtain ⟨n, hn⟩ := hKn O hO hOH
      exact (h1 n).mono_set hn
  refine ⟨hloc, fun φ => ?_⟩
  have h3 : D x = regular hWin (d x) := ext_gen fun j => by rw [h2 j, N25_2.regular_apply hloc]
  rw [h3, N25_2.regular_apply hloc]

end IGBlueprint.Lib.N78_Mli
