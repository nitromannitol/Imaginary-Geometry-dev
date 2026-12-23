import IGBlueprint.Lib.N73_1FinLift
import IGBlueprint.Lib.N81_3FinTri

/-! # Node 81.3: the law of the two canonical stubs with a winding integer

`unroll`: a uniform angle and an integer with the counting measure give Lebesgue measure on the line. `stub_law`: under two independent samples and the
counting measure the outer paths, the phase at `-n` and the displacement `2πj - A(-n) - B(-n)` have the law `outLaw ⊗ uniform ⊗ Lebesgue`, up to the
constant `2π`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS RadTransfer

local instance : Fact (0 < fullTurn) := ⟨fullTurn_pos⟩

theorem phaseAngle_mk {t : ℝ} (ht : t ∈ Ioc 0 fullTurn) : phaseAngle (t : AddCircle fullTurn) = t := by
  unfold phaseAngle
  rw [AddCircle.equivIoc_coe_eq (by rwa [zero_add])]

/-- **An angle and an integer give the line.** -/
theorem unroll {g : ℝ → ℝ≥0∞} (hg : Measurable g) (s : ℝ) (k : AddCircle fullTurn → ℤ) :
    ∫⁻ θ, ∫⁻ j : ℤ, g (fullTurn*j + s - phaseAngle θ + fullTurn*k θ) ∂Measure.count ∂circleAngleLaw = (ENNReal.ofReal fullTurn)⁻¹ * ∫⁻ t, g t := by
  have hT := fullTurn_pos
  have e1 : ∀ θ, ∫⁻ j : ℤ, g (fullTurn*j + s - phaseAngle θ + fullTurn*k θ) ∂Measure.count = ∑' j : ℤ, g (fullTurn*j + (s - phaseAngle θ)) := fun θ => by
    rw [lintegral_count, ← (Equiv.addRight (k θ)).tsum_eq (fun j : ℤ => g (fullTurn*j + (s - phaseAngle θ)))]
    refine tsum_congr fun j => ?_
    congr 1
    rw [Equiv.coe_addRight]
    push_cast; ring
  simp only [e1]
  unfold circleAngleLaw normalize
  rw [lintegral_smul_measure, AddCircle.measure_univ, smul_eq_mul]
  congr 1
  rw [← AddCircle.lintegral_preimage fullTurn 0, zero_add]
  have e2 : ∫⁻ t in Ioc 0 fullTurn, ∑' j : ℤ, g (fullTurn*j + (s - phaseAngle (t : AddCircle fullTurn))) =
      ∫⁻ t in Ioc 0 fullTurn, ∑' j : ℤ, g (fullTurn*j + (s - t)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [phaseAngle_mk ht]
  rw [e2, lintegral_tsum fun j => by fun_prop]
  have h := (isAddFundamentalDomain_Ioc hT 0 volume).lintegral_eq_tsum' (fun t => g (s - t))
  rw [zero_add, lintegral_sub_left_eq_self] at h
  let E : ℤ ≃ AddSubgroup.zmultiples fullTurn := Equiv.ofBijective (codRestrict (fun n : ℤ => n • fullTurn) (AddSubgroup.zmultiples fullTurn) fun n => ⟨n, rfl⟩)
    (Equiv.ofInjective (fun n : ℤ => n • fullTurn) (zsmul_left_strictMono hT).injective).bijective
  rw [h, ← E.tsum_eq]
  refine tsum_congr fun j => lintegral_congr fun t => ?_
  congr 1
  show _ = s - (-(j • fullTurn) + t)
  rw [zsmul_eq_mul]; ring

variable {q ρ μ : ℝ}

/-- The part of the lift of the circle phase which depends on the noise. -/
def cw (q ρ μ s : ℝ) (w : CPath × CPath) : ℝ := phaseIncrement q ρ μ (fun t => bilateralNoise t w) s - ρ*fullTurn/(ρ+2)

/-- The real lift of the circle phase is the angle plus a function of the noise, up to full turns. -/
theorem ph_raw (q ρ μ : ℝ) (x : EntranceSample) (s : ℝ) : ∃ k : ℤ, ph ρ (rawEntranceRay q ρ μ x) s = phaseAngle x.2 + cw q ρ μ s x.1 + fullTurn*k := by
  set X := entranceGap q ρ μ bilateralNoise x.1 with hX
  set a := phaseDriver q ρ μ (phaseAngle x.2) (fun t => bilateralNoise t x.1) X 0
  have h1 : fracTurn a = a - toIocDiv Real.two_pi_pos (-π) a • (2*π) := by
    unfold fracTurn cis
    rw [Complex.arg_exp_mul_I]; rfl
  refine ⟨-toIocDiv Real.two_pi_pos (-π) a, ?_⟩
  rw [ph_apply]
  have h2 : (rawEntranceRay q ρ μ x).U s = phaseDriver q ρ μ (phaseAngle x.2) (fun t => bilateralNoise t x.1) X s + fracTurn a - a := rfl
  have h3 : (rawEntranceRay q ρ μ x).X s = X s := rfl
  rw [h2, h3, h1]
  unfold phaseDriver cw phaseIncrement
  rw [zsmul_eq_mul]
  push_cast
  show _ = _ + fullTurn * _
  unfold fullTurn
  ring

theorem ph_raw_measurable (hρ : -2 < ρ) (s : ℝ) : Measurable fun x => ph ρ (rawEntranceRay q ρ μ x) s := by
  obtain ⟨hU, hX, -⟩ := rawEntranceRay_measurable_paths (q := q) (μ := μ) hρ
  have : (fun x => ph ρ (rawEntranceRay q ρ μ x) s) = fun x => (rawEntranceRay q ρ μ x).U s - ρ * (fullTurn - (rawEntranceRay q ρ μ x).X s)/(ρ+2) :=
    funext fun x => ph_apply _ _ _
  rw [this]
  exact ((measurable_pi_apply s).comp hU).sub (((measurable_const.sub ((measurable_pi_apply s).comp hX)).const_mul _).div_const _)

theorem cis_turn (a : ℝ) (k : ℤ) : cis (a + fullTurn*k) = cis a := by
  unfold cis fullTurn
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

theorem cw_measurable (s : ℝ) : Measurable (cw q ρ μ s) := by
  have := measurable_bilateralNoise s
  unfold cw phaseIncrement
  fun_prop

/-- The outer path and the phase of a stationary ray. -/
theorem ray_piece (q ρ μ : ℝ) (n : ℕ) : Q0.map (fun x => (fut n x.1.1, cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ))))) =
    (W0.map (fut n)).prod uniformPhase := by
  have e : (fun x => (fut n x.1.1, cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ))))) =
      Prod.map (fun w : CPath × CPath => fut n w.1) id ∘ fun x : EntranceSample => (x.1, cis (phaseAngle x.2 + cw q ρ μ (-(n : ℝ)) x.1)) := funext fun x => by
    obtain ⟨k, hk⟩ := ph_raw q ρ μ x (-(n : ℝ))
    show (_, _) = (_, _)
    rw [hk, cis_turn]; rfl
  have hf : Measurable fun w : CPath × CPath => fut n w.1 := (fut_measurable n).comp measurable_fst
  have hm : Measurable fun x : EntranceSample => (x.1, cis (phaseAngle x.2 + cw q ρ μ (-(n : ℝ)) x.1)) :=
    measurable_fst.prodMk (N73_1Fin.measurable_cis.comp ((measurable_phaseAngle.comp measurable_snd).add ((cw_measurable _).comp measurable_fst)))
  rw [e, ← Measure.map_map (hf.prodMap measurable_id) hm, phase_law (cw_measurable _), ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  congr 1
  have h2 : MeasurePreserving (Prod.fst : CPath × CPath → CPath) (W0.prod W0) W0 := measurePreserving_fst
  rw [show (fun w : CPath × CPath => fut n w.1) = fut n ∘ Prod.fst from rfl, ← Measure.map_map (fut_measurable n) measurable_fst, h2.map_eq]

/-- The outer paths, the phase and the displacement of two rays and an integer. -/
def twoObs (q ρ μ μ' : ℝ) (n : ℕ) (x : (EntranceSample × EntranceSample) × ℤ) : (Path × Path) × (ℂ × ℝ) :=
  ((fut n x.1.1.1.1, fut n x.1.2.1.1), (cis (ph ρ (rawEntranceRay q ρ μ x.1.1) (-(n : ℝ))),
    fullTurn*x.2 - ph ρ (rawEntranceRay q ρ μ x.1.1) (-(n : ℝ)) - ph ρ (rawEntranceRay q ρ μ' x.1.2) (-(n : ℝ))))

theorem twoObs_measurable (hρ : -2 < ρ) (μ μ' : ℝ) (n : ℕ) : Measurable (twoObs q ρ μ μ' n) := by
  have h1 : Measurable fun x : (EntranceSample × EntranceSample) × ℤ => ph ρ (rawEntranceRay q ρ μ x.1.1) (-(n : ℝ)) :=
    (ph_raw_measurable hρ _).comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable fun x : (EntranceSample × EntranceSample) × ℤ => ph ρ (rawEntranceRay q ρ μ' x.1.2) (-(n : ℝ)) :=
    (ph_raw_measurable hρ _).comp (measurable_snd.comp measurable_fst)
  have h3 : Measurable fun x : (EntranceSample × EntranceSample) × ℤ => (fut n x.1.1.1.1, fut n x.1.2.1.1) :=
    ((fut_measurable n).comp (by fun_prop)).prodMk ((fut_measurable n).comp (by fun_prop))
  have h5 : Measurable fun x : (EntranceSample × EntranceSample) × ℤ => fullTurn * (x.2 : ℝ) :=
    ((measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp measurable_snd).const_mul _
  exact h3.prodMk ((N73_1Fin.measurable_cis.comp h1).prodMk ((h5.sub h1).sub h2))

/-- **The law of the two stubs with an integer.** -/
theorem stub_law (hρ : -2 < ρ) (μ μ' : ℝ) (n : ℕ) : ((Q0.prod Q0).prod Measure.count).map (twoObs q ρ μ μ' n) =
    (ENNReal.ofReal fullTurn)⁻¹ • (outLaw n).prod (uniformPhase.prod volume) := by
  set c := (ENNReal.ofReal fullTurn)⁻¹
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hF := (hf.comp (twoObs_measurable (q := q) hρ μ μ' n))
  have hF1 : Measurable fun x : EntranceSample × EntranceSample => ∫⁻ j, f (twoObs q ρ μ μ' n (x, j)) ∂Measure.count := hF.lintegral_prod_right'
  rw [lintegral_map hf (twoObs_measurable hρ μ μ' n), lintegral_prod _ (show AEMeasurable (fun x => f (twoObs q ρ μ μ' n x)) _ from hF.aemeasurable),
    lintegral_prod _ hF1.aemeasurable]
  let J : Path × ℂ → ℝ≥0∞ := fun y => ∫⁻ w, (∫⁻ δ, f ((y.1, fut n w), (y.2, δ))) ∂W0
  have hJ0 : Measurable fun x : ((Path × ℂ) × CPath) × ℝ => f ((x.1.1.1, fut n x.1.2), (x.1.1.2, x.2)) := by
    have := fut_measurable n
    exact hf.comp (by fun_prop)
  have hJ1 : Measurable fun x : (Path × ℂ) × CPath => ∫⁻ δ, f ((x.1.1, fut n x.2), (x.1.2, δ)) := hJ0.lintegral_prod_right'
  have hJ : Measurable J := hJ1.lintegral_prod_right'
  have e1 : ∀ x : EntranceSample, ∫⁻ y, ∫⁻ j, f (twoObs q ρ μ μ' n ((x, y), j)) ∂Measure.count ∂Q0 =
      c * J (fut n x.1.1, cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ)))) := fun x => by
    have h1 : Measurable fun y : EntranceSample => ∫⁻ j, f (twoObs q ρ μ μ' n ((x, y), j)) ∂Measure.count := hF1.comp measurable_prodMk_left
    unfold Q0
    rw [lintegral_prod _ h1.aemeasurable]
    have e2 : ∀ w : CPath × CPath, ∫⁻ θ, ∫⁻ j, f (twoObs q ρ μ μ' n ((x, (w, θ)), j)) ∂Measure.count ∂circleAngleLaw =
        c * ∫⁻ δ, f ((fut n x.1.1, fut n w.1), (cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ))), δ)) := fun w => by
      have hg : Measurable fun δ => f ((fut n x.1.1, fut n w.1), (cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ))), δ)) := by fun_prop
      choose k hk using fun θ => ph_raw q ρ μ' (w, θ) (-(n : ℝ))
      rw [← unroll hg (-ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ)) - cw q ρ μ' (-(n : ℝ)) w) (fun θ => -k θ)]
      refine lintegral_congr fun θ => lintegral_congr fun j => ?_
      show f ((_, _), (_, _)) = _
      congr 3
      show fullTurn*j - _ - ph ρ (rawEntranceRay q ρ μ' (w, θ)) (-(n : ℝ)) = _
      rw [hk]
      push_cast; ring
    simp only [e2]
    have h3 : Measurable fun w : CPath => ∫⁻ δ, f ((fut n x.1.1, fut n w), (cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ))), δ)) :=
      hJ1.comp (measurable_const (a := (fut n x.1.1, cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ))))) |>.prodMk measurable_id)
    have h4 : Measurable fun w : CPath × CPath => ∫⁻ δ, f ((fut n x.1.1, fut n w.1), (cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ))), δ)) :=
      h3.comp measurable_fst
    rw [lintegral_const_mul _ h4]
    congr 1
    have h2 : MeasurePreserving (Prod.fst : CPath × CPath → CPath) (W0.prod W0) W0 := measurePreserving_fst
    exact h2.lintegral_comp h3
  have hr : Measurable fun x : EntranceSample => (fut n x.1.1, cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ)))) :=
    ((fut_measurable n).comp (measurable_fst.comp measurable_fst)).prodMk (N73_1Fin.measurable_cis.comp (ph_raw_measurable hρ _))
  simp only [e1]
  have hJr : Measurable fun x : EntranceSample => J (fut n x.1.1, cis (ph ρ (rawEntranceRay q ρ μ x) (-(n : ℝ)))) := hJ.comp hr
  rw [lintegral_const_mul _ hJr, lintegral_smul_measure, smul_eq_mul]
  congr 1
  rw [← lintegral_map hJ hr, ray_piece, lintegral_prod _ hJ.aemeasurable, lintegral_prod _ hf.aemeasurable, outLaw_eq]
  have hK : Measurable fun x : Path × Path => ∫⁻ y, f (x, y) ∂uniformPhase.prod volume := hf.lintegral_prod_right'
  rw [lintegral_prod _ hK.aemeasurable]
  refine lintegral_congr fun g => ?_
  have h5 : Measurable fun x : (ℂ × Path) × ℝ => f ((g, x.1.2), (x.1.1, x.2)) := by fun_prop
  have h6 : Measurable fun x : ℂ × Path => ∫⁻ δ, f ((g, x.2), (x.1, δ)) := h5.lintegral_prod_right'
  have e3 : ∀ ζ : ℂ, J (g, ζ) = ∫⁻ g', (∫⁻ δ, f ((g, g'), (ζ, δ))) ∂W0.map (fut n) := fun ζ => by
    have h7 : Measurable fun g' : Path => ∫⁻ δ, f ((g, g'), (ζ, δ)) := h6.comp (measurable_prodMk_left (x := ζ))
    rw [lintegral_map h7 (fut_measurable n)]
  have e4 : ∀ g' : Path, ∫⁻ y, f ((g, g'), y) ∂uniformPhase.prod volume = ∫⁻ ζ, (∫⁻ δ, f ((g, g'), (ζ, δ))) ∂uniformPhase := fun g' => by
    have : Measurable fun y => f ((g, g'), y) := hf.comp measurable_prodMk_left
    rw [lintegral_prod _ this.aemeasurable]
  simp only [e3, e4]
  exact lintegral_lintegral_swap h6.aemeasurable

end IGBlueprint.Lib.N81_3Fin
