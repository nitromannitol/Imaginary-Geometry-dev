import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N21_3Mart
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N39_1
import IGBlueprint.Lib.KoebeArea
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N5_2W













/-! # Root of node 80.5 (writer x3)

Everything above this line is a copy of `board2/x2/BlockQ2.lean` behind some extra imports. -/

namespace IGBlueprint.Piece

noncomputable section

open MeasureTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal Classical

/-! ## Length and area in a ring -/

theorem radial_cs {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r in Ioo (Real.exp (-a)) 1, F r) ^ 2 ≤
      (∫⁻ r in Ioo (Real.exp (-a)) 1, ENNReal.ofReal r * F r ^ 2) * ENNReal.ofReal a := by
  set l := Real.exp (-a) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hl1 : l < 1 := by rw [hl, Real.exp_lt_one_iff]; linarith
  set ν : Measure ℝ := volume.restrict (Ioo l 1) with hν
  set w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r⁻¹ with hw
  have hwm : Measurable w := ENNReal.measurable_ofReal.comp measurable_inv
  set f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r * F r with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.mul hF
  have hmul : ∀ r ∈ Ioo l 1, w r * ENNReal.ofReal r = 1 := fun r hr => by
    have hr0 : 0 < r := hl0.trans hr.1
    rw [hw]; dsimp only
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hr0.le), inv_mul_cancel₀ hr0.ne', ENNReal.ofReal_one]
  have h1 : ∫⁻ r, f r ∂(ν.withDensity w) = ∫⁻ r in Ioo l 1, F r := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hwm hfm]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [Pi.mul_apply, hf]; dsimp only
    rw [← mul_assoc, hmul r hr, one_mul]
  have h2 : ∫⁻ r, f r ^ 2 ∂(ν.withDensity w) = ∫⁻ r in Ioo l 1, ENNReal.ofReal r * F r ^ 2 := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hwm (hfm.pow_const 2)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [Pi.mul_apply, hf]; dsimp only
    rw [mul_pow, pow_two (ENNReal.ofReal r), mul_assoc, ← mul_assoc (w r), hmul r hr, one_mul]
  have h3 : (ν.withDensity w) univ = ENNReal.ofReal a := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hcont : ContinuousOn (fun r : ℝ => r⁻¹) (Icc l 1) :=
      continuousOn_id.inv₀ fun r hr => (hl0.trans_le hr.1).ne'
    have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo l 1) :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl1.le,
        integral_inv_of_pos hl0 one_pos, one_div, Real.log_inv, hl, Real.log_exp, neg_neg]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact inv_nonneg.2 (hl0.trans hr.1).le
  have h := N39_1.sq_lintegral_le (μ := ν.withDensity w) hfm.aemeasurable
  rwa [h1, h2, h3] at h

theorem polar (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z = ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (circleMap 0 r θ) := by
  have h : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
    simp only [circleMap]; fun_prop
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (circleMap 0 p.1 p.2) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hF.comp h.measurable)
  rw [← Complex.lintegral_comp_polarCoord_symm F, polarCoord_target]
  have e : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := fun p => by
    simp [circleMap, Complex.exp_mul_I]
  simp only [e, smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hm.aemeasurable]

theorem annulus_integral {ρ δ : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ δ) :
    ∫⁻ v in {v : ℂ | ‖v‖ ∈ Ioo ρ δ}, ENNReal.ofReal (‖v‖⁻¹ ^ 2) =
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (δ / ρ)) := by
  have hS : MeasurableSet {v : ℂ | ‖v‖ ∈ Ioo ρ δ} := measurable_norm measurableSet_Ioo
  have hF : Measurable fun v : ℂ => ENNReal.ofReal (‖v‖⁻¹ ^ 2) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.inv.pow_const 2)
  rw [← lintegral_indicator hS, polar _ (hF.indicator hS)]
  have hin : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      ({v : ℂ | ‖v‖ ∈ Ioo ρ δ}).indicator (fun v => ENNReal.ofReal (‖v‖⁻¹ ^ 2)) (circleMap 0 r θ) =
      ENNReal.ofReal (Real.log (δ / ρ)) := by
    intro θ
    have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r *
        ({v : ℂ | ‖v‖ ∈ Ioo ρ δ}).indicator (fun v => ENNReal.ofReal (‖v‖⁻¹ ^ 2)) (circleMap 0 r θ) =
        (Ioo ρ δ).indicator (fun r => ENNReal.ofReal r⁻¹) r := by
      intro r hr
      have hr0 : 0 < r := hr
      have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
      by_cases h : r ∈ Ioo ρ δ
      · rw [indicator_of_mem (show circleMap 0 r θ ∈ {v : ℂ | ‖v‖ ∈ Ioo ρ δ} by
          rw [mem_ofPred_eq, hn]; exact h), indicator_of_mem h, hn,
          ← ENNReal.ofReal_mul hr0.le]
        congr 1
        field_simp
      · rw [indicator_of_notMem (show circleMap 0 r θ ∉ {v : ℂ | ‖v‖ ∈ Ioo ρ δ} by
          rw [mem_ofPred_eq, hn]; exact h), indicator_of_notMem h, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioo,
      inter_eq_left.2 (show Ioo ρ δ ⊆ Ioi 0 from fun x hx => hρ.trans hx.1)]
    have hcont : ContinuousOn (fun r : ℝ => r⁻¹) (Icc ρ δ) :=
      continuousOn_id.inv₀ fun r hr => (hρ.trans_le hr.1).ne'
    have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo ρ δ) :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρδ,
        integral_inv_of_pos hρ (hρ.trans_le hρδ)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact inv_nonneg.2 (hρ.trans hr.1).le
  rw [lintegral_congr hin, setLIntegral_const, Real.volume_Ioo, mul_comm]
  congr 2
  ring

theorem radial_length {s ρ δ ρ' δ' r₁ r₂ θ : ℝ} {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (AnnularCut.ring s)) (hρ : 0 < ρ) (h1 : ρ < ρ') (h2 : ρ' < δ')
    (h3 : δ' < δ) (hr1 : Real.exp (-s) < r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ < 1)
    (ha : ‖g (circleMap 0 r₁ θ)‖ ≤ ρ') (hb : δ' ≤ ‖g (circleMap 0 r₂ θ)‖) :
    ENNReal.ofReal (Real.log δ' - Real.log ρ') ≤
      ∫⁻ r in Ioo (Real.exp (-s)) 1,
        ({w : ℂ | w ∈ AnnularCut.ring s ∧ ‖g w‖ ∈ Ioo ρ δ}).piecewise
          (fun w => ENNReal.ofReal (‖deriv g w‖ / ‖g w‖)) 0 (circleMap 0 r θ) := by
  have hopen : IsOpen (AnnularCut.ring s) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hl0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hρ'0 : 0 < ρ' := hρ.trans h1
  have hring : ∀ r ∈ Icc r₁ r₂, circleMap 0 r θ ∈ AnnularCut.ring s := by
    intro r hr
    have hr0 : 0 < r := hl0.trans (hr1.trans_le hr.1)
    have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
    exact ⟨by rw [hn]; exact hr1.trans_le hr.1, by rw [hn]; exact hr.2.trans_lt hr2⟩
  have hγ : Continuous fun r : ℝ => circleMap 0 r θ := by
    simp only [circleMap]; fun_prop
  set h : ℝ → ℝ := fun r => ‖g (circleMap 0 r θ)‖ with hh
  have hcont : ContinuousOn h (Icc r₁ r₂) :=
    (hd.continuousOn.comp hγ.continuousOn hring).norm
  -- the last time at most `ρ'`
  set A := Icc r₁ r₂ ∩ h ⁻¹' Iic ρ' with hA
  have hAc : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hAne : A.Nonempty := ⟨r₁, ⟨le_rfl, h12⟩, ha⟩
  have hAbd : BddAbove A := ⟨r₂, fun x hx => hx.1.2⟩
  have hra : sSup A ∈ A := hAc.csSup_mem hAne hAbd
  set ra := sSup A with hradef
  have hsub1 : Icc ra r₂ ⊆ Icc r₁ r₂ := Icc_subset_Icc hra.1.1 le_rfl
  set B := Icc ra r₂ ∩ h ⁻¹' Ici δ' with hB
  have hBc : IsClosed B := (hcont.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hBne : B.Nonempty := ⟨r₂, ⟨hra.1.2, le_rfl⟩, hb⟩
  have hBbd : BddBelow B := ⟨ra, fun x hx => hx.1.1⟩
  have hrb : sInf B ∈ B := hBc.csInf_mem hBne hBbd
  set rb := sInf B with hrbdef
  have hab : ra < rb := by
    rcases hrb.1.1.lt_or_eq with hlt | heq
    · exact hlt
    · have h4 : h rb ≤ ρ' := heq ▸ hra.2
      have h5 : δ' ≤ h rb := hrb.2
      linarith
  have hsub : Icc ra rb ⊆ Icc r₁ r₂ := Icc_subset_Icc hra.1.1 hrb.1.2
  have hmid : ∀ r ∈ Ioo ra rb, ρ' ≤ h r ∧ h r ≤ δ' := by
    intro r hr
    have hr12 : r ∈ Icc r₁ r₂ := hsub (Ioo_subset_Icc_self hr)
    constructor
    · by_contra hn
      have : r ∈ A := ⟨hr12, (not_le.1 hn).le⟩
      exact absurd (le_csSup hAbd this) (not_le.2 hr.1)
    · by_contra hn
      have : r ∈ B := ⟨⟨hr.1.le, hr12.2⟩, (not_le.1 hn).le⟩
      exact absurd (csInf_le hBbd this) (not_le.2 hr.2)
  have hcl : closure (Ioo ra rb) = Icc ra rb := closure_Ioo hab.ne
  have hcab : ContinuousOn h (Icc ra rb) := hcont.mono hsub
  have hlow : ∀ r ∈ Icc ra rb, ρ' ≤ h r := fun r hr =>
    le_on_closure (fun x hx => (hmid x hx).1) continuousOn_const (hcl ▸ hcab) (hcl ▸ hr)
  have hup : ∀ r ∈ Icc ra rb, h r ≤ δ' := fun r hr =>
    le_on_closure (fun x hx => (hmid x hx).2) (hcl ▸ hcab) continuousOn_const (hcl ▸ hr)
  have hha : h ra = ρ' := le_antisymm hra.2 (hlow ra ⟨le_rfl, hab.le⟩)
  have hhb : h rb = δ' := le_antisymm (hup rb ⟨hab.le, le_rfl⟩) hrb.2
  set φ : ℝ → ℝ := fun r => ‖deriv g (circleMap 0 r θ)‖ / h r with hφ
  have hφc : ContinuousOn φ (Icc ra rb) := by
    refine ContinuousOn.div ?_ hcab fun r hr => (hρ'0.trans_le (hlow r hr)).ne'
    exact ((hd.deriv hopen).continuousOn.comp hγ.continuousOn
      fun r hr => hring r (hsub hr)).norm
  set v : ℝ → ℝ := fun r => Real.log (h r ^ 2) / 2 with hv
  have hvlog : ∀ r, v r = Real.log (h r) := fun r => by
    simp only [hv, Real.log_pow]; push_cast; ring
  have hvc : ContinuousOn v (Icc ra rb) :=
    ((hcab.pow 2).log fun r hr => (pow_pos (hρ'0.trans_le (hlow r hr)) 2).ne').div_const 2
  have hle : v rb - v ra ≤ ∫ r in ra..rb, φ r := by
    have hder : ∀ r ∈ Ioo ra rb, ∃ d, HasDerivAt v d r ∧ d ≤ φ r := by
      intro r hr
      have hr' := Ioo_subset_Icc_self hr
      have hmem := hring r (hsub hr')
      have hpos : 0 < h r := hρ'0.trans_le (hlow r hr')
      have hγd : HasDerivAt (fun r : ℝ => circleMap 0 r θ) (Complex.exp (θ * Complex.I)) r := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (θ * Complex.I)))
        simpa [circleMap] using this
      have hg : HasDerivAt g (deriv g (circleMap 0 r θ)) (circleMap 0 r θ) :=
        (hd.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
      have hcomp : HasDerivAt (fun r : ℝ => g (circleMap 0 r θ))
          (deriv g (circleMap 0 r θ) * Complex.exp (θ * Complex.I)) r :=
        (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hγd |>.congr_deriv (by
          simp [mul_comm])
      have hsq := hcomp.norm_sq
      have hlog := (hsq.log (pow_pos hpos 2).ne').div_const 2
      refine ⟨_, hlog, ?_⟩
      have hinner := real_inner_le_norm (g (circleMap 0 r θ))
        (deriv g (circleMap 0 r θ) * Complex.exp (θ * Complex.I))
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at hinner
      change _ ≤ h r * ‖deriv g (circleMap 0 r θ)‖ at hinner
      change 2 * inner ℝ (g (circleMap 0 r θ))
        (deriv g (circleMap 0 r θ) * Complex.exp (θ * Complex.I)) / h r ^ 2 / 2 ≤
        ‖deriv g (circleMap 0 r θ)‖ / h r
      rw [div_le_iff₀ two_pos, div_le_iff₀ (pow_pos hpos 2)]
      have e : ‖deriv g (circleMap 0 r θ)‖ / h r * 2 * h r ^ 2 =
          2 * (h r * ‖deriv g (circleMap 0 r θ)‖) := by
        field_simp
      rw [e]
      linarith
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab.le hvc
      (g' := fun r => deriv v r) (fun r hr => ?_) (hφc.integrableOn_Icc) (fun r hr => ?_)
    · obtain ⟨d, hd', _⟩ := hder r hr
      exact (hd'.differentiableAt.hasDerivAt).hasDerivWithinAt
    · obtain ⟨d, hd', hdle⟩ := hder r hr
      rwa [hd'.deriv]
  rw [hvlog, hvlog, hha, hhb] at hle
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  have hint : IntegrableOn φ (Ioo ra rb) := hφc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h0 : 0 ≤ᵐ[volume.restrict (Ioo ra rb)] φ :=
    Eventually.of_forall fun r => div_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint h0]
  have hIoo : Ioo ra rb ⊆ Ioo (Real.exp (-s)) 1 := fun r hr =>
    ⟨hr1.trans_le (hra.1.1.trans hr.1.le), hr.2.trans_le hrb.1.2 |>.trans hr2⟩
  refine le_trans (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_).le
    (lintegral_mono_set hIoo)
  have hr' := Ioo_subset_Icc_self hr
  have hmemS : circleMap 0 r θ ∈ {w : ℂ | w ∈ AnnularCut.ring s ∧ ‖g w‖ ∈ Ioo ρ δ} :=
    ⟨hring r (hsub hr'), h1.trans_le (hlow r hr'), (hup r hr').trans_lt h3⟩
  rw [piecewise_eq_of_mem _ _ _ hmemS]

theorem ring_bound {s ρ δ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (g : ℂ → ℂ)
    (hd : DifferentiableOn ℂ g (AnnularCut.ring s)) (hi : InjOn g (AnnularCut.ring s))
    (hends : ∀ θ ρ' δ' : ℝ, ρ < ρ' → δ' < δ → ∃ r₁ r₂ : ℝ, Real.exp (-s) < r₁ ∧ r₁ ≤ r₂ ∧ r₂ < 1 ∧
      ‖g (circleMap 0 r₁ θ)‖ ≤ ρ' ∧ δ' ≤ ‖g (circleMap 0 r₂ θ)‖) :
    δ ≤ ρ * Real.exp (4 * s) := by
  by_contra hcon
  rw [not_le] at hcon
  have hδ : 0 < δ := (mul_pos hρ (Real.exp_pos _)).trans hcon
  set L := Real.log (δ / ρ) with hL
  have hL4 : 4 * s < L := by
    rw [hL, Real.lt_log_iff_exp_lt (div_pos hδ hρ), lt_div_iff₀ hρ, mul_comm]
    exact hcon
  have hL0 : 0 < L := lt_trans (by linarith) hL4
  have hρδ : ρ < δ := by
    have := (Real.log_pos_iff (div_pos hδ hρ).le).1 (hL ▸ hL0)
    rwa [one_lt_div hρ] at this
  set ρ' := ρ * Real.exp (L / 4) with hρ'
  set δ' := δ * Real.exp (-(L / 4)) with hδ'
  have h1 : ρ < ρ' := lt_mul_of_one_lt_right hρ (Real.one_lt_exp_iff.2 (by linarith))
  have h3 : δ' < δ := mul_lt_of_lt_one_right hδ (Real.exp_lt_one_iff.2 (by linarith))
  have hlog : Real.log δ' - Real.log ρ' = L / 2 := by
    rw [hρ', hδ', Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_mul hρ.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp, hL, Real.log_div hδ.ne' hρ.ne']
    ring
  have h2 : ρ' < δ' := by
    have hpos : 0 < Real.log δ' - Real.log ρ' := by rw [hlog]; linarith
    exact (Real.log_lt_log_iff (mul_pos hρ (Real.exp_pos _)) (mul_pos hδ (Real.exp_pos _))).1
      (by linarith)
  have hopen : IsOpen (AnnularCut.ring s) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  set A := {w : ℂ | w ∈ AnnularCut.ring s ∧ ‖g w‖ ∈ Ioo ρ δ} with hA
  have hAo : IsOpen A := by
    have : A = AnnularCut.ring s ∩ (fun w => ‖g w‖) ⁻¹' Ioo ρ δ := rfl
    rw [this]
    exact hd.continuousOn.norm.isOpen_inter_preimage hopen isOpen_Ioo
  have hAs : A ⊆ AnnularCut.ring s := fun w hw => hw.1
  set F : ℂ → ℝ≥0∞ := A.piecewise (fun w => ENNReal.ofReal (‖deriv g w‖ / ‖g w‖)) 0 with hF
  have hFm : Measurable F := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hAo.measurableSet
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    exact (((hd.deriv hopen).continuousOn.mono hAs).norm).div (hd.continuousOn.mono hAs).norm
      fun w hw => (hρ.trans hw.2.1).ne'
  have hγ : ∀ θ : ℝ, Measurable fun r : ℝ => F (circleMap 0 r θ) := fun θ => by
    have : Continuous fun r : ℝ => circleMap 0 r θ := by simp only [circleMap]; fun_prop
    exact hFm.comp this.measurable
  have hθ : ∀ θ : ℝ, ENNReal.ofReal ((L / 2) ^ 2) ≤
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (circleMap 0 r θ) ^ 2) * ENNReal.ofReal s := by
    intro θ
    obtain ⟨r₁, r₂, hr1, h12, hr2, ha, hb⟩ := hends θ ρ' δ' h1 h3
    have hlen := radial_length (s := s) (ρ := ρ) (δ := δ) hd hρ h1 h2 h3 hr1 h12 hr2 ha hb
    rw [hlog] at hlen
    rw [ENNReal.ofReal_pow (by linarith)]
    refine (pow_le_pow_left₀ zero_le hlen 2).trans ((radial_cs hs _ (hγ θ)).trans ?_)
    refine mul_le_mul_left ?_ _
    exact lintegral_mono_set fun r hr => (Real.exp_pos _).trans hr.1
  have hsum : ENNReal.ofReal ((L / 2) ^ 2) * ENNReal.ofReal (2 * π) ≤
      (∫⁻ z, F z ^ 2) * ENNReal.ofReal s := by
    have hvol : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by
      rw [Real.volume_Ioo]; congr 1; ring
    rw [← hvol, ← setLIntegral_const, polar _ (hFm.pow_const 2),
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hθ
  have harea : ∫⁻ z, F z ^ 2 ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal L := by
    have e1 : ∫⁻ z, F z ^ 2 = ∫⁻ z in A, ENNReal.ofReal (‖deriv g z‖ ^ 2) *
        ENNReal.ofReal (‖g z‖⁻¹ ^ 2) := by
      rw [← lintegral_indicator hAo.measurableSet]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz, hF, piecewise_eq_of_mem _ _ _ hz,
          ← ENNReal.ofReal_pow (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        ring
      · rw [indicator_of_notMem hz, hF, piecewise_eq_of_notMem _ _ _ hz, Pi.zero_apply]
        exact zero_pow two_ne_zero
    let D : ℂ → ℂ →L[ℝ] ℂ := fun z =>
      LinearMap.toContinuousLinearMap (Algebra.lmul ℝ ℂ (deriv g z) : ℂ →ₗ[ℝ] ℂ)
    have hder : ∀ z ∈ A, HasFDerivWithinAt g (D z) A z := by
      intro z hz
      have hf := (hd.differentiableAt (hopen.mem_nhds (hAs hz))).hasDerivAt.hasFDerivAt
      have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g z)).restrictScalars ℝ =
          D z := by
        ext w
        change w * deriv g z = deriv g z * w
        exact mul_comm _ _
      exact (heq ▸ hf.restrictScalars ℝ).hasFDerivWithinAt
    have e2 : ∫⁻ z in A, ENNReal.ofReal (‖deriv g z‖ ^ 2) * ENNReal.ofReal (‖g z‖⁻¹ ^ 2) =
        ∫⁻ v in g '' A, ENNReal.ofReal (‖v‖⁻¹ ^ 2) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAo.measurableSet hder
        (hi.mono hAs) (fun v => ENNReal.ofReal (‖v‖⁻¹ ^ 2))]
      refine setLIntegral_congr_fun hAo.measurableSet fun z _ => ?_
      change _ = ENNReal.ofReal |LinearMap.det (Algebra.lmul ℝ ℂ (deriv g z))| * _
      rw [KoebeArea.det_complex_lmul, abs_of_nonneg (sq_nonneg _)]
    rw [e1, e2, hL, ← annulus_integral hρ hρδ.le]
    refine lintegral_mono_set ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hfin : ENNReal.ofReal ((L / 2) ^ 2) * ENNReal.ofReal (2 * π) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal L * ENNReal.ofReal s :=
    hsum.trans (mul_le_mul_left harea _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have hπ := Real.pi_pos
  have h5 : L * L ≤ L * (4 * s) := by
    have h6 : (L * L) * (π / 2) ≤ (L * (4 * s)) * (π / 2) := by
      have e3 : (L / 2) ^ 2 * (2 * π) = (L * L) * (π / 2) := by ring
      have e4 : 2 * π * L * s = (L * (4 * s)) * (π / 2) := by ring
      rwa [e3, e4] at hfin
    exact le_of_mul_le_mul_right h6 (by positivity)
  exact absurd (le_of_mul_le_mul_left h5 hL0) (not_le.2 hL4)

/-! ## The cut of level 0 cannot end early -/

theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_inj : Function.Injective pt := OnePoint.coe_injective

theorem time_lower {M : OuterObservation} (hM : M.good) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ I : AnnularCut, I.marked → I.outer = M → ∀ e : PlaneRay,
      e.geometricTo I.time → I.stub.trace = pt '' e.trace I.time →
      Real.log (QuantumZipper.CA.Koebe.koebeCovConst * δ) - 4 * I.modulus ≤ I.time := by
  have hchart : Extended M.diskChart disc M.region := hM.2.2.2.1
  have hMo : IsOpen M.region := hchart.1.2.1.1
  have hMc : IsConnected M.region := hchart.1.2.1.2
  have h00 : pt 0 ∈ M.region := by
    have h := hchart.1.2.2.1.mapsTo (show pt 0 ∈ disc from ⟨0, mem_ball_self one_pos, rfl⟩)
    rwa [hM.2.2.1] at h
  have hpole : pole ∉ M.region := by
    intro h
    have hsub : M.region ⊆ (M.paths.1.trace ∪ M.paths.2.trace)ᶜ := connectedComponentIn_subset _ _
    refine hsub h (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hM.1⟩)
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 (hMo.preimage OnePoint.continuous_coe) 0 h00
  refine ⟨ε / 2, half_pos hε, ?_⟩
  set δ := ε / 2 with hδdef
  have hδ0 : 0 < δ := half_pos hε
  have hball : ∀ v : ℂ, ‖v‖ ≤ δ → pt v ∈ M.region := fun v hv =>
    hεb (mem_ball_zero_iff.2 (lt_of_le_of_lt hv (half_lt_self hε)))
  intro I hI hIM e he htr
  set c := QuantumZipper.CA.Koebe.koebeCovConst with hc
  have hc0 : 0 < c := QuantumZipper.CA.Koebe.koebeCovConst_pos
  set s := I.modulus with hsdef
  set T := I.time with hTdef
  have hs : 0 < s := hI.2.2.2.1
  set ρ := Real.exp T / c with hρdef
  have hρ : 0 < ρ := div_pos (Real.exp_pos _) hc0
  have hrec : reciprocalDisk (e.trace T) T (e.inv T) := ((he.2.2.2 T le_rfl).2.1).1
  have hfill : I.fill = (unboundedComp (e.trace T))ᶜ := by
    unfold AnnularCut.fill unboundedComp
    rw [htr]
  have hfar : ∀ z : ℂ, ρ < ‖z‖ → pt z ∈ unboundedComp (e.trace T) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := hρ.trans hz
    have hδ' : ‖z‖⁻¹ < c * Real.exp (-T) := by
      rw [inv_lt_iff_one_lt_mul₀ hz0]
      rw [hρdef, div_lt_iff₀ hc0] at hz
      have h1 : Real.exp (-T) * Real.exp T = 1 := by
        rw [← Real.exp_add]; simp
      have h2 := mul_lt_mul_of_pos_left hz (Real.exp_pos (-T))
      rw [h1] at h2
      linarith [show Real.exp (-T) * (‖z‖ * c) = c * Real.exp (-T) * ‖z‖ by ring]
    have h := N21_3.closedBall_subset_recipImage_koebe hrec hδ'
    obtain ⟨w, hw, hwz⟩ := h (show z⁻¹ ∈ closedBall (0 : ℂ) ‖z‖⁻¹ by
      rw [mem_closedBall_zero_iff, norm_inv])
    have hz1 : z ≠ 0 := norm_pos_iff.1 hz0
    have hv : value (e.inv T (pt w)) = z := by
      have h3 : (value (e.inv T (pt w)))⁻¹ = z⁻¹ := by
        rw [← hwz]; exact (N74_1Ray.value_invert _).symm
      exact inv_injective h3
    have hne : e.inv T (pt w) ≠ pole := by
      intro h0
      rw [h0] at hv
      exact hz1 hv.symm
    have hmem := hrec.1.1.2.2.1.mapsTo (show pt w ∈ disc from ⟨w, hw, rfl⟩)
    rwa [← pt_value hne, hv] at hmem
  have hpoleU : pole ∈ unboundedComp (e.trace T) := by
    refine mem_connectedComponentIn ?_
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hfillρ : I.fill ⊆ pt '' closedBall 0 ρ := by
    intro p hp
    rw [hfill] at hp
    have hpne : p ≠ pole := fun h => hp (h ▸ hpoleU)
    refine ⟨value p, ?_, pt_value hpne⟩
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hp (pt_value hpne ▸ hfar _ (not_le.1 h))
  have h0fill : pt 0 ∈ I.fill := by
    intro h
    have h1 := connectedComponentIn_subset _ _ h
    exact h1 (htr ▸ ⟨0, mem_insert _ _, rfl⟩)
  have hfillM : I.fill ⊆ M.region := hIM ▸ hI.2.1
  have hfillc : IsClosed I.fill := hI.2.2.1.isClosed
  have hmap : Extended I.map (pt '' AnnularCut.ring s) I.region := hI.2.2.2.2.1
  have hreg : I.region = M.region \ I.fill := by rw [← hIM]; rfl
  have hropen : IsOpen (AnnularCut.ring s) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  set l := Real.exp (-s) with hldef
  have hl0 : 0 < l := Real.exp_pos _
  have hl1 : l < 1 := by rw [hldef, Real.exp_lt_one_iff]; linarith
  set g : ℂ → ℂ := fun w => value (I.map (pt w)) with hg
  have hmapsR : ∀ w ∈ AnnularCut.ring s, I.map (pt w) ∈ I.region := fun w hw =>
    hmap.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have hne : ∀ w ∈ AnnularCut.ring s, I.map (pt w) ≠ pole := by
    intro w hw h
    have := hmapsR w hw
    rw [h, hreg] at this
    exact hpole this.1
  have hptg : ∀ w ∈ AnnularCut.ring s, pt (g w) = I.map (pt w) := fun w hw => pt_value (hne w hw)
  have hgd : DifferentiableOn ℂ g (AnnularCut.ring s) := fun w hw =>
    (hmap.1.2.2.2.2 w ⟨w, hw, rfl⟩ (hne w hw)).differentiableWithinAt
  have hgi : InjOn g (AnnularCut.ring s) := by
    intro w hw w' hw' h
    refine pt_inj (hmap.1.2.2.1.injOn ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩ ?_)
    rw [← hptg w hw, ← hptg w' hw', h]
  -- points of the closed ring in polar form
  have hγc : ∀ θ : ℝ, Continuous fun r : ℝ => pt (circleMap 0 r θ) := fun θ => by
    have : Continuous fun r : ℝ => circleMap 0 r θ := by simp only [circleMap]; fun_prop
    exact OnePoint.continuous_coe.comp this
  have hnγ : ∀ (θ r : ℝ), 0 ≤ r → ‖circleMap 0 r θ‖ = r := fun θ r hr => by
    rw [norm_circleMap_zero, abs_of_nonneg hr]
  have hγr : ∀ θ : ℝ, ∀ r ∈ Ioo l 1, circleMap 0 r θ ∈ AnnularCut.ring s := by
    intro θ r hr
    have hn := hnγ θ r (hl0.trans hr.1).le
    exact ⟨by rw [hn]; exact hr.1, by rw [hn]; exact hr.2⟩
  have hclo : ∀ θ : ℝ, ∀ r ∈ Icc l 1, pt (circleMap 0 r θ) ∈ closure (pt '' AnnularCut.ring s) := by
    intro θ r hr
    have h : MapsTo (fun r : ℝ => pt (circleMap 0 r θ)) (Ioo l 1) (pt '' AnnularCut.ring s) :=
      fun x hx => ⟨_, hγr θ x hx, rfl⟩
    exact h.closure (hγc θ) (by rw [closure_Ioo hl1.ne]; exact hr)
  have hlim : ∀ θ : ℝ, ∀ r₀ ∈ Icc l 1,
      Tendsto (fun r => I.map (pt (circleMap 0 r θ))) (𝓝[Ioo l 1] r₀)
        (𝓝 (I.map (pt (circleMap 0 r₀ θ)))) := by
    intro θ r₀ hr₀
    have h1 : ContinuousOn (fun r => I.map (pt (circleMap 0 r θ))) (Icc l 1) :=
      hmap.2.comp (hγc θ).continuousOn fun r hr => hclo θ r hr
    exact (h1 r₀ hr₀).mono Ioo_subset_Icc_self
  -- boundary points are not sent into the region
  have hbdry : ∀ θ r₀ : ℝ, (r₀ = l ∨ r₀ = 1) → I.map (pt (circleMap 0 r₀ θ)) ∉ I.region := by
    intro θ r₀ hr₀ hy
    have hr₀m : r₀ ∈ Icc l 1 := by
      rcases hr₀ with h | h <;> rw [h]
      exacts [⟨le_rfl, hl1.le⟩, ⟨hl1.le, le_rfl⟩]
    obtain ⟨_, ⟨w, hw, rfl⟩, hwy⟩ := hmap.1.2.2.1.surjOn hy
    set ζ := circleMap 0 r₀ θ with hζ
    have hnζ : ‖ζ‖ = r₀ := hnγ θ r₀ (hl0.le.trans hr₀m.1)
    set a := min (‖w‖ - l) (1 - ‖w‖) / 2 with ha
    have ha0 : 0 < a := half_pos (lt_min (sub_pos.2 hw.1) (sub_pos.2 hw.2))
    have haw : 2 * a ≤ ‖w‖ - l := by rw [ha]; linarith [min_le_left (‖w‖ - l) (1 - ‖w‖)]
    have haw' : 2 * a ≤ 1 - ‖w‖ := by rw [ha]; linarith [min_le_right (‖w‖ - l) (1 - ‖w‖)]
    have hsub : ball w a ⊆ AnnularCut.ring s := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have h1 := norm_sub_norm_le z w
      have h2 := norm_sub_norm_le w z
      rw [norm_sub_rev] at h2
      exact ⟨show l < ‖z‖ by linarith, show ‖z‖ < 1 by linarith⟩
    have hO : IsOpen (g '' ball w a) :=
      QuantumZipper.CA.isOpen_image_of_injOn hropen hgd hgi isOpen_ball hsub
    have hmem : I.map (pt ζ) ∈ pt '' (g '' ball w a) := by
      refine ⟨g w, ⟨w, mem_ball_self ha0, rfl⟩, ?_⟩
      rw [hptg w hw, hwy]
    have hev := (hlim θ r₀ hr₀m).eventually ((OnePoint.isOpenMap_coe _ hO).mem_nhds hmem)
    have hnear : ∀ᶠ r in 𝓝[Ioo l 1] r₀, dist (circleMap 0 r θ) ζ < a := by
      have hc1 : Continuous fun r : ℝ => dist (circleMap 0 r θ) ζ := by
        have : Continuous fun r : ℝ => circleMap 0 r θ := by simp only [circleMap]; fun_prop
        exact this.dist continuous_const
      have : ∀ᶠ r in 𝓝 r₀, dist (circleMap 0 r θ) ζ < a :=
        hc1.continuousAt.eventually_lt_const (show dist ζ ζ < a by rw [dist_self]; exact ha0)
      exact this.filter_mono nhdsWithin_le_nhds
    have : (𝓝[Ioo l 1] r₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hl1.ne]; exact hr₀m
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ((hev.and hnear).and self_mem_nhdsWithin).exists
    obtain ⟨_, ⟨z', hz', rfl⟩, hz'e⟩ := h1
    have hzr := hγr θ r h3
    have hgz : g z' = g (circleMap 0 r θ) := pt_inj (hz'e.trans (hptg _ hzr).symm)
    have hz'z := hgi (hsub hz') hzr hgz
    rw [hz'z, mem_ball] at hz'
    have h4 : dist ζ w < 2 * a := by
      have := dist_triangle ζ (circleMap 0 r θ) w
      rw [dist_comm ζ (circleMap 0 r θ)] at this
      linarith
    rw [dist_eq_norm] at h4
    rcases hr₀ with h | h
    · have := norm_sub_norm_le w ζ
      rw [norm_sub_rev, hnζ, h] at this
      linarith
    · have := norm_sub_norm_le ζ w
      rw [hnζ, h] at this
      linarith
  -- each boundary circle goes into one of the two boundary pieces
  have hcircle : ∀ r₀ : ℝ, (r₀ = l ∨ r₀ = 1) →
      (∀ θ : ℝ, I.map (pt (circleMap 0 r₀ θ)) ∈ I.fill) ∨
      (∀ θ : ℝ, I.map (pt (circleMap 0 r₀ θ)) ∉ M.region) := by
    intro r₀ hr₀
    have hr₀m : r₀ ∈ Icc l 1 := by
      rcases hr₀ with h | h <;> rw [h]
      exacts [⟨le_rfl, hl1.le⟩, ⟨hl1.le, le_rfl⟩]
    set S := range fun θ : ℝ => I.map (pt (circleMap 0 r₀ θ)) with hS
    have hSp : IsPreconnected S := by
      refine isPreconnected_range (hmap.2.comp_continuous ?_ fun θ => hclo θ r₀ hr₀m)
      exact OnePoint.continuous_coe.comp (continuous_circleMap 0 r₀)
    have hsub : S ⊆ I.fill ∪ M.regionᶜ := by
      rintro _ ⟨θ, rfl⟩
      by_cases h : I.map (pt (circleMap 0 r₀ θ)) ∈ M.region
      · refine Or.inl (by_contra fun hn => hbdry θ r₀ hr₀ ?_)
        rw [hreg]; exact ⟨h, hn⟩
      · exact Or.inr h
    have hdis : S ∩ (I.fill ∩ M.regionᶜ) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro p ⟨_, hp, hp'⟩
      exact hp' (hfillM hp)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hSp I.fill M.regionᶜ hfillc
      hMo.isClosed_compl hsub hdis with h | h
    · exact Or.inl fun θ => h ⟨θ, rfl⟩
    · exact Or.inr fun θ => h ⟨θ, rfl⟩
  have h1c : circleMap 0 1 0 = 1 := by simp [circleMap]
  have houter : ∀ θ : ℝ, I.map (pt (circleMap 0 1 θ)) ∉ M.region := by
    rcases hcircle 1 (Or.inr rfl) with h | h
    swap
    · exact h
    exfalso
    have hy : I.map (pt (circleMap 0 1 0)) ∈ M.region := hfillM (h 0)
    obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hu₀y⟩ := hchart.1.2.2.1.surjOn hy
    set k : ℂ → ℂ := localCoord M.diskChart with hk
    have hDo : IsOpen D := isOpen_ball
    have hkne : ∀ u ∈ D, M.diskChart (pt u) ≠ pole := by
      intro u hu h0
      have := hchart.1.2.2.1.mapsTo (show pt u ∈ disc from ⟨u, hu, rfl⟩)
      rw [h0] at this
      exact hpole this
    have hptk : ∀ u ∈ D, pt (k u) = M.diskChart (pt u) := fun u hu => pt_value (hkne u hu)
    have hkd : DifferentiableOn ℂ k D := fun u hu =>
      (hchart.1.2.2.2.2 u ⟨u, hu, rfl⟩ (hkne u hu)).differentiableWithinAt
    have hki : InjOn k D := by
      intro u hu u' hu' h0
      refine pt_inj (hchart.1.2.2.1.injOn ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩ ?_)
      rw [← hptk u hu, ← hptk u' hu', h0]
    have hu₀1 : ‖u₀‖ < 1 := mem_ball_zero_iff.1 hu₀
    set a := (1 - ‖u₀‖) / 2 with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    have hsub : ball u₀ a ⊆ D := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      have := norm_sub_norm_le z u₀
      exact mem_ball_zero_iff.2 (by linarith)
    have hO : IsOpen (k '' ball u₀ a) :=
      QuantumZipper.CA.isOpen_image_of_injOn hDo hkd hki isOpen_ball hsub
    have hmem : I.map (pt (circleMap 0 1 0)) ∈ pt '' (k '' ball u₀ a) := by
      refine ⟨k u₀, ⟨u₀, mem_ball_self ha0, rfl⟩, ?_⟩
      rw [hptk u₀ hu₀, hu₀y]
    have hev := (hlim 0 1 ⟨hl1.le, le_rfl⟩).eventually
      ((OnePoint.isOpenMap_coe _ hO).mem_nhds hmem)
    have : (𝓝[Ioo l 1] (1 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hl1.ne]; exact ⟨hl1.le, le_rfl⟩
    have htend : Tendsto (fun r : ℝ => ((s + Real.log r : ℝ) : ℂ)) (𝓝[Ioo l 1] (1 : ℝ))
        (𝓝[I.openStrip] ((s : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : ContinuousAt (fun r : ℝ => ((s + Real.log r : ℝ) : ℂ)) 1 :=
          Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.add (Real.continuousAt_log one_ne_zero))
        have h2 := h1.tendsto
        simp only [Real.log_one, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr0 : 0 < r := hl0.trans hr.1
        have h1 : Real.log r < 0 := Real.log_neg hr0 hr.2
        have h2 : -s < Real.log r := by
          have := Real.log_lt_log hl0 hr.1
          rwa [hldef, Real.log_exp] at this
        refine ⟨?_, ?_⟩
        · rw [Complex.ofReal_re]; linarith
        · rw [Complex.ofReal_re]; show s + Real.log r < s; linarith
    have hfits : Tendsto I.diskLog (𝓝[I.openStrip] ((s : ℝ) : ℂ)) (𝓝 1) := hI.2.2.2.2.2.2.2.2.1
    have h1 := hfits.comp htend
    have h2 : ∀ᶠ r in 𝓝[Ioo l 1] (1 : ℝ),
        I.diskLog ((s + Real.log r : ℝ) : ℂ) ∈ closedBall u₀ a := by
      filter_upwards [hev, self_mem_nhdsWithin] with r hr hr'
      have hr0 : 0 < r := hl0.trans hr'.1
      obtain ⟨_, ⟨u, hu, rfl⟩, hue⟩ := hr
      have hlp : I.logPoint ((s + Real.log r : ℝ) : ℂ) = I.map (pt (circleMap 0 r 0)) := by
        unfold AnnularCut.logPoint
        congr 2
        rw [← hsdef]
        push_cast
        rw [add_sub_cancel_left, ← Complex.ofReal_exp, Real.exp_log hr0]
        simp [circleMap]
      have huD := hsub hu
      have hinv : InverseOn M.diskChart disc (pt (k u)) = pt u := by
        have hex : ∃ x, x ∈ disc ∧ M.diskChart x = pt (k u) :=
          ⟨pt u, ⟨u, huD, rfl⟩, (hptk u huD).symm⟩
        have hsp := Classical.epsilon_spec hex
        exact hchart.1.2.2.1.injOn hsp.1 ⟨u, huD, rfl⟩ (hsp.2.trans (hptk u huD))
      have hd1 : I.diskLog ((s + Real.log r : ℝ) : ℂ) = u := by
        unfold AnnularCut.diskLog
        rw [hlp, ← hue, hIM]
        show value (InverseOn M.diskChart disc (pt (k u))) = u
        rw [hinv]
        rfl
      rw [hd1]
      exact ball_subset_closedBall hu
    have h3 : (1 : ℂ) ∈ closedBall u₀ a := isClosed_closedBall.mem_of_tendsto h1 h2
    rw [mem_closedBall, dist_eq_norm] at h3
    have := norm_sub_norm_le (1 : ℂ) u₀
    rw [norm_one] at this
    linarith
  have hinner : ∀ θ : ℝ, I.map (pt (circleMap 0 l θ)) ∈ I.fill := by
    rcases hcircle l (Or.inl rfl) with h | h
    · exact h
    exfalso
    have hcl : closure I.region ⊆ I.map '' closure (pt '' AnnularCut.ring s) := by
      refine closure_minimal ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hmap.1.2.2.1.surjOn hy
        exact ⟨x, subset_closure hx, rfl⟩
      · exact (isClosed_closure.isCompact.image_of_continuousOn hmap.2).isClosed
    have hann : closure (pt '' AnnularCut.ring s) ⊆ pt '' {z : ℂ | l ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      refine closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
      have hcpt : IsCompact {z : ℂ | l ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
        refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ ?_
        · exact (isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)
        · exact fun z hz => mem_closedBall_zero_iff.2 hz.2
      exact (hcpt.image OnePoint.continuous_coe).isClosed
    have hclopen : closure I.region ∩ M.region ⊆ I.region := by
      rintro y ⟨hy, hyM⟩
      obtain ⟨x, hx, rfl⟩ := hcl hy
      obtain ⟨z, hz, rfl⟩ := hann hx
      have hpol : circleMap 0 ‖z‖ z.arg = z := by
        simp only [circleMap, zero_add]
        exact Complex.norm_mul_exp_arg_mul_I z
      rcases hz.1.lt_or_eq with h1 | h1
      · rcases hz.2.lt_or_eq with h2 | h2
        · exact hmapsR z ⟨h1, h2⟩
        · exact absurd hyM (hpol ▸ h2 ▸ houter z.arg)
      · exact absurd hyM (hpol ▸ h1 ▸ h z.arg)
    have hmid : (l + 1) / 2 ∈ Ioo l 1 := ⟨by linarith, by linarith⟩
    have hw := hmapsR _ (hγr 0 _ hmid)
    have hsub := hMc.isPreconnected.subset_of_closure_inter_subset hmap.1.2.1.1
      ⟨_, (hreg ▸ hw : I.map (pt (circleMap 0 ((l + 1) / 2) 0)) ∈ M.region \ I.fill).1, hw⟩ hclopen
    have h0 := hsub h00
    rw [hreg] at h0
    exact h0.2 h0fill
  -- the modulus bound
  have hbound : δ ≤ ρ * Real.exp (4 * s) := by
    refine ring_bound hs hρ g hgd hgi fun θ ρ' δ' h1 h3 => ?_
    have hmid : (l + 1) / 2 ∈ Ioo l 1 := ⟨by linarith, by linarith⟩
    have hA : ∀ᶠ r in 𝓝[Ioo l 1] l, I.map (pt (circleMap 0 r θ)) ∈ pt '' ball (0 : ℂ) ρ' := by
      refine (hlim θ l ⟨le_rfl, hl1.le⟩).eventually ((OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ?_)
      exact image_mono (closedBall_subset_ball h1) (hfillρ (hinner θ))
    have hB : ∀ᶠ r in 𝓝[Ioo l 1] (1 : ℝ),
        I.map (pt (circleMap 0 r θ)) ∈ (pt '' closedBall (0 : ℂ) δ')ᶜ := by
      refine (hlim θ 1 ⟨hl1.le, le_rfl⟩).eventually
        (((isCompact_closedBall (0 : ℂ) δ').image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨v, hv, hve⟩
      exact houter θ (hve ▸ hball v ((mem_closedBall_zero_iff.1 hv).trans h3.le))
    have hA' : ∀ᶠ r in 𝓝[Ioo l 1] l, r < (l + 1) / 2 :=
      (gt_mem_nhds hmid.1).filter_mono nhdsWithin_le_nhds
    have hB' : ∀ᶠ r in 𝓝[Ioo l 1] (1 : ℝ), (l + 1) / 2 < r :=
      (lt_mem_nhds hmid.2).filter_mono nhdsWithin_le_nhds
    have : (𝓝[Ioo l 1] l).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hl1.ne]; exact ⟨le_rfl, hl1.le⟩
    have : (𝓝[Ioo l 1] (1 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hl1.ne]; exact ⟨hl1.le, le_rfl⟩
    obtain ⟨r₁, ⟨ha, hlt⟩, hr1⟩ := ((hA.and hA').and self_mem_nhdsWithin).exists
    obtain ⟨r₂, ⟨hb, hgt⟩, hr2⟩ := ((hB.and hB').and self_mem_nhdsWithin).exists
    refine ⟨r₁, r₂, hr1.1, (hlt.trans hgt).le, hr2.2, ?_, ?_⟩
    · obtain ⟨v, hv, hve⟩ := ha
      have : v = g (circleMap 0 r₁ θ) := pt_inj (hve.trans (hptg _ (hγr θ r₁ hr1)).symm)
      rw [← this]
      exact (mem_ball_zero_iff.1 hv).le
    · by_contra h
      exact hb ⟨g (circleMap 0 r₂ θ), mem_closedBall_zero_iff.2 (not_le.1 h).le,
        hptg _ (hγr θ r₂ hr2)⟩
  have h5 : c * δ ≤ Real.exp (T + 4 * s) := by
    have h6 := mul_le_mul_of_nonneg_left hbound hc0.le
    have e1 : c * (ρ * Real.exp (4 * s)) = Real.exp (T + 4 * s) := by
      rw [hρdef, Real.exp_add]; field_simp
    rwa [e1] at h6
  have h7 := Real.log_le_log (mul_pos hc0 hδ0) h5
  rw [Real.log_exp] at h7
  linarith

/-! ## Stubs of a ray -/

theorem geo_mono {e : PlaneRay} {T t : ℝ} (h : e.geometricTo T) (ht : t ≤ T) : e.geometricTo t := by
  refine ⟨h.1, h.2.1.mono (Iic_subset_Iic.2 ht), h.2.2.1.mono (Iic_subset_Iic.2 ht), fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2.2 s (hs.trans ht)
  exact ⟨h1, h2, h3.mono fun t' ht' => le_trans ht' ht, fun t' ht' => h4 t' (le_trans ht' ht)⟩

def pfun (e : PlaneRay) (u : ℝ) : ℝ → Sph :=
  fun t => if t ≤ 0 then pt 0 else pt (e.η (u + Real.log t))

theorem prefixTo_eq (e : PlaneRay) (u : ℝ) : e.prefixTo u = Curve.ofFun (pfun e u) := rfl

theorem pfun_cont {e : PlaneRay} {T u : ℝ} (h : e.geometricTo T) (hu : u ≤ T) :
    ContinuousOn (pfun e u) unitInterval := by
  have h1 := OnePoint.continuous_coe.comp_continuousOn
    (N30_1PrefixParts.continuousOn_prefixParam (h.2.2.1.mono (Iic_subset_Iic.2 hu)) h.1)
  refine h1.congr fun t _ => ?_
  show pfun e u t = pt (N30_1PrefixParts.prefixParam e.η 0 u t)
  unfold pfun N30_1PrefixParts.prefixParam
  split_ifs <;> rfl

theorem pfun_trace {e : PlaneRay} {T u : ℝ} (h : e.geometricTo T) (hu : u ≤ T) :
    (e.prefixTo u).trace = pt '' e.trace u := by
  rw [prefixTo_eq, N30_2Trace.trace_ofFun (pfun_cont h hu)]
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    unfold pfun
    split_ifs with h0
    · exact ⟨0, mem_insert _ _, rfl⟩
    · have h1 : Real.log t ≤ 0 := Real.log_nonpos ht.1 ht.2
      exact ⟨_, Or.inr ⟨u + Real.log t, show u + Real.log t ≤ u by linarith, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨v, hv, rfl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by unfold pfun; rw [if_pos le_rfl]⟩
    · have hv' : v ≤ u := hv
      refine ⟨Real.exp (v - u), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
      unfold pfun
      rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]

theorem run_mem (c : Curve) (x : ℝ) : c.run x ∈ c.trace := by
  by_cases h : x ∈ unitInterval
  · exact ⟨x, h, rfl⟩
  · have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    by_cases hx : x < 0
    · refine ⟨0, h0, ?_⟩
      unfold Curve.run
      rw [dif_pos h0, dif_neg h, if_pos hx]
      rfl
    · refine ⟨1, h1, ?_⟩
      unfold Curve.run
      rw [dif_pos h1, dif_neg h, if_neg hx]
      rfl

theorem const_part (z : Sph) (a b : ℝ) :
    (Curve.ofFun fun _ => z).part a b = Curve.ofFun fun _ => z := by
  refine N1_2.ofFun_congr fun t _ => ?_
  have h := run_mem (Curve.ofFun fun _ => z) (a + (b - a) * t)
  rw [N30_2Trace.trace_ofFun continuousOn_const] at h
  obtain ⟨_, _, h⟩ := h
  exact h.symm

theorem stub_is {e : PlaneRay} {T : ℝ} (he : e.geometricTo T) {c d : Curve}
    (hc : c = e.prefixTo T) (hpre : d.Prefix c)
    (hcn : ∀ z : Sph, c ≠ Curve.ofFun fun _ => z) (hdn : ∀ z : Sph, d ≠ Curve.ofFun fun _ => z) :
    ∃ u ≤ T, d = e.prefixTo u := by
  obtain ⟨τ, hτ, hτd⟩ := hpre
  have hF := pfun_cont he le_rfl
  set p : RawCurve := ⟨fun t => pfun e T t, hF.comp_continuous continuous_subtype_val Subtype.prop⟩
    with hp
  have hcp : c = Curve.ofRaw p := by
    rw [hc, prefixTo_eq]
    exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  have h00 : pfun e T 0 = pt 0 := by unfold pfun; rw [if_pos le_rfl]
  have hL : 0 < Curve.clock p 1 := by
    by_cases h : ∀ a : unitInterval, p a = p 0
    · exfalso
      refine hcn (pt 0) ?_
      rw [hc, prefixTo_eq]
      exact N1_2.ofFun_congr fun t ht => (h ⟨t, ht⟩).trans h00
    · rw [not_forall] at h
      obtain ⟨a, ha⟩ := h
      exact N5_2.clock_pos_of_ne p ha
  obtain ⟨β, hβ, hβτ⟩ : τ ∈ StrongMarkov.phr p '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one (StrongMarkov.continuous_phr p).continuousOn ?_
    rw [StrongMarkov.phr_zero hL, StrongMarkov.phr_one hL]
    exact hτ
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hd : d = Curve.ofFun fun t => pfun e T (β * t) := by
    have h := StrongMarkov.part_ofRaw hL h0I hβ hβ.1
    rw [StrongMarkov.phr_zero hL, hβτ, ← hcp, hτd] at h
    rw [h]
    refine N1_2.ofFun_congr fun t ht => ?_
    have hm : β * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hβ.1 ht.1, mul_le_one₀ hβ.2 ht.1 ht.2⟩
    rw [show (0 : ℝ) + (β - 0) * t = β * t by ring, projIcc_of_mem zero_le_one hm]
    rfl
  have hβ0 : 0 < β := by
    rcases hβ.1.lt_or_eq with h | h
    · exact h
    exfalso
    refine hdn (pt 0) ?_
    rw [hd]
    refine N1_2.ofFun_congr fun t _ => ?_
    rw [← h, zero_mul, h00]
  have hlog : Real.log β ≤ 0 := Real.log_nonpos hβ.1 hβ.2
  refine ⟨T + Real.log β, by linarith, ?_⟩
  rw [hd, prefixTo_eq]
  congr 1
  funext t
  unfold pfun
  by_cases ht : t ≤ 0
  · rw [if_pos ht, if_pos (mul_nonpos_of_nonneg_of_nonpos hβ.1 ht)]
  · have ht0 : 0 < t := not_le.1 ht
    rw [if_neg ht, if_neg (not_le.2 (mul_pos hβ0 ht0)), Real.log_mul hβ0.ne' ht0.ne', add_assoc]

/-! ## The piece -/

theorem ray_reading (p : PairParameters) (M : OuterObservation) (hM : M.good) (s : ℕ → ℝ)
    (μ : ℕ → Measure AnnularCut) (hsel : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (hR : unselectedEntrance p M s μ R) :
    ∃ t₀ : ℝ, ∀ᵐ x ∂R, ∀ t ≤ t₀, ((x.1 0).geometricRay).geometricTo t ∧
      ∀ n, (x.1 n).time ≤ t → (x.1 n).stub = ((x.1 0).geometricRay).prefixTo (x.1 n).time := by
  obtain ⟨δ, _, hlow⟩ := time_lower hM
  refine ⟨Real.log (QuantumZipper.CA.Koebe.koebeCovConst * δ) - 4 * s 0, ?_⟩
  have hmk : ∀ᵐ x ∂R, ∀ n, (x.1 n).marked ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n := by
    rw [ae_all_iff]
    intro n
    have h1 : ∀ᵐ I ∂(removeSelection p (μ n)), I.marked ∧ I.outer = M ∧ I.modulus = s n := by
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [(hsel.2.2.1 n).2] with I hI
      exact ⟨hI.1, hI.2.2.1, hI.2.2.2.1⟩
    have h3 : R.map (fun x => x.1 n) = removeSelection p (μ n) := (hR.1 n).1
    rw [← h3] at h1
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_fst).aemeasurable h1
  filter_upwards [hmk, hR.2.2.1] with x h1 h2 t ht
  have hspec : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
      (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time := by
    obtain ⟨e, heg, hes, _⟩ := (h1 0).1.2.2.2.2.2.2.2.1
    exact Classical.epsilon_spec (p := fun e : PlaneRay => e.geometricTo (x.1 0).time ∧
      (x.1 0).stub = e.prefixTo (x.1 0).time) ⟨e, heg _, hes⟩
  set e := (x.1 0).geometricRay with he
  have hT : t ≤ (x.1 0).time := by
    have h := hlow (x.1 0) (h1 0).1 (h1 0).2.1 e hspec.1
      (by rw [hspec.2]; exact pfun_trace hspec.1 le_rfl)
    rw [(h1 0).2.2] at h
    exact ht.trans h
  refine ⟨geo_mono hspec.1 hT, fun n _ => ?_⟩
  have hnc : ∀ n z, (x.1 n).stub ≠ Curve.ofFun fun _ => z := by
    intro n z h
    obtain ⟨⟨τ, _, hτ⟩, hne⟩ := h2.2.2 n (n + 1) (Nat.lt_succ_self n)
    rw [h, const_part] at hτ
    exact hne (hτ.symm.trans h.symm)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hspec.2
  obtain ⟨u, hu, hstub⟩ := stub_is hspec.1 hspec.2 (h2.2.2 0 n hn).1 (hnc 0) (hnc n)
  obtain ⟨e', hg', hs', _⟩ := (h1 n).1.2.2.2.2.2.2.2.1
  have htr : e.trace u = e'.trace (x.1 n).time := by
    have h3 := pfun_trace hspec.1 hu
    rw [← hstub, hs', pfun_trace (hg' (x.1 n).time) le_rfl] at h3
    exact (pt_inj.image_injective h3).symm
  have hr1 : reciprocalDisk (e.trace u) u (e.inv u) := ((hspec.1.2.2.2 u hu).2.1).1
  have hr2 : reciprocalDisk (e'.trace (x.1 n).time) (x.1 n).time (e'.inv (x.1 n).time) :=
    (((hg' (x.1 n).time).2.2.2 _ le_rfl).2.1).1
  rw [htr] at hr1
  have hu' : u = (x.1 n).time :=
    N26_1.reciprocalDisk_time_unique (show (0 : ℂ) ∈ e'.trace (x.1 n).time from mem_insert _ _) hr1 hr2
  rw [hstub, hu']

end

end IGBlueprint.Piece

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

theorem standard_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
  letI t : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have h : α ≃ₜ β :=
    { e.toEquiv with
      continuous_toFun := continuous_induced_dom
      continuous_invFun := by
        refine continuous_induced_rng.2 ?_
        have : (e ∘ e.toEquiv.invFun) = id := funext e.toEquiv.right_inv
        rw [this]
        exact continuous_id }
  have : PolishSpace α := h.isClosedEmbedding.polishSpace
  have : BorelSpace α := by
    refine ⟨?_⟩
    exact e.measurableEmbedding.comap_eq.symm.trans
      ((congrArg (MeasurableSpace.comap e) hbβ.measurable_eq).trans borel_comap.symm)
  infer_instance

theorem standard_of_observed {Ω X : Type} [MeasurableSpace X] [StandardBorelSpace X] (F : Ω → X) (G : X → Ω)
    (hG : ∀ ω, G (F ω) = ω) (hF : ∀ x, F (G x) = x) : @StandardBorelSpace Ω (observed F) := by
  letI : MeasurableSpace Ω := observed F
  refine standard_of_equiv
    { toFun := F, invFun := G, left_inv := hG, right_inv := hF,
      measurable_toFun := comap_measurable F, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : F ∘ G = id := funext hF
  show Measurable (F ∘ G)
  rw [this]
  exact measurable_id

theorem option_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (Option α) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let s : Set (Bool × α) := {x | x.1 = true ∨ x.2 = a₀}
  have hs : MeasurableSet s :=
    (measurable_fst (measurableSet_singleton true)).union (measurable_snd (measurableSet_singleton a₀))
  have := hs.standardBorel
  let f : Option α → s := fun o => o.elim ⟨(false, a₀), Or.inr rfl⟩ fun a => ⟨(true, a), Or.inl rfl⟩
  let g : s → Option α := fun x => if x.1.1 then some x.1.2 else none
  have hsome : Measurable (some : α → Option α) := by
    refine measurable_generateFrom fun B hB => ?_
    rcases hB with rfl | ⟨A, hA, rfl⟩
    · have : (some : α → Option α) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [(Option.some_injective α).preimage_image]
  have hk : Measurable (fun o : Option α => (f o).1) := by
    intro B hB
    have e : (fun o => (f o).1) ⁻¹' B =
        some '' ((fun a => ((true, a) : Bool × α)) ⁻¹' B) ∪ ({none} ∩ {_o | (false, a₀) ∈ B}) := by
      ext (_ | a) <;> simp [f]
    rw [e]
    refine (MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, measurable_prodMk_left hB, rfl⟩)).union ?_
    by_cases h : (false, a₀) ∈ B
    · simp only [h, setOf_true, inter_univ]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · simp only [h, setOf_false, inter_empty]; exact MeasurableSet.empty
  have hf : Measurable f := hk.subtype_mk
  refine standard_of_equiv
    { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, measurable_toFun := hf, measurable_invFun := ?_ }
  · rintro (_ | a) <;> simp [f, g]
  · rintro ⟨⟨b, a⟩, h⟩
    cases b
    · have : a = a₀ := h.resolve_left (by simp)
      subst this
      simp [f, g]
    · simp [f, g]
  · exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (measurableSet_singleton true))
      (hsome.comp (measurable_snd.comp measurable_subtype_coe)) measurable_const

theorem list_standard {α : Type} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] :
    StandardBorelSpace (List α) := by
  classical
  have : StandardBorelSpace (Option α) := option_standard
  let E : List α → (ℕ → Option α) := fun l i => l[i]?
  let s : Set (ℕ → Option α) := {f | ∃ n, ∀ i, f i = none ↔ n ≤ i}
  have hs : MeasurableSet s := by
    have : s = ⋃ n, ⋂ i, {f : ℕ → Option α | f i = none ↔ n ≤ i} := by
      ext f; simp [s]
    rw [this]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
    have hnone : MeasurableSet ({none} : Set (Option α)) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have h0 : MeasurableSet {f : ℕ → Option α | f i = none} := by
      show MeasurableSet ((fun f : ℕ → Option α => f i) ⁻¹' {none})
      exact measurable_pi_apply i hnone
    by_cases h : n ≤ i
    · simpa only [h, iff_true] using h0
    · simp only [h, iff_false]; exact h0.compl
  have := hs.standardBorel
  have hmem : ∀ l, E l ∈ s := fun l => ⟨l.length, fun i => List.getElem?_eq_none_iff⟩
  choose len hlen using fun f : s => f.2
  have hsome : ∀ (f : s) (i : Fin (len f)), (f.1 i).isSome := fun f i => by
    rw [Option.isSome_iff_ne_none, Ne, hlen f]
    exact not_le.2 i.2
  let D : s → List α := fun f => List.ofFn fun i : Fin (len f) => (f.1 i).get (hsome f i)
  have hED : ∀ f : s, E (D f) = f.1 := by
    intro f
    funext i
    simp only [E, D, List.getElem?_ofFn]
    split_ifs with h
    · simp
    · exact ((hlen f i).2 (not_lt.1 h)).symm
  have hinj : Function.Injective E := fun a b h => List.ext_getElem? fun i => congrFun h i
  refine standard_of_equiv
    { toFun := fun l => ⟨E l, hmem l⟩, invFun := D, left_inv := fun l => hinj (hED _),
      right_inv := fun f => Subtype.ext (hED f),
      measurable_toFun := (comap_measurable E).subtype_mk, measurable_invFun := ?_ }
  refine measurable_comap_iff.2 ?_
  have : E ∘ D = Subtype.val := funext hED
  show Measurable (E ∘ D)
  rw [this]
  exact measurable_subtype_coe

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation := by
  have : StandardBorelSpace Marks := list_standard (α := ℝ × ℝ)
  exact standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut := by
  have : StandardBorelSpace OuterObservation := outer_standard
  exact standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem cut_tuple : Measurable
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) :=
  comap_measurable _

theorem cut_outer : Measurable (fun I : AnnularCut => I.outer) := measurable_fst.comp cut_tuple
theorem cut_stub : Measurable (fun I : AnnularCut => I.stub) :=
  measurable_fst.comp (measurable_snd.comp cut_tuple)
theorem cut_modulus : Measurable (fun I : AnnularCut => I.modulus) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp cut_tuple)))
theorem cut_driver : Measurable (fun I : AnnularCut => I.driver) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))
theorem cut_force : Measurable (fun I : AnnularCut => I.force) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp cut_tuple))))

/-- PIECE `EdgeAngle`, the words of the root of 79.1: on marked cuts the edge angle has a version measurable
in the cut and the height. -/
def EdgeAngleBorel : Prop :=
  ∀ μ : Measure AnnularCut, IsFiniteMeasure μ → (∀ᵐ I ∂μ, I.marked) →
    ∃ θ : AnnularCut × ℝ → ℝ, Measurable θ ∧ ∀ᵐ I ∂μ, ∀ y, θ (I, y) = I.edgeAngle y

theorem markov_version {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] (ν : Measure X)
    (K : X → Measure Y) (hK : AEMeasurable K ν) (hp : ∀ᵐ x ∂ν, IsProbabilityMeasure (K x)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ ∀ᵐ x ∂ν, κ x = K x := by
  have hm := hK.measurable_mk
  have hs : MeasurableSet {x | hK.mk K x univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 1)
  let κ : Kernel X Y :=
    ⟨fun x => if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y),
      Measurable.ite hs hm measurable_const⟩
  have hκ : ∀ x, κ x = if hK.mk K x univ = 1 then hK.mk K x else Measure.dirac (Classical.arbitrary Y) :=
    fun _ => rfl
  refine ⟨κ, ⟨fun x => ⟨?_⟩⟩, ?_⟩
  · rw [hκ]
    split_ifs with h
    · exact h
    · exact measure_univ
  · filter_upwards [hK.ae_eq_mk, hp] with x hx hpx
    rw [hκ, ← hx, if_pos hpx.measure_univ]

theorem setLintegral_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) (F : Ω → X)
    (hF : AEMeasurable F P) (g : X → ℝ≥0∞) (hg : AEMeasurable g (P.map F)) (A : Set X) (hA : MeasurableSet A) :
    ∫⁻ x in A, g x ∂P.map F = ∫⁻ ω in F ⁻¹' A, g (F ω) ∂P := by
  have h1 : (P.map F).restrict A = (P.restrict (F ⁻¹' A)).map F :=
    Measure.restrict_map_of_aemeasurable hF hA
  have h2 : AEMeasurable g ((P.restrict (F ⁻¹' A)).map F) := h1 ▸ hg.restrict
  rw [h1, lintegral_map' h2 hF.restrict]

theorem ae_of_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) (K : X → Measure Y)
    (hK : AEMeasurable K m) {P : Y → Prop} (h : ∀ᵐ y ∂m.bind K, P y) : ∀ᵐ x ∂m, ∀ᵐ y ∂K x, P y := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.bind_apply hN hK,
    lintegral_eq_zero_iff' (by exact (Measure.measurable_coe hN).comp_aemeasurable hK)] at h0
  filter_upwards [h0] with x hx
  exact ae_iff.2 (measure_mono_null hsub hx)

theorem measurable_stepSum (l : List (ℝ × ℝ)) :
    Measurable (fun x : ℝ => (l.map fun m => if m.1 ≤ x then m.2 else 0).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).add ih

theorem slope_aemeasurable (hEdge : EdgeAngleBorel) (p : PairParameters) (M : OuterObservation)
    (lam' : Measure AnnularCut) [IsFiniteMeasure lam'] (h : ∀ᵐ I ∂lam', I.marked ∧ I.outer = M) :
    AEMeasurable (fun I : AnnularCut => I.slope p) lam' := by
  obtain ⟨θ, hθm, hθ⟩ := hEdge lam' inferInstance (h.mono fun I hI => hI.1)
  have hfl : Measurable (fun a : AnnularCut × ℝ => ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hy' : Measurable (fun a : AnnularCut × ℝ => a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ)) :=
    measurable_snd.sub (measurable_const.mul hfl)
  let gR : AnnularCut × ℝ → ℝ := fun a =>
    (if a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ) ∈ Ioo 0 fullTurn then
      (M.boundary).value (θ (a.1, a.2 - fullTurn*((⌊a.2/fullTurn⌋ : ℤ) : ℝ))) else 0)
      - ((⌊a.2/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgR : Measurable gR := by
    refine ((Measurable.ite (hy' measurableSet_Ioo) ?_ measurable_const).sub
      (hfl.mul_const _)).add (measurable_const.mul measurable_snd)
    exact (measurable_stepSum M.jumps).comp (hθm.comp (measurable_fst.prodMk hy'))
  have hfl2 : Measurable (fun a : AnnularCut × ℝ => ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
      ((measurable_snd.sub (cut_driver.comp measurable_fst)).div_const _))
  let gL : AnnularCut × ℝ → ℝ := fun a =>
    (-π*chi p.q/2) + (if a.2 - fullTurn*((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ) < a.1.force
      then -lam p.q else lam p.q-p.r) - ((⌊(a.2-a.1.driver)/fullTurn⌋ : ℤ) : ℝ)*p.r + AnnularCut.γ p*a.2
  have hgL : Measurable gL := by
    refine ((measurable_const.add (Measurable.ite ?_ measurable_const measurable_const)).sub
      (hfl2.mul_const _)).add (measurable_const.mul measurable_snd)
    exact measurableSet_lt (measurable_snd.sub (measurable_const.mul hfl2))
      (cut_force.comp measurable_fst)
  have hint : ∀ g : AnnularCut × ℝ → ℝ, Measurable g →
      Measurable (fun I : AnnularCut => AnnularCut.bankMean (fun y => g (I, y))) := by
    intro g hg
    have h2 : (0:ℝ) ≤ fullTurn := by
      unfold fullTurn; positivity
    simp only [AnnularCut.bankMean, intervalIntegral.integral_of_le h2]
    exact (hg.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) fullTurn))).measurable.div_const _
  refine ⟨fun I => (AnnularCut.bankMean (fun y => gL (I, y)) - AnnularCut.bankMean (fun y => gR (I, y)))/I.modulus,
    ((hint gL hgL).sub (hint gR hgR)).div cut_modulus, ?_⟩
  filter_upwards [h, hθ] with I hI hIθ
  have eL : (fun y => AnnularCut.leftHeight p I y+AnnularCut.γ p*y) = fun y => gL (I, y) := rfl
  have eR : (fun y => AnnularCut.rightHeight p I y+AnnularCut.γ p*y) = fun y => gR (I, y) := by
    funext y
    simp only [AnnularCut.rightHeight, AnnularCut.rightBank, gR, hIθ, hI.2]
  unfold AnnularCut.slope
  rw [eL, eR]



/-! ## The named pieces -/

/-- PIECE `DriftRead`: the limit slope is read from the cut at any one level. -/
def DriftRead (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∀ ζ : Measure ℝ, gaussianSteps p s ζ (R.map Prod.fst) →
    ∀ n, ∃ g : AnnularCut → ℝ, Measurable g ∧ ∀ᵐ x ∂R, annularLimit p x.1 = g (x.1 n)

/-- PIECE `DiskLimit`: along cuts closing on 0 with slopes tending to `c` the windowed fields are the
disk field with the logarithmic singularity of strength `c`. -/
def DiskLimit (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ s : ℕ → ℝ, StrictMono s → Tendsto s atTop atTop →
    ∀ (c : ℝ) (P : Measure (markedHistory M)), IsProbabilityMeasure P →
    (∀ n, Conditional P (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) →
    (∀ᵐ x ∂P, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n) ∧
      (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧ ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub) →
    (∀ᵐ x ∂P, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) →
    HasLawOn P (fun x => M.diskFieldAtZero p x.2)
      ((M.regularDisk p c).map (restrictField (win (D \ {0}))))

/-- PIECE `RayReading`: the ray chosen for the cut of level 0 is good for all very early times and
carries the stubs of all cuts that end that early. -/
def RayReading (p : PairParameters) : Prop :=
  ∀ M : OuterObservation, M.good → M.matched p → ∀ (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut),
    selectedTransitions p M s μ → ∀ R : Measure (markedHistory M), unselectedEntrance p M s μ R →
    ∃ t₀ : ℝ, ∀ᵐ x ∂R, ∀ t ≤ t₀, ((x.1 0).geometricRay).geometricTo t ∧
      ∀ n, (x.1 n).time ≤ t → (x.1 n).stub = ((x.1 0).geometricRay).prefixTo (x.1 n).time

/-! The piece (ig-general, 23 December 2026). Replace the sorry; not a word of the statement changes. -/

theorem rayReading (p : PairParameters) (hp : p.good) : RayReading p := by
  intro M hM _ s μ hsel R hR
  exact IGBlueprint.Piece.ray_reading p M hM s μ hsel R hR

end IGBlueprint.Root80_5

#print axioms IGBlueprint.Root80_5.rayReading
