import MoT.S06O2V
import MoT.S06O2S

/-!
# O2, part X: the thick wedge and the bead on the strip, end
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

theorem radial_cont {X : ℝ → ℝ} (hX : Continuous X) (γ : ℝ) :
    ContinuousOn (fun z : ℂ => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖) (points hWin) := by
  have h : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
    ContinuousOn.log continuous_norm.continuousOn fun z hz => by
      have := S03F1.mem_half.1 hz
      exact norm_ne_zero_iff.2 fun h => by rw [h] at this; simp at this
  exact (hX.comp_continuousOn h).sub (continuousOn_const.mul h)

theorem radField_eval {X : ℝ → ℝ} (hX : Continuous X) (γ : ℝ) (Y : HField) (φ : Test hWin) :
    radField γ X Y φ = Y φ + ∫ z, (X (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z := by
  show Y φ + regular hWin _ φ = _
  rw [Lib.N25_2.regular_apply ((radial_cont hX γ).locallyIntegrableOn hWin.isOpen.measurableSet)]

/-- In the chart `exp` the radial part is `X(x)`. -/
theorem chg_radField {X : ℝ → ℝ} (hX : Continuous X) (γ : ℝ) (Y : HField) :
    chg γ quantumStrip Complex.exp (radField γ X Y) =
      S03F1.comp quantumStrip Complex.exp Y + regular quantumStrip fun z => X z.re := by
  obtain ⟨T, h1, h2⟩ := push_rule conf_exp
  have hc := conf_exp.corr_cont γ
  have hXc : Continuous fun z : ℂ => X z.re := hX.comp Complex.continuous_re
  refine fld_ext fun φ => ?_
  show pullAdd quantumStrip Complex.exp (corr γ Complex.exp) (radField γ X Y) φ =
    pullAdd quantumStrip Complex.exp (fun _ => 0) Y φ + regular quantumStrip (fun z => X z.re) φ
  rw [h1 _ hc, h1 _ continuousOn_const, radField_eval hX, h2 (fun z => X (Real.log ‖z‖) - Q γ * Real.log ‖z‖),
    regular_eval hXc.continuousOn]
  have e1 : ∀ z : ℂ, Real.log ‖Complex.exp z‖ = z.re := fun z => by rw [Complex.norm_exp, Real.log_exp]
  have hc2 : Continuous fun z : ℂ => X z.re - Q γ * z.re := hXc.sub (continuous_const.mul Complex.continuous_re)
  simp only [e1]
  rw [add_assoc, ← integral_add (int_cont_mul hc2.continuousOn φ) (int_cont_mul hc φ)]
  simp only [zero_mul, integral_zero, add_zero]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (X z.re - Q γ * z.re) * φ z + corr γ Complex.exp z * φ z = X z.re * φ z
  have : corr γ Complex.exp z = Q γ * z.re := by unfold corr; rw [Complex.deriv_exp, e1]
  rw [this]; ring

theorem GoodPath.modeGood {X : ℝ → ℝ} (h : GoodPath X) : ModeGood (regular quantumStrip fun z => X z.re) := by
  obtain ⟨hX, C, hC, hb⟩ := h
  refine MeanOK.modeGood (C := C) ⟨(hX.comp Complex.continuous_re).continuousOn, hC, fun t y hy => (hb t).trans ?_⟩
  refine le_mul_of_one_le_right (by positivity) ?_
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (dep_pos hy) (dep_le_one y) (by norm_num)

theorem ae_lateral : ∀ᵐ Y ∂gaussField hWin latH, ModeGood (S03F1.comp quantumStrip Complex.exp Y) := by
  by_cases H : ∃ P, IsGaussField hWin latH P
  · have h1 : S03F1.IsGauss hWin latH (gaussField hWin latH) id := by
      rw [S03F1.isGauss_id]; unfold gaussField; rw [dite_eq_left H]; exact H.choose_spec
    obtain ⟨C, θ, hr⟩ := rough_lat
    exact ae_modeGood_gauss hr (isGauss_comp conf_exp h1 fun z hz w hw =>
      pk_eq (points_strip ▸ hz) (points_strip ▸ hw))
  · unfold gaussField
    rw [dite_eq_right H]
    have hm : MeasurableSet {Y : HField | ModeGood (S03F1.comp quantumStrip Complex.exp Y)} :=
      (Lib.N25_6.measurable_pullAdd_window conf_exp.diff conf_exp.inj conf_exp.maps continuousOn_const) measurableSet_modeGood'
    refine (ae_dirac_iff hm).2 ?_
    obtain ⟨T, h1, -⟩ := push_rule conf_exp
    have e : S03F1.comp quantumStrip Complex.exp (0 : HField) = regular quantumStrip fun _ => 0 := fld_ext fun φ => by
      show pullAdd quantumStrip Complex.exp (fun _ => 0) (0 : HField) φ = _
      rw [h1 _ continuousOn_const, regular_eval continuousOn_const]
      exact zero_add _
    show ModeGood (S03F1.comp quantumStrip Complex.exp (0 : HField))
    rw [e]; exact (logB_const 0).modeGood

section
variable {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω}

theorem aemeasurable_rad (γ : ℝ) {X : Ω → ℝ → ℝ} (hX : Measurable fun q : Ω × ℝ => X q.1 q.2) {Y : Ω → HField}
    (hY : Measurable Y) (hg : ∀ᵐ ω ∂κ, GoodPath (X ω)) : AEMeasurable (fun ω => radField γ (X ω) (Y ω)) κ := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hg)
  let X' : Ω → ℝ → ℝ := fun ω x => if ω ∈ N then 0 else X ω x
  have hX'c : ∀ ω, Continuous (X' ω) := fun ω => by
    by_cases h : ω ∈ N
    · simp only [X', ite_eq_left h]; exact continuous_const
    · simp only [X', ite_eq_right h]
      by_contra hc
      exact h (hN fun hgood => hc hgood.1)
  have hX'm : Measurable fun q : Ω × ℝ => X' q.1 q.2 := Measurable.ite (measurable_fst hNm) measurable_const hX
  refine ⟨fun ω => radField γ (X' ω) (Y ω), ?_, ?_⟩
  · refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [radField_eval (hX'c _)]
    refine ((S03F1.measurable_eval φ).comp hY).add ?_
    have h1 : Measurable fun q : Ω × ℂ => (X' q.1 (Real.log ‖q.2‖) - Q γ * Real.log ‖q.2‖) * φ q.2 := by
      have hl : Measurable fun q : Ω × ℂ => Real.log ‖q.2‖ := Real.measurable_log.comp measurable_snd.norm
      exact ((hX'm.comp (measurable_fst.prodMk hl)).sub (hl.const_mul _)).mul (φ.continuous.measurable.comp measurable_snd)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  · have h2 : ∀ᵐ ω ∂κ, ω ∉ N := by rw [ae_iff]; simpa using hN0
    filter_upwards [h2] with ω h
    have : X' ω = X ω := by funext x; simp only [X', ite_eq_right h]
    rw [this]

theorem ae_rad (γ : ℝ) {X : Ω → ℝ → ℝ} (hX : Measurable fun q : Ω × ℝ => X q.1 q.2) {Y : Ω → HField}
    (hY : Measurable Y) (hg : ∀ᵐ ω ∂κ, GoodPath (X ω))
    (hl : ∀ᵐ ω ∂κ, ModeGood (S03F1.comp quantumStrip Complex.exp (Y ω))) :
    ∀ᵐ h ∂κ.map fun ω => radField γ (X ω) (Y ω), ModeGood (chg γ quantumStrip Complex.exp h) := by
  refine (ae_map_iff (aemeasurable_rad γ hX hY hg) ((measurable_chg γ conf_exp) measurableSet_modeGood')).2 ?_
  filter_upwards [hg, hl] with ω h1 h2
  show ModeGood (chg γ quantumStrip Complex.exp (radField γ (X ω) (Y ω)))
  rw [chg_radField h1.1]
  exact h2.add h1.modeGood

end

theorem ae_modeGood_thick' (γ W : ℝ) :
    ∀ᵐ h ∂thickField γ W, ModeGood (chg γ quantumStrip Complex.exp h) := by
  unfold thickField
  refine ae_rad γ (X := fun p : TwoSided × HField => firstHit 2 (wedgeDrift γ W) p.1) (Y := Prod.snd)
    ((measurable_firstHit _ _).comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd ?_ ?_
  · unfold fieldSample
    exact Measure.quasiMeasurePreserving_fst.ae (ae_goodTwo.mono fun b hb => firstHit_good _ hb)
  · unfold fieldSample
    exact Measure.quasiMeasurePreserving_snd.ae ae_lateral

theorem ae_modeGood_bead' (γ c : ℝ) :
    ∀ᵐ h ∂beadMeasure γ c, ModeGood (chg γ quantumStrip Complex.exp h) := by
  unfold beadMeasure beadOf
  have h0 : ∀ᵐ p ∂(fieldSample hWin latH).prod (maxInt 2 c), GoodTwo p.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae ae_goodTwo)
  refine ae_rad γ (X := fun (p : (TwoSided × HField) × ℝ) x => p.2 + hat 2 c p.1.1 x) (Y := fun p => p.1.2)
    ?_ measurable_fst.snd ?_ ?_
  · exact measurable_fst.snd.add ((measurable_hat 2 c).comp (measurable_fst.fst.fst.prodMk measurable_snd))
  · filter_upwards [h0] with p hp
    obtain ⟨h1, C, hC, h2⟩ := hat_good c hp
    refine ⟨continuous_const.add h1, |p.2| + C, by positivity, fun x => (abs_add_le _ _).trans ?_⟩
    have : 1 ≤ (1 + |x|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg x])
    have := h2 x
    have := abs_nonneg p.2
    nlinarith
  · exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae ae_lateral)

end MoT.S06O2
